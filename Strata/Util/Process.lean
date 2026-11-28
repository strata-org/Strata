/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! # Running a process under a wall-clock limit -/

public section

namespace Strata

/-- `IO.Process.output` under the wall-clock limit `ms`, in milliseconds, with a null standard
    input. The process runs in a process group of its own (`setsid`), with its standard output
    and error sent to files of a temporary directory (through `sh`, which `exec`s it), which are
    read once the process has ended: so nothing waits on a pipe that a process it started may hold
    open, and the output is kept whole, also when the process is stopped. The process is stopped
    when it has not ended after `ms`. Once it has ended or been stopped, its whole group is
    stopped (`IO.Process.Child.kill`; a group with no process left is no error), so no process it
    started in its group outlives the call. The result is the output and whether the process was
    stopped. -/
def outputWithin (args : IO.Process.SpawnArgs) (ms : Nat) :
    IO (IO.Process.Output × Bool) := IO.FS.withTempDir fun dir => do
  let out := dir / "stdout"
  let err := dir / "stderr"
  let child ← IO.Process.spawn { args with
    cmd := "sh"
    args := #["-c", "o=$1; e=$2; shift 2; exec \"$@\" >\"$o\" 2>\"$e\"", "sh", out.toString,
      err.toString, args.cmd] ++ args.args
    stdout := .null, stderr := .null, stdin := .null, setsid := true }
  let deadline := (← IO.monoMsNow) + ms
  let mut exitCode? := none
  repeat
    exitCode? ← child.tryWait
    if exitCode?.isSome || (← IO.monoMsNow) ≥ deadline then break
    IO.sleep 20
  try child.kill catch _ => pure ()
  let exitCode ← match exitCode? with
    | some c => pure c
    | none => child.wait
  let read (p : System.FilePath) : IO String := try IO.FS.readFile p catch _ => pure ""
  return ({ exitCode, stdout := ← read out, stderr := ← read err }, exitCode?.isNone)

end Strata
