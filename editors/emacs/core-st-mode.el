;;; core-st-mode.el --- Major mode for Strata Core (.core.st) files -*- lexical-binding: t; -*-

;; AUTO-GENERATED from the Core DDM grammar.
;; Do not edit by hand; run: lake env lean --run editors/GenSyntax.lean emacs

;; Keywords
(defvar core-st-keywords
  '(    "check" "var" "assume" "assert" "cover" "if" "else" "havoc"
    "invariant" "decreases" "while" "out" "inout" "call" "exit" "free"
    "ensures" "requires" "spec" "opaque" "procedure" "type" "inline"
    "const" "function" "rec" "axiom" "lemma" "distinct" "datatype"
    "goto" "cfg" "old" "forall" "exists" "program"))

(defvar core-st-types
  '(    "bool" "int" "string" "smtString" "cpString" "u16String" "u8String"
    "u32String" "regex" "real" "bv" "W1" "W8" "W16" "W32" "W64" "W128"
    "Map" "Sequence" "Set" "Heap" "Tag" "Ref" "Field" "FieldId" "Locs"))

(defvar core-st-constants
  '(    "true" "false" "null"))

(defvar core-st-operators
  '(    ))

(defvar core-st-builtins
  '(    "Map.split" "Map.sepConj" "Map.sepImp" "Sequence.empty"
    "Sequence.length" "Sequence.append" "Sequence.build"
    "Sequence.contains" "Set.empty" "Set.contains" "Ref.null" "Field.id"
    "Heap.read" "Heap.write" "Ref.tag" "Heap.allocated" "Heap.grows"
    "Heap.onlyModifies" "Heap.allocatesExactly" "Locs.mem" "Locs.none"
    "Locs.at" "Locs.objs" "Locs.object" "Locs.unallocated"
    "Locs.unallocatedAt" "Locs.union" "Locs.subset" "str.len"
    "str.concat" "str.substr" "str.to.re" "str.in.re" "str.prefixof"
    "str.suffixof" "str.contains" "str.indexof" "str.replace" "str.at"
    "str.lt" "str.le" "str.to_code" "str.from_code" "str.from_int"
    "str.to_int" "cpstr.from_code" "cpstr.from_int" "u16str.from_code"
    "u16str.from_int" "u8str.from_code" "u8str.from_int"
    "u32str.from_code" "u32str.from_int" "str.widen_cp"
    "u8str.widen_u16" "u16str.widen_u32" "cpstr.widen_u32"
    "cpstr.cast_smt" "u16str.cast_u8" "u32str.cast_u16" "u32str.cast_cp"
    "cpstr.encode_utf16" "u16str.decode_utf16" "cpstr.encode_utf8"
    "cpstr.encode_utf8_pass" "cpstr.encode_utf8_esc" "u8str.decode_utf8"
    "u8str.decode_utf8_pass" "u8str.decode_utf8_esc" "re.allchar"
    "re.all" "re.range" "re.concat" "re.*" "re.+" "re.loop" "re.union"
    "re.inter" "re.comp" "re.none" "Sequence.select" "Sequence.select!"
    "Sequence.update" "Sequence.update!" "Sequence.take"
    "Sequence.take!" "Sequence.drop" "Sequence.drop!" "Set.insert"
    "Set.remove" "Set.union" "Set.intersect" "Set.difference"
    "cpstr.len" "cpstr.to_code" "cpstr.to_int" "u16str.len"
    "u16str.to_code" "u16str.to_int" "u8str.len" "u8str.to_code"
    "u8str.to_int" "u32str.len" "u32str.to_code" "u32str.to_int"
    "cpstr.concat" "u16str.concat" "u8str.concat" "u32str.concat"
    "cpstr.substr" "u16str.substr" "u8str.substr" "u32str.substr"
    "cpstr.at" "u16str.at" "u8str.at" "u32str.at" "cpstr.indexof"
    "u16str.indexof" "u8str.indexof" "u32str.indexof" "cpstr.contains"
    "cpstr.prefixof" "cpstr.suffixof" "cpstr.lt" "cpstr.le"
    "u16str.contains" "u16str.prefixof" "u16str.suffixof" "u16str.lt"
    "u16str.le" "u8str.contains" "u8str.prefixof" "u8str.suffixof"
    "u8str.lt" "u8str.le" "u32str.contains" "u32str.prefixof"
    "u32str.suffixof" "u32str.lt" "u32str.le" "cpstr.replace"
    "u16str.replace" "u8str.replace" "u32str.replace" "str.scalar"
    "cpstr.scalar" "u32str.scalar" "cpstr.in_smt" "u32str.in_smt"
    "cpstr.esc_only" "str.ascii" "cpstr.ascii" "u16str.ascii"
    "u8str.ascii" "u32str.ascii" "str.latin1" "cpstr.latin1"
    "u16str.latin1" "u32str.latin1" "str.no_astral_high"
    "cpstr.no_astral_high" "u16str.no_astral_high" "str.no_pairing"
    "cpstr.no_pairing" "u16str.wf_utf16" "u8str.wf_utf8"
    "u8str.wf_utf8_pass" "u32str.fits_u16" "u32str.fits_cp" "int.neg"
    "real.neg" "bv1.neg" "bv1.not" "bv8.neg" "bv8.not" "bv16.neg"
    "bv16.not" "bv32.neg" "bv32.not" "bv64.neg" "bv128.neg" "bv64.not"
    "bv128.not" "bv1.safeNeg" "bv1.safeUNeg" "bv8.safeNeg"
    "bv8.safeUNeg" "bv16.safeNeg" "bv16.safeUNeg" "bv32.safeNeg"
    "bv32.safeUNeg" "bv64.safeNeg" "bv128.safeNeg" "bv64.safeUNeg"
    "bv128.safeUNeg" "bv1.sNegOverflow" "bv1.uNegOverflow"
    "bv8.sNegOverflow" "bv8.uNegOverflow" "bv16.sNegOverflow"
    "bv16.uNegOverflow" "bv32.sNegOverflow" "bv32.uNegOverflow"
    "bv64.sNegOverflow" "bv128.sNegOverflow" "bv64.uNegOverflow"
    "bv128.uNegOverflow" "bv1.toUInt" "bv1.toInt" "bv8.toUInt"
    "bv8.toInt" "bv16.toUInt" "bv16.toInt" "bv32.toUInt" "bv32.toInt"
    "bv64.toUInt" "bv64.toInt" "bv128.toUInt" "bv128.toInt" "int.add"
    "int.sub" "int.mul" "real.add" "real.sub" "real.mul" "bv1.add"
    "bv1.sub" "bv1.mul" "bv8.add" "bv8.sub" "bv8.mul" "bv16.add"
    "bv16.sub" "bv16.mul" "bv32.add" "bv32.sub" "bv32.mul" "bv64.add"
    "bv128.add" "bv64.sub" "bv128.sub" "bv64.mul" "bv128.mul" "int.div"
    "int.mod" "real.div" "bv1.uDiv" "bv1.uMod" "bv1.sDiv" "bv1.sMod"
    "bv8.uDiv" "bv8.uMod" "bv8.sDiv" "bv8.sMod" "bv16.uDiv" "bv16.uMod"
    "bv16.sDiv" "bv16.sMod" "bv32.uDiv" "bv32.uMod" "bv32.sDiv"
    "bv32.sMod" "bv64.uDiv" "bv128.uDiv" "bv64.uMod" "bv128.uMod"
    "bv64.sDiv" "bv128.sDiv" "bv64.sMod" "bv128.sMod" "bv1.and" "bv1.or"
    "bv1.xor" "bv1.shl" "bv1.uShr" "bv1.sShr" "bv8.and" "bv8.or"
    "bv8.xor" "bv8.shl" "bv8.uShr" "bv8.sShr" "bv16.and" "bv16.or"
    "bv16.xor" "bv16.shl" "bv16.uShr" "bv16.sShr" "bv32.and" "bv32.or"
    "bv32.xor" "bv32.shl" "bv32.uShr" "bv32.sShr" "bv64.and" "bv128.and"
    "bv64.or" "bv128.or" "bv64.xor" "bv128.xor" "bv64.shl" "bv128.shl"
    "bv64.uShr" "bv128.uShr" "bv64.sShr" "bv128.sShr" "int.safeDiv"
    "int.safeMod" "bv1.safeAdd" "bv1.safeSub" "bv1.safeMul"
    "bv1.safeUAdd" "bv1.safeUSub" "bv1.safeUMul" "bv1.safeSDiv"
    "bv1.safeSMod" "bv8.safeAdd" "bv8.safeSub" "bv8.safeMul"
    "bv8.safeUAdd" "bv8.safeUSub" "bv8.safeUMul" "bv8.safeSDiv"
    "bv8.safeSMod" "bv16.safeAdd" "bv16.safeSub" "bv16.safeMul"
    "bv16.safeUAdd" "bv16.safeUSub" "bv16.safeUMul" "bv16.safeSDiv"
    "bv16.safeSMod" "bv32.safeAdd" "bv32.safeSub" "bv32.safeMul"
    "bv32.safeUAdd" "bv32.safeUSub" "bv32.safeUMul" "bv32.safeSDiv"
    "bv32.safeSMod" "bv64.safeAdd" "bv128.safeAdd" "bv64.safeSub"
    "bv128.safeSub" "bv64.safeMul" "bv128.safeMul" "bv64.safeUAdd"
    "bv128.safeUAdd" "bv64.safeUSub" "bv128.safeUSub" "bv64.safeUMul"
    "bv128.safeUMul" "bv64.safeSDiv" "bv128.safeSDiv" "bv64.safeSMod"
    "bv128.safeSMod" "int.divT" "int.modT" "int.safeDivT" "int.safeModT"
    "int.le" "int.lt" "int.ge" "int.gt" "real.le" "real.lt" "real.ge"
    "real.gt" "bv1.uLe" "bv1.uLt" "bv1.uGe" "bv1.uGt" "bv8.uLe"
    "bv8.uLt" "bv8.uGe" "bv8.uGt" "bv16.uLe" "bv16.uLt" "bv16.uGe"
    "bv16.uGt" "bv32.uLe" "bv32.uLt" "bv32.uGe" "bv32.uGt" "bv64.uLe"
    "bv128.uLe" "bv64.uLt" "bv128.uLt" "bv64.uGe" "bv128.uGe" "bv64.uGt"
    "bv128.uGt" "bv1.sLe" "bv1.sLt" "bv1.sGe" "bv1.sGt" "bv8.sLe"
    "bv8.sLt" "bv8.sGe" "bv8.sGt" "bv16.sLe" "bv16.sLt" "bv16.sGe"
    "bv16.sGt" "bv32.sLe" "bv32.sLt" "bv32.sGe" "bv32.sGt" "bv64.sLe"
    "bv128.sLe" "bv64.sLt" "bv128.sLt" "bv64.sGe" "bv128.sGe" "bv64.sGt"
    "bv128.sGt" "bv1.sAddOverflow" "bv1.sSubOverflow" "bv1.sMulOverflow"
    "bv1.sDivOverflow" "bv1.uAddOverflow" "bv1.uSubOverflow"
    "bv1.uMulOverflow" "bv8.sAddOverflow" "bv8.sSubOverflow"
    "bv8.sMulOverflow" "bv8.sDivOverflow" "bv8.uAddOverflow"
    "bv8.uSubOverflow" "bv8.uMulOverflow" "bv16.sAddOverflow"
    "bv16.sSubOverflow" "bv16.sMulOverflow" "bv16.sDivOverflow"
    "bv16.uAddOverflow" "bv16.uSubOverflow" "bv16.uMulOverflow"
    "bv32.sAddOverflow" "bv32.sSubOverflow" "bv32.sMulOverflow"
    "bv32.sDivOverflow" "bv32.uAddOverflow" "bv32.uSubOverflow"
    "bv32.uMulOverflow" "bv64.sAddOverflow" "bv128.sAddOverflow"
    "bv64.sSubOverflow" "bv128.sSubOverflow" "bv64.sMulOverflow"
    "bv128.sMulOverflow" "bv64.sDivOverflow" "bv128.sDivOverflow"
    "bv64.uAddOverflow" "bv128.uAddOverflow" "bv64.uSubOverflow"
    "bv128.uSubOverflow" "bv64.uMulOverflow" "bv128.uMulOverflow"))

;; Font-lock rules
(defvar core-st-font-lock-keywords
  (let ((kw-re  (regexp-opt core-st-keywords  'symbols))
        (ty-re  (regexp-opt core-st-types     'symbols))
        (ct-re  (regexp-opt core-st-constants 'symbols))
        (op-re  (regexp-opt core-st-operators 'symbols))
        (bi-re  (concat "\\_<" (regexp-opt core-st-builtins t)
                        "\\(?:[^[:alnum:]_!.]\\|$\\)")))
    `((,kw-re . font-lock-keyword-face)
      (,ty-re . font-lock-type-face)
      (,ct-re . font-lock-constant-face)
      (,op-re . font-lock-keyword-face)
      (,bi-re 1 font-lock-builtin-face)
      ;; Attributes: @[...]
      ("@\\[[^]]*\\]" . font-lock-preprocessor-face)
      ;; Labels: [name]:
      ("\\[\\([a-zA-Z_][a-zA-Z0-9_]*\\)\\]\\s-*:" 1 font-lock-function-name-face)
      ;; Numeric literals
      ("\\b[0-9]+\\(?:\\.[0-9]+\\)?\\b" . font-lock-constant-face))))

;; Syntax table
(defvar core-st-mode-syntax-table
  (let ((st (make-syntax-table)))
    ;; // line comments
    (modify-syntax-entry ?/ ". 12" st)
    (modify-syntax-entry ?\n ">" st)
    ;; String literals
    (modify-syntax-entry ?\" "\"" st)
    ;; Backslash escapes in strings
    (modify-syntax-entry ?\\ "\\" st)
    ;; Brackets
    (modify-syntax-entry ?\( "()" st)
    (modify-syntax-entry ?\) ")(" st)
    (modify-syntax-entry ?\{ "(}" st)
    (modify-syntax-entry ?\} "){" st)
    (modify-syntax-entry ?\[ "(]" st)
    (modify-syntax-entry ?\] ")[" st)
    ;; Dot and underscore are symbol constituents
    (modify-syntax-entry ?. "_" st)
    (modify-syntax-entry ?_ "_" st)
    st))

;;;###autoload
(define-derived-mode core-st-mode prog-mode "Core.st"
  "Major mode for editing Strata Core (.core.st) files."
  :syntax-table core-st-mode-syntax-table
  (setq-local font-lock-defaults '(core-st-font-lock-keywords))
  (setq-local comment-start "// ")
  (setq-local comment-end ""))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.core\\.st\\'" . core-st-mode))

(provide 'core-st-mode)
;;; core-st-mode.el ends here
