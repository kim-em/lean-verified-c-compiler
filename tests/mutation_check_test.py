"""Unit tests of scripts/mutation_check.py's helpers (run by tests/run.sh):
the test-span classifier (decl_span, classify), the private scratch
copies (copy_private, copy_file), sharding (shard_of), the scope of
the mutations (trusted) and that every hunk applies (hunk_errors). Needs no Lean build. Prints one PASS/FAIL line per
test; exits non-zero if any fails.
Usage: python3 -I tests/mutation_check_test.py"""
import os
import shutil
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import mutation_check as mc  # noqa: E402

fails = 0


def check(name, ok):
    global fails
    print(("PASS " if ok else "FAIL ") + "mutation-check: " + name)
    if not ok:
        fails += 1


def span(text, name="t"):
    return mc.decl_span_lines(text.split("\n"), name)


work = tempfile.mkdtemp(prefix="vcc-mutation-test-")
try:
    # --- The classifier: an `opaque` (and every other command) after the
    #     named theorem ends its span, so an error there is not KILLED.
    src = ("theorem t : True := by\n"
           "  trivial\n"
           "\n"
           "opaque o : Nat\n"
           "theorem u : True := trivial\n")
    os.makedirs(os.path.join(work, "T"), exist_ok=True)
    with open(os.path.join(work, "T", "X.lean"), "w", encoding="utf-8") as f:
        f.write(src)
    m = dict(test=("T/X.lean", "t"))
    check("span of a theorem followed by opaque ends at the opaque", span(src) == (1, 4))
    st, _ = mc.classify(work, m, 1, "error: T/X.lean:4:7: unknown\n")
    check("an error in an opaque after the named test is ELSEWHERE", st == "ELSEWHERE")
    st, _ = mc.classify(work, m, 1, "error: ./T/X.lean:2:2: failed\n")
    check("an error inside the named test is KILLED", st == "KILLED")
    st, _ = mc.classify(work, m, 0, "")
    check("no error is SURVIVED", st == "SURVIVED")

    body = "theorem t : True := by\n  trivial\n"
    starts = ["opaque o : Nat", "axiom a : False", "instance : Inhabited Nat := ⟨0⟩",
              "abbrev A := Nat", "structure S where", "inductive I where", "class C where",
              "def d := 0", "lemma l : True := trivial", "example : True := trivial",
              "namespace N", "end N", "section", "open Nat", "set_option pp.all true",
              "#guard 1 = 1", "#eval 1", "@[simp] theorem s : True := trivial",
              "/-- doc -/", "/-! section doc -/", "private def p := 0", "protected def q := 0",
              "noncomputable def r := 0", "partial def f : Nat → Nat", "unsafe def g := 0",
              "nonrec def h := 0", "macro \"m\" : term => `(0)", "syntax \"s\" : term",
              "notation \"n\" => 0", "elab \"e\" : term => pure default", "variable (x : Nat)",
              "mutual", "initialize pure ()", "attribute [simp] foo", "universe u",
              "deriving instance Repr for Nat", "someFutureCommand x"]
    bad = [c for c in starts if span(body + c + "\n") != (1, 3)]
    check("every column-0 command ends the span", bad == [])

    # --- Lean ignores indentation between commands: an indented command
    #     after the test ends its span too (review 22).
    isrc = ("theorem t : True := by\n"
            "  trivial\n"
            "  opaque o : Nat\n"
            "theorem u : True := trivial\n")
    with open(os.path.join(work, "T", "I.lean"), "w", encoding="utf-8") as f:
        f.write(isrc)
    mi = dict(test=("T/I.lean", "t"))
    check("span of a theorem followed by an indented opaque ends at the opaque", span(isrc) == (1, 3))
    st, _ = mc.classify(work, mi, 1, "error: T/I.lean:3:9: unknown\n")
    check("an error in an indented opaque after the named test is ELSEWHERE", st == "ELSEWHERE")
    st, _ = mc.classify(work, mi, 1, "error: T/I.lean:2:2: failed\n")
    check("an error before the indented opaque is KILLED", st == "KILLED")
    istarts = ["opaque o : Nat", "axiom a : False", "instance : Inhabited Nat := ⟨0⟩",
               "abbrev A := Nat", "structure S where", "inductive I where", "class C where",
               "def d := 0", "theorem v : True := trivial", "example : True := trivial",
               "namespace N", "end N", "end", "section", "mutual", "universe u",
               "variable (x : Nat)", "attribute [simp] foo", "@[simp] theorem s : True := trivial",
               "private def p := 0", "noncomputable def r := 0", "@[simp] private def q := 0",
               "macro \"m\" : term => `(0)", "syntax \"s\" : term", "notation \"n\" => 0",
               "elab \"e\" : term => pure default", "initialize pure ()",
               "deriving instance Repr for Nat", "local notation \"x\" => 0"]
    bad = [c for c in istarts for ind in ("  ", "    ", "\t")
           if span(body + ind + c + "\n") != (1, 3)]
    check("every indented command-only keyword ends the span", bad == [])
    check("an indented named test is found", span("  theorem t : True := trivial\nopaque o : Nat\n") == (1, 2))
    check("an indented array literal continues the span",
          span("def t : Array Nat :=\n  #[1, 2]\nopaque o : Nat\n") == (1, 3))

    # A line that may or may not start a command inside the span, or a
    # name declared twice, is refused, here and as a setup error.
    def refused(text):
        try:
            span(text)
            return False
        except mc.SpanError:
            return True
    amb = ["open Nat in", "set_option pp.all true in", "/-- doc -/", "/-! doc -/", "@[simp]",
           "private x : Nat", "protected y : Nat", "#guard 1 = 1", "#eval 1", "local x"]
    bad = [c for c in amb if not refused(body + "  " + c + "\n  trivial\n")]
    check("an ambiguous indented line inside the span is refused", bad == [])
    check("an ambiguous line after the span is not refused",
          span(body + "opaque o : Nat\n  open Nat in\n") == (1, 3))
    check("a name declared twice is refused", refused(body + "namespace N\ntheorem t : True := trivial\n"))
    with open(os.path.join(work, "T", "A.lean"), "w", encoding="utf-8") as f:
        f.write(body + "  open Nat in\n  trivial\n")
    st, _ = mc.classify(work, dict(test=("T/A.lean", "t")), 1, "error: T/A.lean:2:2: failed\n")
    check("classify reports an undeterminable span as NOSPAN", st == "NOSPAN")
    errs = mc.test_span_errors(work, [dict(test=("T/A.lean", "t")), dict(test=("T/X.lean", "t")),
                                      dict(test=("T/X.lean", "missing"))])
    check("test_span_errors reports the ambiguous and the missing test only",
          len(errs) == 2 and "T/A.lean" in errs[0] and "missing" in errs[1])

    # --- Indented commands no list names (review 24): a command-shaped
    #     word not known as a term or tactic word is refused, so an error
    #     in such a command is never credited to the named test.
    uncommon = ["register_option foo : Bool := { defValue := false }", "declare_syntax_cat cat",
                "add_decl_doc foo", "initialize pure ()", "builtin_initialize pure ()",
                "run_cmd pure ()", "#check Nat", "register_simp_attr my_simp",
                "init_quot", "gen_injective_theorems% Nat", "someFutureCommand x".lower()]
    bad = [c for c in uncommon for ind in ("  ", "    ")
           if not refused(body + ind + c + "\n  trivial\n")
           and span(body + ind + c + "\n  trivial\n") != (1, 3)]
    check("an indented uncommon command inside the span is refused or ends it", bad == [])
    bad = [c for c in ["register_option foo : Bool := {}", "add_decl_doc foo", "run_cmd pure ()",
                       "register_simp_attr my_simp", "init_quot"]
           if not refused(body + "  " + c + "\n")]
    check("an indented unknown command-shaped word is refused", bad == [])
    # A comment delimiter or other non-identifier character directly after
    # the word ends it (review 25): `run_cmd/- c -/` is the word run_cmd.
    glued = ["run_cmd/- c -/ pure ()", "run_cmd-- c", "run_cmd/-c-/", "add_decl_doc/- x -/foo",
             "init_quot--", "register_simp_attr/- a -/ my_simp", "run_cmd\"x\""]
    bad = [c for c in glued if not refused(body + "  " + c + "\n")]
    check("an unknown word glued to a comment or other non-identifier character is refused",
          bad == [])
    check("FIRST_WORD stops at a comment delimiter",
          [mc.FIRST_WORD.match("  " + c).group(1) for c in ("run_cmd/- c -/", "run_cmd--x", "x.y'!")]
          == ["run_cmd", "run_cmd", "x.y'!"])
    with open(os.path.join(work, "T", "R.lean"), "w", encoding="utf-8") as f:
        f.write(body + "  register_option foo : Bool := { defValue := false }\n")
    st, _ = mc.classify(work, dict(test=("T/R.lean", "t")), 1, "error: T/R.lean:3:2: failed\n")
    check("an error in an indented register_option is not KILLED (NOSPAN)", st == "NOSPAN")
    check("no known continuation word is a command keyword",
          not mc.CONT_WORDS & {"register_option", "declare_syntax_cat", "add_decl_doc", "initialize",
                               "builtin_initialize", "run_cmd", "init_quot", "theorem", "def", "open",
                               "set_option", "end", "section", "namespace", "variable", "universe",
                               "omit", "include", "export", "attribute", "macro", "syntax",
                               "notation", "elab", "example", "instance", "mutual", "deriving"})
    tcont = ("theorem t : P := by\n"
             "  simp only [foo,\n"
             "    forall_eq]\n"
             "  exact h\n"
             "  s = x ∧\n"
             "    ctl ?_ e\n"
             "  ret_plain ▸ rfl\n"
             "  firstUnmapped_base h\n"
             "  letI := 0\n"
             "  X64.Step s\n"
             "  s₁.data\n"
             "opaque o : Nat\n")
    check("tactics, term continuations and identifiers continue the span", span(tcont) == (1, 12))
    # The two forms of #386: a `replace` tactic line, and an argument line
    # that begins with the hypothesis `ha` (VerifiedCC/C/SemTestsCompLit.lean
    # `lit_inits_no_conflict`, VerifiedCC/C/SemTestsComplex.lean
    # `complexPart_lvalue`).
    treplace = ("theorem t : P := by\n"
                "  replace hi := f hi; replace hj := f hj\n"
                "  exact h\n"
                "opaque o : Nat\n")
    check("a `replace` tactic line continues the span", span(treplace) == (1, 4))
    tha = ("theorem t : P := by\n"
           "  exact ⟨.mk rfl e hs (.blk rfl)\n"
           "      ha (.inl hal) (.blk rfl),\n"
           "    .mk rfl e hs (.blk rfl)\n"
           "      ha (.inl hal) (.blk rfl)⟩\n"
           "opaque o : Nat\n")
    check("an argument line beginning with `ha` continues the span", span(tha) == (1, 6))

    # --- #410's forms (#411). A check not marked "still" fails with
    #     main's parser (an error in the following command or in the
    #     literal could be misattributed, or the setup check stopped with
    #     a traceback); "still" marks a result main's parser already gave
    #     (a boundary, continuation or refusal the change keeps). LEAN_PRE
    #     makes the fixtures that need it valid Lean.
    def tryspan(text, name="t"):
        try:
            return span(text, name)
        except mc.SpanError:
            return "refused"
    # No `«` in it: that would refuse every raw opener after it (round 7).
    LEAN_PRE = ("import Lean\nopen Lean\nstructure R where\n  r : Syntax\n"
                "def ℀r : Syntax := .missing\ndef Lean.Syntax.r : Syntax := .missing\n"
                "instance : Coe Name Syntax := ⟨fun n => (mkIdent n).raw⟩\n")
    # deriving: the two command spellings end the span; a whole simple
    # class list on its line continues it; anything else is refused.
    pre = "structure S where\n  x : Nat\ntheorem t : True := trivial\n"
    for ind in ("", "  "):
        for cmd in ("deriving noncomputable instance Repr for S", "deriving noncomputable  instance Repr for S"):
            check(f"{'an indented' if ind else 'a column-0'} {cmd!r} ends the span",
                  tryspan(pre + ind + cmd + "\nopaque o : Nat\n") == (3, 4))
        check(f"still: {'an indented' if ind else 'a column-0'} `deriving instance` ends the span",
              tryspan(pre + ind + "deriving instance Repr for S\nopaque o : Nat\n") == (3, 4))
        for cmd in ("deriving noncomputable /- note -/ instance Repr for S",
                    "deriving /- note -/ noncomputable instance Repr for S",
                    "deriving /- note -/ instance Repr for S",
                    "deriving noncomputable\ninstance Repr for S",
                    "deriving\nnoncomputable instance Repr for S",
                    "deriving -- note\ninstance Repr for S"):
            check(f"{'still: an indented' if ind else 'a column-0'} {cmd!r} is refused",
                  tryspan(pre + ind + cmd + "\nopaque o : Nat\n") == "refused")
    check("still: a column-0 `deriving Repr` clause continues the span",
          tryspan("inductive t where\n  | a\nderiving Repr\nopaque o : Nat\n") == (1, 4))
    for cls in ("«Repr»", "@[expose] Repr"):
        check(f"still: a column-0 `deriving {cls}` clause continues the span",
              tryspan(f"inductive t where\n  | a\nderiving {cls}\nopaque o : Nat\n") == (1, 4))
    check("an indented `deriving Repr, BEq` clause continues the span",
          tryspan("inductive t where\n  | a\n  deriving Repr, BEq\nopaque o : Nat\n") == (1, 4))
    for src, still in [("inductive t where\n  | a\n  deriving Repr,\nBEq\naxiom o : Nat\n", True),
                       ("inductive t where\n  | a\n  deriving Repr\n, BEq\naxiom o : Nat\n", True),
                       ("inductive t where\n  | a\n  deriving Repr\n-- another\n, BEq\naxiom o : Nat\n", True),
                       ("inductive t where\n  | a\n  deriving @[expose]\nRepr\naxiom o : Nat\n", True),
                       ("inductive t where\n  | a\n  deriving @[expose\n]\nRepr\naxiom o : Nat\n", True),
                       ("inductive t where\n  | a\n  deriving Repr, @[expose\n]\nBEq\naxiom o : Nat\n", True),
                       ("def t := Nat\n  deriving (\nRepr)\naxiom o : Nat\n", True),
                       ("inductive t where\n  | a\nderiving Repr,\nBEq\naxiom o : Nat\n", False),
                       ("inductive t where\n  | a\nderiving Repr\n-- another\n, BEq\naxiom o : Nat\n", False),
                       # in a syntax quotation, a command is a term of the declaration
                       ("import Lean\ndef t : Lean.MacroM Lean.Syntax := `(command|\n"
                        "  deriving noncomputable instance Repr for S)\naxiom o : Nat\n", True),
                       ("import Lean\ndef t : Lean.MacroM Lean.Syntax := `(command|\n"
                        "deriving noncomputable instance Repr for S)\naxiom o : Nat\n", False)]:
        check(f"{'still: ' if still else ''}refused: {src.splitlines()[-3][:45]!r}...",
              tryspan(src) == "refused")
    # A block comment opened after a token, closed on a later line.
    check("a command after a comment opened after a token ends the span",
          tryspan("theorem t : True := by\n  trivial /- note\n-/ theorem u : True := trivial\n") == (1, 3))
    check("the declaration after such a comment is found",
          tryspan("theorem previous : True := trivial /- note\n-/ theorem t : True := trivial\n"
                  "axiom o : Nat\n") == (2, 3))
    check("still: a tactic after such a comment continues the span",
          tryspan("theorem t (h : True) : True := by\n  skip /- a\n  b\n-/exact h\nopaque o : Nat\n") == (1, 5))
    check("still: a clause after such a comment continues the span",
          tryspan("def t : Nat → Nat\n  | 0 => 0\n  | n + 1 => t n /- note\n-/ termination_by n => n\n"
                  "opaque o : Nat\n") == (1, 5))
    for w in ("run_cmd pure ()", "#guard true"):
        check(f"an undecidable {w.split()[0]!r} after such a comment is refused",
              tryspan("import Lean\ntheorem t : True := by\n  trivial /- note\n-/ " + w + "\nopaque o : Nat\n")
              == "refused")
    check("an unknown word after such a comment is refused",
          tryspan('def t (f : String → String) : String := f /- note\n-/ s!"ok"\nopaque o : Nat\n') == "refused")
    check("still: a comment opened after `|` in a quotation does not resume the scan",
          tryspan("import Lean\ndef t : Lean.MacroM Lean.Syntax := `(command| /- note\n"
                  "-/ theorem u : True := trivial)\naxiom o : Nat\n") == (2, 4))
    # Raw string literals.
    traw = ('theorem t : True := trivial\n'
            'def s : String := r#"a "quote\n'
            'opaque inside the string"#\n'
            'theorem u : True := by\n'
            '  trivial\n'
            'opaque o : Nat\n')
    check("a quote inside a raw string does not end it", tryspan(traw, "s") == (2, 4))
    check("a declaration after a raw string is found", tryspan(traw, "u") == (4, 6))
    check("a raw string closes only at a quote with the opener's number of `#`",
          tryspan('def t : String := r##"a "# b\nopaque inside"##\nopaque o : Nat\n') == (1, 3))
    check("a raw string without hashes is closed by its quote, with no escapes",
          tryspan('def t : String := r"a\\"\nopaque o : Nat\n') == (1, 2))
    check("a raw string after a bracket is one",
          tryspan('def t : List String := [r#"a "quote\nopaque inside the string"#]\nopaque o : Nat\n') == (1, 3))
    check("a projection after a raw string's closer on a later line is refused",
          tryspan('def t : Bool := !r#"a "quote\nopaque inside the string"#.isEmpty\nopaque o : Nat\n')
          == "refused")
    check("a raw string beginning a column-0 line is one",
          tryspan('def t : String :=\nr#"a "quote\nopaque inside"#\nopaque o : Nat\n') == (1, 4))
    check("a raw string beginning an indented line continues the span",
          tryspan('def t : String :=\n  r"value"\nopaque o : Nat\n') == (1, 3))
    check("still: an unknown word followed by a separate string is refused",
          tryspan('def t (r : String → String) : String :=\n  r "text"\nopaque o : Nat\n') == "refused")
    for form in ("℀r", "`r", "(x).r", ".r"):
        args = "(x : R) " if form == "(x).r" else ""
        check(f"a raw-string opener after {form[:-1]!r} is refused",
              tryspan(LEAN_PRE + f'def t {args}: CoreM Unit := throwErrorAt {form}"a \\"\nopaque inside"\n'
                      'axiom o : Nat\n') == "refused")
    check("still: a raw-string lookalike after a qualified identifier is not one",
          tryspan(LEAN_PRE + 'def t (x : R) : CoreM Unit := throwErrorAt x.r"a\\""\ndef u : String := "first\n'
                  'second"\n') == (8, 9))
    def opener_uncertain(line):
        if not hasattr(mc, "raw_opener"):  # main's parser has none: the checks fail
            return None
        try:
            mc.raw_opener(line, line.index('r"'))
            return False
        except mc.LexUncertain:
            return True
    # The token boundary alone, without the file-wide `«` guard.
    for line in ('throwErrorAt «X».r"a"', 'f p.1r"a"', 'x...r"a"', '#evalr"a"', '!x.r"a"', 'f \\r"a"'):
        check(f"raw_opener: an opener in {line!r} is not told apart", opener_uncertain(line) is True)
    for line, exp in [('f x.r"a"', None), ('f !r"a"', '"'), ('r"a"', '"'), ('f (r"a")', '"')]:
        check(f"raw_opener: {line!r} gives {exp!r}",
              opener_uncertain(line) is False and mc.raw_opener(line, line.index('r"')) == exp)
    # Round 6 of #411: a raw string, a deriving command or a resumed line
    # after text main's quote toggling may misplace (an escaped identifier,
    # an interpolation, a quotation) is refused; the raw opener's token
    # boundary; a line after a `deriving` clause must plainly start a command.
    check('a raw string after a numeric projection (`p.1r#"`) is refused',
          tryspan('import Lean\nopen Lean\ndef t (p : Syntax × Nat) : CoreM Unit := throwErrorAt p.1r#"a "quote\nopaque inside"#\naxiom o : Nat\n') == 'refused')
    check('a raw string after a `#` command word (`#evalr#"`) is refused',
          tryspan('theorem t0 : True := trivial\n#evalr#"a "quote\nopaque inside"#\ntheorem t : True := trivial\naxiom o : Nat\n') == 'refused')
    check("a raw-string opener after an escaped identifier's opener is refused",
          tryspan('theorem t («local r#"q"» : True) : True := trivial\ndef u := r#"foo"#\naxiom o : Nat\n') == 'refused')
    check('a raw-string opener after a `{` in a string (interpolation) is refused',
          tryspan('def t : String := s!"{r#"r##"q" end"#}"\ndef u := r##"foo"##\naxiom o : Nat\n') == 'refused')
    check('still: an operator line after a `deriving` clause is refused',
          tryspan('class C (n : Nat) (α : Type) where\n  n0 : Nat\ninstance : C 0 Nat := ⟨0⟩\ndef t := Nat\n  deriving C\n$ 0\naxiom o : Nat\n') == 'refused')
    check('still: an operator line after a `deriving` clause and a comment line is refused',
          tryspan('class C (n : Nat) (α : Type) where\n  n0 : Nat\ninstance : C 0 Nat := ⟨0⟩\ndef t := Nat\n  deriving C\n-- comment\n<| 0\naxiom o : Nat\n') == 'refused')
    check('still: an indented argument after a `deriving` clause is refused',
          tryspan('class C (n : Nat) (α : Type) where\n  n0 : Nat\ninstance : C 0 Nat := ⟨0⟩\ndef t := Nat\n  deriving C\n    0\naxiom o : Nat\n') == 'refused')
    check("a deriving command after an escaped identifier's opener is refused",
          tryspan('structure S where\n  x : Nat\ndef t («token\nderiving noncomputable instance Repr for S\n  X» : Nat) : Nat := 0\naxiom o : Nat\n') == 'refused')
    check('a deriving command after a `{` in a string is refused',
          tryspan('structure S where\n  x : Nat\ndef t : String := s!"{"text\nderiving noncomputable instance Repr for S"}"\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened in an escaped identifier is refused',
          tryspan('def t : Nat := by\n  let «name /- note\n-/ theorem u : True := trivial» := 0\n  exact 0\naxiom o : Nat\n') == 'refused')
    check('a declaration after a comment opened in an escaped identifier is refused',
          tryspan('def q : Nat := by\n  let «name /- note\n-/ theorem t : True := trivial» := 0\n  exact 0\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened in an interpolation is refused',
          tryspan('def t : String := s!"{"first /- note\n-/ theorem u : True := trivial"}"\naxiom o : Nat\n') == 'refused')
    check('a declaration after a comment opened in an interpolation is refused',
          tryspan('def q : String := s!"{"first /- note\n-/ theorem t : True := trivial"}"\naxiom o : Nat\n') == 'refused')
    check("still: a comment opened after `|` on a string's closing line does not resume the scan",
          tryspan('import Lean\ndef t : Lean.MacroM Lean.Syntax :=\n  let _ := "first\nsecond"; `(command| /- note\n-/ theorem u : True := trivial)\naxiom o : Nat\n') == (2, 6))
    check("a deriving command after a quotation on a string's closing line is refused",
          tryspan('import Lean\nstructure S where\n  x : Nat\ndef t : Lean.MacroM Lean.Syntax :=\n  let _ := "first\nsecond"; `(command|\nderiving noncomputable instance Repr for S)\naxiom o : Nat\n') == 'refused')
    check("code after a raw string's closer on its line is refused",
          tryspan('import Lean\ndef t : Lean.MacroM Lean.Syntax :=\n  let _ := r#"first\nsecond"#; `(command| /- note\n-/ theorem u : True := trivial)\naxiom o : Nat\n') == 'refused')
    check('still: a declaration after a comment opened after `|` in a quotation is not found',
          tryspan('import Lean\ndef q : Lean.MacroM Lean.Syntax := `(command| /- note\n-/ theorem t : True := trivial)\naxiom o : Nat\n') == None)
    check('a span main gets wrong in a file with a quotation is refused (the referee)',
          tryspan('import Lean\ntheorem t : True := trivial /- note\n-/ def u : Lean.MacroM Lean.Syntax := `(True)\naxiom o : Nat\n') == 'refused')
    check('a deriving command in a file with a quotation, where main is wrong, is refused',
          tryspan('structure S where\n  x : Nat\ntheorem t : True := trivial\nderiving noncomputable instance Repr for S -- `(\naxiom o : Nat\n') == 'refused')
    check('still: a plain `deriving instance` with `noncomputable` in a comment ends the span',
          tryspan('import Lean\nstructure S where\n  x : Nat\ndef t : Lean.MacroM Lean.Syntax := `(command| theorem u : True := trivial)\nderiving instance Repr for S -- noncomputable\naxiom o : Nat\n') == (4, 5))
    check("still: a span found before an uncertain raw-string opener stands",
          tryspan('def t : Nat := 0\ndef u : String := s!"{"a"}" ++ r#"x"#\naxiom o : Nat\n') == (1, 2))
    # Round 7 of #411: after a raw string the lexer state may differ from
    # main's; resuming only after an identifier, literal or bracket; the
    # duplicate check is main's.
    check('a `deriving` clause at the end of the file ends the span there',
          tryspan('inductive t where\n  | a\n  deriving Repr\n') == (1, 5))
    check('still: an escaped class name holding a comment opener is refused',
          tryspan('class «C /-» (α : Type) where\n  v : α\n-- -/\ninstance : «C /-» Nat := ⟨0⟩\n-- -/\ndef t := Nat\n  deriving «C /-»\ntheorem u : True := trivial\n-- -/\naxiom o : Nat\n') == 'refused')
    check('still: an escaped class name holding a quote is refused',
          tryspan('class «C"» (α : Type) where\n  v : α\n-- "\ninstance : «C"» Nat := ⟨0⟩\n-- "\ndef t := Nat\n  deriving «C"»\ntheorem u : True := trivial\n-- "\naxiom o : Nat\n') == 'refused')
    check('a raw string after the range operator `...` is refused',
          tryspan('def t (x : Nat) := x...r#"a " quote\n  opaque inside"#.length\naxiom o : Nat\n') == 'refused')
    check('a declaration exposed after a raw string and an interpolation is refused',
          tryspan('def q : String :=\n  let _ := r#"a " b"#\n  s!"{"first\ntheorem t : True := trivial"}"\naxiom o : Nat\n') == 'refused')
    check('a declaration exposed after a raw string and a quotation is refused',
          tryspan('import Lean\ndef q : Lean.MacroM Lean.Syntax := do\n  let _ := r#"a " b"#\n  `(command|\ntheorem t : True := trivial)\naxiom o : Nat\n') == 'refused')
    check('a declaration exposed after a raw string and an escaped identifier is refused',
          tryspan('def q : Nat :=\n  let _ := r#"a " b"#\n  let «some\ntheorem t : True := trivial» := 0\n  0\naxiom o : Nat\n') == 'refused')
    check('still: a span end exposed after a raw string and an interpolation is refused',
          tryspan('def t : String :=\n  let _ := r#"a " b"#\n  let x := s!"{"first\ntheorem u : True := trivial"}"\n  x\naxiom o : Nat\n') == 'refused')
    check('still: a span end exposed after a raw string and an escaped identifier is refused',
          tryspan('def t : Nat :=\n  let _ := r#"a " b"#\n  let «some\ntheorem u : True := trivial» := 0\n  0\naxiom o : Nat\n') == 'refused')
    check('still: a span end after a raw string that is not plainly a command is refused',
          tryspan('def t : String := r#"a "b"# ++\n"plain"\naxiom o : Nat\n') == 'refused')
    check("a command after a raw string's closer on its closing line is refused",
          tryspan('def t : String := r#"a "b\n"# theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: a comment opened after `|` does not resume the scan (constructor `theorem`)',
          tryspan('inductive t where\n  | /- ctor\n-/ theorem\naxiom o : Nat\n') == (1, 4))
    check('still: a comment opened after `|` does not resume the scan (constructor `opaque`)',
          tryspan('inductive t where\n  | /- ctor\n-/ opaque\naxiom o : Nat\n') == (1, 4))
    check('still: a constructor after a comment opened after `|` is not a declaration',
          tryspan('inductive q : Nat → Type where\n  | /- ctor\n-/ theorem t : q t\naxiom o : Nat\n') == None)
    check('still: a duplicate declaration after an uncertain raw opener is refused, as by main',
          tryspan('namespace A\ntheorem t : True := trivial\nend A\ndef u : String := r#"a "b"#\n#evalr"v"\ndef w : String := r#"c "d"#\nnamespace B\ntheorem t : True := trivial\nend B\n') == 'refused')
    # Round 8 of #411: main's parser referees files the toggling may
    # misplace and keeps its duplicate refusal; resuming follows the lexer's
    # openers; definite commands after raw strings and clauses.
    check('still: a column-0 `deriving.x` continues the span, as on main',
          tryspan('def deriving.x : Nat := 1\ndef t : Nat := 0 +\nderiving.x\naxiom o : Nat\n') == (2, 4))
    check("still: a column-0 `deriving'` continues the span, as on main",
          tryspan("def deriving' : Nat := 1\ndef t : Nat := 0 +\nderiving'\naxiom o : Nat\n") == (2, 4))
    check('still: a column-0 `deriving!` continues the span, as on main',
          tryspan('def deriving! : Nat := 1\ndef t : Nat := 0 +\nderiving!\naxiom o : Nat\n') == (2, 4))
    check('still: a column-0 `deriving?` continues the span, as on main',
          tryspan('def deriving? : Nat := 1\ndef t : Nat := 0 +\nderiving?\naxiom o : Nat\n') == (2, 4))
    check('still: a deriving clause inside an escaped identifier is refused',
          tryspan('def t («name\n  deriving Repr\n/- tail» : Nat) : Nat := 0\ntheorem u : True := trivial\n-- -/\n') == 'refused')
    check('still: a deriving clause inside an interpolation is refused',
          tryspan('def t : String := s!"{"name\n  deriving Repr\n/- tail"}"\ntheorem u : True := trivial\n-- -/\n') == 'refused')
    check('still: a nested comment inside a comment opened after `|` does not resume the scan',
          tryspan('inductive t where\n  | /- outer\n     words /- inner -/\n   -/ theorem\naxiom o : Nat\n') == (1, 5))
    check('still: a constructor after a nested comment is not a declaration',
          tryspan('inductive q : Nat → Type where\n  | /- outer\n     words /- inner -/\n   -/ theorem t : q t\naxiom o : Nat\n') == None)
    check('a command after a comment opened after `| private` is refused',
          tryspan('inductive t where\n  | private /- note\n    -/ theorem\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened after `| protected` is refused',
          tryspan('inductive t where\n  | protected /- note\n    -/ theorem\naxiom o : Nat\n') == 'refused')
    check('a declaration after a comment opened after `| private` is refused',
          tryspan('inductive q : Nat → Type where\n  | private /- note\n    -/ theorem t : q t\naxiom o : Nat\n') == 'refused')
    check('a command after a nested trailing comment ends the span',
          tryspan('theorem t : True := trivial /- outer /- inner -/\n-/ theorem u : True := trivial\naxiom o : Nat\n') == (1, 2))
    check('a command after the second of two comments on a line is refused',
          tryspan('theorem t : True := trivial /- first -/ /- second\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened after a string holding `/-` ends the span',
          tryspan('def t : String := "/-" /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == (1, 2))
    check('a command after a comment opened after a raw string is refused',
          tryspan('def t : String := r#"/-"# /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened after a raw closer `#` is refused',
          tryspan('def t : String := r#"value"# /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened after an escaped identifier is refused',
          tryspan('def «x» : Nat := 1\ndef t : Nat := «x» /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: an `open ... in` term after a raw string does not end the span',
          tryspan('def t : String := r#"a "b"# ++\nopen String in "c"\naxiom o : Nat\n') == 'refused')
    check('still: a `set_option ... in` term after a raw string does not end the span',
          tryspan('def t : String := r#"a "b"# ++\nset_option pp.universes true in "c"\naxiom o : Nat\n') == 'refused')
    check('a span in a file with an escaped identifier after a raw string is refereed',
          tryspan('def t : Nat :=\n  let _ := r#"a " b"#\n  let «some"» := 0\n  0\ntheorem u : True := trivial\ndef «close"» : Nat := 0\n') == 'refused')
    check('a span in a file with an interpolation after a raw string is refereed',
          tryspan('def t : Nat :=\n  let _ := r#"a " b"#\n  let _ := s!"{r#"a "b"#}"\n  0\ntheorem u : True := trivial\ndef «close"» : Nat := 0\n') == 'refused')
    check("a command later on a raw closer's line, after a bracket, is refused",
          tryspan('def t : String := (r#"hello\nworld"#) theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check("a command later on a raw closer's line, after an operand, is refused",
          tryspan('def t : String := r#"hello\nworld"# ++ "more" theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check("still: main's duplicate refusal stands (a deriving command in a raw string)",
          tryspan('structure S where\n  x : Nat\ndef t : String := r#"long " quote\nderiving noncomputable /- note -/ instance Repr for S\ntheorem t : True := trivial\nopaque still raw ""#\naxiom o : Nat\n') == 'refused')
    check("still: main's duplicate refusal stands (a deriving clause in a raw string)",
          tryspan('def t : String := r#"long " quote\nderiving Repr\n, BEq\ntheorem t : True := trivial\nopaque still raw ""#\naxiom o : Nat\n') == 'refused')
    check("still: main's duplicate refusal stands (a raw string in a raw string)",
          tryspan('def t : String := r#"long " quote\nr"content"\n  unexpected\ntheorem t : True := trivial\nopaque still raw ""#\naxiom o : Nat\n') == 'refused')
    check('still: an uncertain raw opener after the span invents no duplicate',
          tryspan('def t := 0\ndef a := r#"a "b"#\n#evalr#"fake "quote\ntheorem t : True := trivial\n"#\n') == (1, 2))
    check('a `run_cmd` ending a span after a raw string is refused',
          tryspan('import Lean\ndef t : String := r#"hello"#\nrun_cmd pure ()\naxiom o : Nat\n') == 'refused')
    # Round 9 of #411: only `|` gives main's skip after a comment; code
    # after a raw closer on its line is refused; `/--` is not definite.
    check('a command after a comment opened after `| public` is refused',
          tryspan('inductive t where\n  | public /- note\n    -/ theorem\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened after `| meta` is refused',
          tryspan('inductive t where\n  | meta /- note\n    -/ theorem\naxiom o : Nat\n') == 'refused')
    check('a declaration after a comment opened after `| public` is refused',
          tryspan('inductive q : Nat → Type where\n  | public /- note\n    -/ theorem t : q t\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened after a constructor named `local` is refused',
          tryspan('inductive t where\n  | local /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('a command after a comment opened after a constructor named `scoped` is refused',
          tryspan('inductive t where\n  | scoped /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('a declaration after a comment opened after a constructor named `local` is refused',
          tryspan('inductive q where\n  | local /- note\n-/ theorem t : True := trivial\naxiom o : Nat\n') == 'refused')
    check("still: a command after a one-line raw string's closer is refused",
          tryspan('def t : String := r#"first " bare"# theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check("still: a command after a one-line hashless raw string's closer is refused",
          tryspan('def t : String := r"first\\" theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: `run_cmd` after a raw closer on its line is refused',
          tryspan('import Lean\ndef t : String := r#"first " bare\n  content\nsecond"# run_cmd pure ()\naxiom o : Nat\n') == 'refused')
    check('still: `/-!` after a raw closer on its line is refused',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# /-! prose -/\naxiom o : Nat\n') == 'refused')
    check('still: `/--` after a raw closer on its line is refused',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# /-- doc -/\ntheorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: an attribute after a raw closer on its line is refused',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# @[simp]\ntheorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: `public` after a raw closer on its line is refused',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# public\n  theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: `meta` after a raw closer on its line is refused',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# meta\n  def u : Nat := 1\naxiom o : Nat\n') == 'refused')
    check('still: a comment after a raw closer on its line is refused',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: two comments after a raw closer on its line are refused',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# /- first -/ /- note\n-/ theorem u : True := trivial\naxiom o : Nat\n') == 'refused')
    check('still: a constructor doc comment after a raw string does not end the span',
          tryspan('inductive t where\n  | a (s : String := r#"a " bare"#)\n/-- belongs to b -/\n  | b\naxiom o : Nat\n') == 'refused')
    check('still: a constructor doc comment after `|` and a raw string does not end the span',
          tryspan('inductive t where\n  | a (s : String := r#"a " bare"#)\n  |\n/-- belongs to b -/\n  b\naxiom o : Nat\n') == 'refused')
    check('`deriving instance℀` (an identifier) is not the command',
          tryspan('class instance℀ (α : Type) where\n  n : Nat\ninstance : instance℀ Nat := ⟨0⟩\ndef t := Nat\nderiving instance℀\naxiom o : Nat\n') == 'refused')
    check('a `{` in a comment does not make the file murky',
          tryspan('-- "{"\nstructure S where\n  x : Nat\ntheorem t : True := trivial\nderiving noncomputable instance Repr for S\naxiom o : Nat\n') == (4, 5))
    check('still: an interpolation after a raw string makes the file murky',
          tryspan('def t : Nat :=\n  let _ := r#"a " b"#\n  let _ := s!"{1}"\n  0\ntheorem u : True := trivial\n') == 'refused')
    check('a `--` comment after a raw closer on its line is accepted',
          tryspan('def t : String := r#"first " bare\n  content\nsecond"# -- end of literal\naxiom o : Nat\n') == (1, 4))
    check("still: a string with balanced braces is read as plain",
          tryspan('def t : String := "int f() { return 0; }"\nopaque o : Nat\n') == (1, 2))
    # A named-test file that cannot be read.
    try:
        errs = mc.test_span_errors(work, [dict(test=("T/Gone.lean", "t"))])
    except OSError:
        errs = None
    check("a missing named-test file is a setup error, not a traceback",
          errs is not None and len(errs) == 1 and "T/Gone.lean" in errs[0] and "cannot be read" in errs[0])
    try:
        st, _ = mc.classify(work, dict(test=("T/Gone.lean", "t")), 1, "")
    except OSError:
        st = None
    check("classify reports a missing named-test file as NOTEST", st == "NOTEST")
    with open(os.path.join(work, "T", "Bad.lean"), "wb") as f:
        f.write(b"theorem t : True := trivial\n\xff\n")
    try:
        errs = mc.test_span_errors(work, [dict(test=("T/Bad.lean", "t"))])
    except ValueError:
        errs = None
    check("a named-test file that is not UTF-8 is a setup error, not a traceback",
          errs is not None and len(errs) == 1 and "cannot be read" in errs[0])
    try:
        st, det = mc.classify(work, dict(test=("T/Bad.lean", "t")), 1, "")
    except ValueError:
        st, det = None, ""
    check("classify reports a named-test file that is not UTF-8 as NOTEST", st == "NOTEST" and "T/Bad.lean" in det)

    # Continuations in column 0, blank lines and comments do not end it.
    cont = ("def t : Nat → Nat\n"
            "| 0 => 0\n"
            "| n + 1 => t n\n"
            "termination_by n => n\n"
            "decreasing_by\n"
            "  omega\n"
            "\n"
            "-- a comment\n"
            "/- a plain block comment\n"
            "theorem notADecl : True := trivial\n"
            "-/\n"
            "  -- indented\n"
            "where\n"
            "  aux := 0\n"
            "theorem next : True := trivial\n")
    check("match arms, clauses, blank lines and comments continue the span", span(cont) == (1, 15))
    strs = ('def t : String := "line one\n'
            'opaque inside the string\n'
            'still"\n'
            "  ++ toString '\"'\n"
            "opaque o : Nat\n")
    check("column-0 text inside a string literal does not end the span", span(strs) == (1, 5))
    nested = ("theorem t : True := by\n"
              "  /- outer /- inner -/\n"
              "opaque still_comment\n"
              "  -/\n"
              "  trivial\n"
              "opaque o : Nat\n")
    check("nested block comments are skipped", span(nested) == (1, 6))
    check("a doc comment after the test ends its span",
          span(body + "/-- doc\nof the next -/\ntheorem u : True := trivial\n") == (1, 3))
    check("a test introduced by attributes and modifiers is found",
          span("@[simp] private theorem t : True := trivial\nopaque o : Nat\n") == (1, 2))
    check("a test whose name is only a prefix is not found", span("theorem t' : True := trivial\n") is None)
    check("a test inside a block comment is not found",
          span("/-\ntheorem t : True := trivial\n-/\n") is None)
    check("a test at the end of the file spans to the end", span(body) == (1, 4))

    # --- Leading block comments (review 23): a line is judged by its
    #     first token after them, so `/- note -/ opaque other` ends the
    #     span; nested and several comments, and ones closing on a later
    #     line, are skipped first.
    lead = ["/- note -/ opaque other : Nat := 0", "/- a -/ /- b -/ opaque o : Nat",
            "/- a /- nested -/ still -/ opaque o : Nat", "/- n -/ someFutureCommand x",
            "/- n -/ /-- doc -/", "/- n -/ @[simp] theorem s : True := trivial",
            "/- n -/\topaque o : Nat", "/- multi\nline -/ opaque o : Nat",
            "/- multi /- nested\n-/ still\n -/ opaque o : Nat",
            "  /- n -/ opaque o : Nat", "  /- multi\n  -/ opaque o : Nat"]
    # (A multi-line comment's earlier lines stay in the span; the span
    # ends at the line holding the token, where its errors are reported.)
    bad = [c for c in lead if span(body + c + "\n") != (1, 3 + c.count("\n"))]
    check("a command after leading block comments ends the span", bad == [])
    lcont = ["/- n -/ -- a line comment", "/- n -/", "/- n -/ | 0 => 0", "/- a -/ /- b -/",
             "  /- n -/ trivial", "/- multi\nline -/", "  /- multi\n -/ simp"]
    bad = [c for c in lcont if span(body + c + "\nopaque o : Nat\n")
           != (1, 3 + c.count("\n") + 1)]
    check("a continuation after leading block comments continues the span", bad == [])
    bad = [c for c in ["/- n -/ open Nat in", "/- a -/ /- b -/ #guard 1 = 1", "/- n -/ @[simp]"]
           if not refused(body + "  " + c + "\n  trivial\n")]
    check("an ambiguous token after leading block comments is refused", bad == [])
    check("a test after a leading block comment is found",
          span("/- c -/ theorem t : True := trivial\nopaque o : Nat\n") == (1, 2))
    check("a second declaration after a leading block comment is refused",
          refused(body + "/- c -/ theorem t : True := trivial\n"))
    check("a span running into an unterminated block comment is refused",
          refused(body + "/- never closed\nopaque o : Nat\n"))
    with open(os.path.join(work, "T", "L.lean"), "w", encoding="utf-8") as f:
        f.write(body + "/- note -/ opaque other : Nat := 0\n")
    ml = dict(test=("T/L.lean", "t"))
    st, _ = mc.classify(work, ml, 1, "error: T/L.lean:3:18: failed\n")
    check("an error in an opaque after a leading comment is ELSEWHERE", st == "ELSEWHERE")
    with open(os.path.join(work, "T", "U.lean"), "w", encoding="utf-8") as f:
        f.write(body + "/- never closed\nopaque o : Nat\n")
    st, _ = mc.classify(work, dict(test=("T/U.lean", "t")), 1, "error: T/U.lean:2:2: failed\n")
    check("classify reports a span into an unterminated comment as NOSPAN", st == "NOSPAN")

    # --- Private copies: a symlinked `.lake/build` (e.g. a shared cache)
    #     is copied through, so writing into the copy leaves it intact.
    shared = os.path.join(work, "shared-build")
    os.makedirs(shared)
    with open(os.path.join(shared, "x.olean"), "w") as f:
        f.write("shared")
    src_lake = os.path.join(work, "src", ".lake")
    os.makedirs(src_lake)
    os.symlink(shared, os.path.join(src_lake, "build"))
    dst = os.path.join(work, "dst", ".lake")
    mc.copy_private(src_lake, dst)
    b = os.path.join(dst, "build")
    check("a symlinked .lake/build is copied as a real directory",
          os.path.isdir(b) and not os.path.islink(b)
          and open(os.path.join(b, "x.olean")).read() == "shared")
    with open(os.path.join(b, "x.olean"), "w") as f:
        f.write("mutant")
    with open(os.path.join(b, "new.olean"), "w") as f:
        f.write("mutant")
    check("writes to the copy's build do not reach the shared build",
          open(os.path.join(shared, "x.olean")).read() == "shared"
          and sorted(os.listdir(shared)) == ["x.olean"])
    # The per-mutant copy of a copy is private too.
    mc.copy_private(os.path.join(work, "dst"), os.path.join(work, "dst2"))
    check("a copy of the baseline has no symlink",
          not any(os.path.islink(os.path.join(d, n))
                  for d, ds, fs in os.walk(os.path.join(work, "dst2")) for n in ds + fs))
    # A dangling symlink is refused with a clear error.
    os.symlink(os.path.join(work, "nowhere"), os.path.join(src_lake, "dangling"))
    try:
        mc.copy_private(src_lake, os.path.join(work, "dst3"))
        check("a dangling symlink is refused", False)
    except mc.CopyError as e:
        check("a dangling symlink is refused", "dangling or cyclic symlink" in str(e))
    # --- Module names: a test of the `Tests` library (srcDir tests/lean)
    #     is built by its module name, without the source directory.
    check("module_of: a VerifiedCC file", mc.module_of("VerifiedCC/C/SemTests.lean") == "VerifiedCC.C.SemTests")
    check("module_of: a Tests file", mc.module_of("tests/lean/IntakeTests.lean") == "IntakeTests")
    # --- Sharding: shards I/N for I = 1..N partition the list, in order,
    #     and a malformed shard is refused.
    ms = [dict(id=str(k)) for k in range(23)]
    parts = [mc.shard_of(ms, (i, 5)) for i in range(1, 6)]
    check("shards partition the list",
          sorted((m["id"] for p in parts for m in p), key=int) == [m["id"] for m in ms])
    check("shard I/N holds the indices I-1 modulo N",
          [m["id"] for m in parts[1]] == ["1", "6", "11", "16", "21"])
    check("shard 1/1 is the whole list", mc.shard_of(ms, (1, 1)) == ms)
    check("no shard is the whole list", mc.shard_of(ms, None) == ms)
    check("parse_shard: 2/40", mc.parse_shard("2/40") == (2, 40))
    check("parse_shard: malformed shards refused",
          all(mc.parse_shard(a) is None for a in ["0/4", "5/4", "1/0", "1", "a/b", "1/4x", ""]))
    check("the shards of the real list together hold it",
          sum(len(mc.shard_of(mc.MUTATIONS, (i, 8))) for i in range(1, 9)) == len(mc.MUTATIONS))
    # --- Scope: every mutation changes trusted code.
    out = [m["id"] for m in mc.MUTATIONS if not mc.trusted(m["file"])]
    check("every mutation's file is trusted code (scripts/mutation_trim.py removes the others)"
          + (": " + ", ".join(out[:5]) if out else ""), not out)
    # --- copy_file: the copy (a reflink where the filesystem has them) is
    #     a file of its own, with the source's contents and mode.
    a = os.path.join(work, "cf-a")
    with open(a, "w") as f:
        f.write("source")
    os.chmod(a, 0o640)
    b = mc.copy_file(a, os.path.join(work, "cf-b"))
    with open(b, "a") as f:
        f.write(" changed")
    check("copy_file: same contents and mode, writes not shared",
          open(a).read() == "source" and open(b).read() == "source changed"
          and (os.stat(b).st_mode & 0o777) == 0o640 and not os.path.islink(b))
    # Both branches of copy_file, forced: the reflink (FICLONE) when the
    # ioctl succeeds, with no plain copy; the plain copy when it fails.
    calls = []
    real_ioctl, real_copyfile = mc.fcntl.ioctl, mc.shutil.copyfile
    try:
        c = os.path.join(work, "cf-c")

        def clone(fd, req, arg):
            # FICLONE is _IOW(0x94, 9, int); it is issued on the
            # destination, with the source's descriptor as its argument.
            dst_st, src_st = os.fstat(fd), os.fstat(arg)
            calls.append(("ioctl", req == (1 << 30) | (4 << 16) | (0x94 << 8) | 9,
                          (dst_st.st_ino, dst_st.st_dev) == (os.stat(c).st_ino, os.stat(c).st_dev),
                          (src_st.st_ino, src_st.st_dev) == (os.stat(a).st_ino, os.stat(a).st_dev)))
        mc.fcntl.ioctl = clone
        mc.shutil.copyfile = lambda s, d: calls.append(("copyfile",))
        mc.copy_file(a, c)
        check("copy_file: FICLONE on the destination from the source, no plain copy",
              calls == [("ioctl", True, True, True)])
        calls.clear()
        # The real clone, the plain copy disabled, where reflinks exist.
        mc.fcntl.ioctl = real_ioctl
        mc.shutil.copyfile = lambda s, d: (_ for _ in ()).throw(AssertionError("plain copy"))
        try:
            e = mc.copy_file(a, os.path.join(work, "cf-e"))
            check("copy_file: a real reflink has the source's contents", open(e).read() == "source")
        except AssertionError:
            check("copy_file: a real reflink (none on this filesystem, so not exercised)", True)

        def refuse(fd, req, arg):
            calls.append(("ioctl", req))
            raise OSError(95, "Operation not supported")
        mc.fcntl.ioctl = refuse
        mc.shutil.copyfile = real_copyfile
        d = mc.copy_file(a, os.path.join(work, "cf-d"))
        check("copy_file: a plain copy when FICLONE fails",
              calls == [("ioctl", mc.FICLONE)] and open(d).read() == "source")
    finally:
        mc.fcntl.ioctl, mc.shutil.copyfile = real_ioctl, real_copyfile
    # A named pipe in the tree is refused at once (open would block on it).
    fsrc = os.path.join(work, "fifo-src")
    os.makedirs(fsrc)
    os.mkfifo(os.path.join(fsrc, "pipe"))
    try:
        mc.copy_private(fsrc, os.path.join(work, "fifo-dst"))
        check("a named pipe in the copied tree is refused", False)
    except mc.CopyError as e:
        check("a named pipe in the copied tree is refused", "not a regular file" in str(e))
    # --- Scope by exact path: a test file beside a trusted file is not trusted.
    check("trusted: ImageCheck.lean, not ImageCheckTests.lean or ImageFast.lean",
          mc.trusted("VerifiedCC/Target/ImageCheck.lean")
          and not mc.trusted("VerifiedCC/Target/ImageCheckTests.lean")
          and not mc.trusted("VerifiedCC/Target/ImageFast.lean")
          and mc.trusted("VerifiedCCSpec/C/Step.lean") and not mc.trusted("Driver/Build.lean"))
    # --- scripts/mutation_trim.py: the document's rows and sections.
    import mutation_trim as mt  # noqa: E402
    doc = "\n".join([
        "# T", "", "## Mutations and results", "",
        "| Mutation | File |", "|---|---|", "| `keep-a` | Spec |", "| `gone-a` | Driver |", "",
        "### Gone only", "", "Prose of `gone-b`.", "",
        "| Mutation | File |", "|---|---|", "| `gone-b` | Driver |", "",
        "### Mixed", "", "About `keep-b`.", "",
        "| Mutation | File |", "|---|---|", "| `keep-b` | Spec |", "| `gone-c` | Driver |", "",
        "### Unrelated", "", "A note naming no mutation.", ""])
    new, _ = mt.trim_doc(doc, {"gone-a", "gone-b", "gone-c"}, {"keep-a", "keep-b"})
    check("trim_doc: a deleted mutation's row under *Mutations and results* goes", "gone-a" not in new)
    check("trim_doc: a section of deleted mutations only goes", "### Gone only" not in new and "gone-b" not in new)
    check("trim_doc: a mixed section keeps its kept rows", "### Mixed" in new and "keep-b" in new and "gone-c" not in new)
    check("trim_doc: a section naming no mutation stays", "### Unrelated" in new and "A note naming no mutation." in new)
    # --- scripts/mutation_trim.py: the script's entries and comments.
    src = "\n".join([
        'DRV_X = "Driver/X.lean"', "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),', "]", "",
        "# A maintenance note standing alone.", "",
        "# The driver's block.", "MUTATIONS += [",
        '    dict(id="g", what="", file=DRV_X, hunks=[], test=("t", "t")),', "]", ""])
    new, dropped = mt.trim_script(src)
    check("trim_script: the untrusted entry, its empty block and its constant go",
          dropped == ["g"] and 'id="g"' not in new and "The driver's block." not in new
          and "Driver/X.lean" not in new and 'id="k"' in new)
    check("trim_script: a comment that stood alone before the run stays",
          "# A maintenance note standing alone." in new)
    shared = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")), '
        'dict(id="g", what="", file="Driver/X.lean", hunks=[], test=("t", "t")),', "]", ""])
    try:
        mt.trim_script(shared)
        check("trim_script: entries sharing a line are refused", False)
    except mt.TrimError as e:
        check("trim_script: entries sharing a line are refused", "shares its lines" in str(e))
    lastb = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file="Driver/X.lean", hunks=[], test=("t", "t"))]', ""])
    try:
        mt.trim_script(lastb)
        check("trim_script: an entry sharing the closing bracket is refused", False)
    except mt.TrimError as e:
        check("trim_script: an entry sharing the closing bracket is refused", "shares its lines" in str(e))
    uni = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="λ", file="VerifiedCCSpec/S.lean",',
        '         hunks=[("fun x ↦ x", "fun x ↦ λ")], test=("t", "t")),',
        '    dict(id="g", what="", file="Driver/X.lean", hunks=[], test=("t", "t")),', "]", ""])
    new, dropped = mt.trim_script(uni)
    check("trim_script: an entry with non-ASCII text on its last line owns its lines",
          dropped == ["g"] and 'hunks=[("fun x ↦ x", "fun x ↦ λ")]' in new)
    blanks = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean",',
        '         hunks=[("""a\n\n\n\n\nb""", "c")], test=("t", "t")),', "]", "",
        "MUTATIONS += [",
        '    dict(id="g", what="", file="Driver/X.lean", hunks=[], test=("t", "t")),', "]", "", "", "", ""])
    new, _ = mt.trim_script(blanks)
    check("trim_script: blank lines inside a kept hunk's string are kept, byte for byte",
          '"""a\n\n\n\n\nb"""' in new)
    shared_const = "\n".join([
        'OTHER = 1; DRV_Y = "Driver/Y.lean"', "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file=DRV_Y, hunks=[], test=("t", "t")),', "]", ""])
    new, _ = mt.trim_script(shared_const)
    check("trim_script: a constant sharing its line with other code is left, the other code kept",
          "OTHER = 1" in new)
    multi_const = "\n".join([
        "DRV_Z = (", '    "Driver/Z.lean")', "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file=DRV_Z, hunks=[], test=("t", "t")),', "]", ""])
    new, _ = mt.trim_script(multi_const)
    check("trim_script: a constant on several lines is removed whole", "DRV_Z" not in new and "Driver/Z" not in new)
    note = "\n".join([
        "## Mutations and results", "", "Intro naming `keep-a` and `gone-a`.", "",
        "## Sec", "", "About `keep-b`.", "",
        "A note naming no mutation.", "", "| Mutation | File |", "|---|---|", "| `gone-b` | Driver |", ""])
    new, mixed = mt.trim_doc(note, {"gone-a", "gone-b"}, {"keep-a", "keep-b"})
    check("trim_doc: an unrelated note above an emptied table stays, and is reported",
          "A note naming no mutation." in new and "gone-b" not in new
          and any(not ids for _, ids in mixed))
    check("trim_doc: a deleted mutation named under *Mutations and results* is reported",
          ("## Mutations and results", ["gone-a"]) in mixed)
    check("trusted: a path with .. is not trusted",
          not mc.trusted("VerifiedCCSpec/../Driver/Build.lean") and not mc.trusted("/VerifiedCCSpec/X.lean"))
    check("mutation_trim: an unknown option is refused before anything is read or written",
          mt.main(["--dryrun"]) == 2 and mt.main(["--help"]) == 0)
    nested = "\n".join([
        "## Mutations and results", "",
        "## Parent", "", "| Mutation | File |", "|---|---|", "| `gone-p` | Driver |", "",
        "### Child", "", "| Mutation | File |", "|---|---|", "| `keep-c` | Spec |", "",
        "## Next", "", "About `keep-n`.", ""])
    new, _ = mt.trim_doc(nested, {"gone-p"}, {"keep-c", "keep-n"})
    nested2 = nested.replace("## Parent", "## Parent of `gone-p`")
    new2, mixed2 = mt.trim_doc(nested2, {"gone-p"}, {"keep-c", "keep-n"})
    check("trim_doc: a kept parent heading naming a deleted mutation is reported",
          any(h.startswith("## Parent") and ids == ["gone-p"] for h, ids in mixed2))
    fence = "\n".join([
        "## Mutations and results", "", "## Sec", "", "About `keep-a`.", "", "```",
        "## Description of `gone-a`", "| `gone-a` | x |", "```", "", "After the fence.", ""])
    new3, _ = mt.trim_doc(fence, {"gone-a"}, {"keep-a"})
    check("trim_doc: headings and rows in fenced code are not sections or rows",
          new3.count("```") == 2 and "## Description of `gone-a`" in new3 and "After the fence." in new3)
    fence2 = "\n".join([
        "## Mutations and results", "", "## Prose only", "", "Some prose naming no kept mutation.", "",
        "```", "| `gone-a` | x |", "```", ""])
    new4, _ = mt.trim_doc(fence2, {"gone-a"}, {"keep-a"})
    check("trim_doc: a deleted mutation named only in fenced code does not drop the section",
          "## Prose only" in new4 and "Some prose" in new4)
    fence3 = "\n".join([
        "## Mutations and results", "", "## Sec", "", "About `keep-a`.", "", "````markdown",
        "```", "| `gone-a` | x |", "```", "````", ""])
    new5, _ = mt.trim_doc(fence3, {"gone-a"}, {"keep-a"})
    check("trim_doc: a shorter fence inside a longer one does not close it",
          "| `gone-a` | x |" in new5 and new5.count("````") == 2)
    alias = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file=REMOVED_ALIAS, hunks=[], test=("t", "t")),', "]", ""])
    new6, dropped6 = mt.trim_script(alias)
    check("trim_script: an entry naming a path alias no longer defined is removed (the script then runs)",
          dropped6 == ["g"] and "REMOVED_ALIAS" not in new6)
    sharedb = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),', "]",
        "MUTATIONS += [",
        '    dict(id="g", what="", file="Driver/X.lean", hunks=[], test=("t", "t")),', "]; OTHER = 42", ""])
    try:
        mt.trim_script(sharedb)
        check("trim_script: an emptied block sharing its closing line is refused", False)
    except mt.TrimError as e:
        check("trim_script: an emptied block sharing its closing line is refused", "shares its lines" in str(e))
    check("trim_doc: a dropped section's heading stays above a kept subsection",
          "## Parent" in new and "gone-p" not in new
          and new.index("## Parent") < new.index("### Child") < new.index("## Next"))
    # --- The CLI applies --shard to the whole list, then the identifiers.
    import subprocess  # noqa: E402

    def listed(*args):
        r = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "mutation_check.py"), "--list", *args],
                           capture_output=True, text=True)
        return [ln.split()[0] for ln in r.stdout.splitlines() if ln.strip()], r.returncode
    ids3, rc = listed("--shard", "2/3")
    check("--list --shard 2/3 lists the indices 1 modulo 3",
          rc == 0 and ids3 == [m["id"] for m in mc.MUTATIONS[1::3]])
    pick = [mc.MUTATIONS[1]["id"], mc.MUTATIONS[2]["id"]]
    ids, rc = listed("--shard", "2/3", *pick)
    check("--list --shard with identifiers: those of the shard only",
          rc == 0 and ids == [pick[0]])
    _, rc = listed("--shard", "4/3")
    check("--shard 4/3 is refused", rc != 0)
    # --- Lake runs without the shared artifact cache: every lake command
    #     goes through `run`, whose environment sets LAKE_ARTIFACT_CACHE=false.
    seen = []
    real_sub = mc.subprocess.run

    class _P:
        returncode, stdout = 0, ""
    try:
        mc.subprocess.run = lambda cmd, **kw: seen.append((cmd, kw.get("env"))) or _P()
        mc.run(["lake", "build", "X"], work)
        mc.run(["git", "status"], work)
    finally:
        mc.subprocess.run = real_sub
    check("run: a lake command runs with LAKE_ARTIFACT_CACHE=false",
          seen[0][1] is not None and seen[0][1].get("LAKE_ARTIFACT_CACHE") == "false"
          and seen[0][1].get("PATH") == os.environ.get("PATH"))
    check("run: another command keeps the caller's environment", seen[1][1] is None)
    with open(os.path.join(ROOT, "scripts", "mutation_check.py"), encoding="utf-8") as f:
        msrc = f.read()
    import re  # noqa: E402
    lake_calls = re.findall(r"(\w+)\(\[\"lake\"", msrc)
    check("run: every lake command of mutation_check.py goes through run", lake_calls and set(lake_calls) == {"run"})

    # --- hunk_errors: every hunk applies, in turn, exactly once.
    hdir = os.path.join(work, "hunks")
    os.makedirs(os.path.join(hdir, "T"), exist_ok=True)
    with open(os.path.join(hdir, "T", "H.lean"), "w", encoding="utf-8") as f:
        f.write("def a := 1\ndef b := 2\ndef b' := 2\n")

    def hm(i, *hunks, file="T/H.lean"):
        return dict(id=i, file=file, hunks=list(hunks), test=("T/H.lean", "t"))
    fresh = hm("fresh", ("def a := 1", "def a := 0"))
    stale = hm("stale", ("def a := 7", "def a := 0"))
    dup = hm("dup", (":= 2", ":= 3"))
    seq = hm("seq", ("def a := 1", "def a := 5"), ("def a := 5", "def a := 6"))
    gone = hm("gone", ("def a := 1", "def a := 0"), ("def a := 1", "def a := 2"))
    nofile = hm("nofile", ("x", "y"), file="T/None.lean")
    pkg = hm("pkg", ("x", "y"), file=".lake/packages/P/X.lean")
    os.makedirs(os.path.join(hdir, ".lake", "packages", "Q"), exist_ok=True)
    pkgq = hm("pkgq", ("x", "y"), file=".lake/packages/Q/Gone.lean")
    errs = mc.hunk_errors(hdir, [fresh, stale, dup, seq, gone, nofile, pkg, pkgq])
    check("hunk_errors: a hunk that occurs once applies", not any(e.startswith("fresh:") for e in errs))
    check("hunk_errors: a stale hunk (no occurrence) is reported",
          any(e.startswith("stale:") and "occurs 0 times" in e for e in errs))
    check("hunk_errors: an ambiguous hunk (two occurrences) is reported",
          any(e.startswith("dup:") and "occurs 2 times" in e for e in errs))
    check("hunk_errors: hunks apply in turn, a later one to the earlier's result",
          not any(e.startswith("seq:") for e in errs) and any(e.startswith("gone:") for e in errs))
    check("hunk_errors: a missing file is reported, one of an uninstalled package skipped",
          any(e.startswith("nofile:") for e in errs) and not any(e.startswith("pkg:") for e in errs))
    check("hunk_errors: a missing file of an installed package is reported",
          any(e.startswith("pkgq:") for e in errs))
    # A package's hunks wait for the baseline build, which checks the
    # package out at the manifest's pin; the others are checked before it.
    with open(os.path.join(hdir, ".lake", "packages", "Q", "Y.lean"), "w", encoding="utf-8") as f:
        f.write("def old := 1\n")
    pinned = hm("pinned", ("def new := 1", "def new := 2"), file=".lake/packages/Q/Y.lean")
    pre = mc.setup_errors(hdir, [stale, pinned], built=False)
    post = mc.setup_errors(hdir, [stale, pinned], built=True)
    check("setup_errors: a package's hunk is not checked before the build, the others are",
          any(e.startswith("stale:") for e in pre) and not any(e.startswith("pinned:") for e in pre))
    check("setup_errors: a package's hunk is checked after the build, only it",
          any(e.startswith("pinned:") for e in post) and not any(e.startswith("stale:") for e in post))
    shutil.rmtree(os.path.join(hdir, ".lake", "packages", "Q"))
    post = mc.setup_errors(hdir, [pinned], built=True)
    check("setup_errors: after the build, a package's missing target is reported though the package is absent",
          any(e.startswith("pinned:") and "no file" in e for e in post))

    # --- pinned_source: a package's files at its pin. In a checkout a
    #     missing file is reported, and so is every failed lookup; only a
    #     package with no checkout is skipped.
    import subprocess  # noqa: E402
    head_before = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True,
                                 env=mc.git_env())
    # The fixture's Git ignores the user's and the system's configuration
    # (a signing or hook setting there must not break the suite).
    # SHA-1 fixtures and the files ref backend, whatever the defaults (a
    # Git without either setting ignores it).
    genv = dict(mc.git_env(), GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                GIT_DEFAULT_HASH="sha1", GIT_DEFAULT_REF_FORMAT="files")
    pk = os.path.join(hdir, ".lake", "packages")
    prepo = os.path.join(pk, "R")
    os.makedirs(prepo)
    gcfg = ["-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null"]

    def g(repo, *args):
        return subprocess.run(["git", "-C", repo, *gcfg, *args], check=True, env=genv, capture_output=True,
                              text=True).stdout.strip()
    subprocess.run(["git", "init", "-q", prepo], check=True, env=genv)
    with open(os.path.join(prepo, "A.lean"), "w", encoding="utf-8", newline="") as f:
        f.write("def pinned := 1 -- \u27e8\u27e9\r\ndef two := 2\r\n")
    with open(os.path.join(prepo, "Lost.lean"), "w", encoding="utf-8") as f:
        f.write("def lost := 1\n")
    os.makedirs(os.path.join(prepo, "Dir"))
    with open(os.path.join(prepo, "Dir", "In.lean"), "w", encoding="utf-8") as f:
        f.write("def inner := 1\n")
    os.symlink("A.lean", os.path.join(prepo, "Link.lean"))
    g(prepo, "-c", "core.autocrlf=false", "add", "A.lean", "Lost.lean", "Dir/In.lean", "Link.lean")
    g(prepo, "commit", "-q", "-m", "pin")
    rev = g(prepo, "rev-parse", "HEAD")
    lost = g(prepo, "rev-parse", f"{rev}:Lost.lean")
    # The checkout moves past the pin (HEAD is another commit), and one
    # pinned blob is lost.
    with open(os.path.join(prepo, "A.lean"), "w", encoding="utf-8") as f:
        f.write("def later := 1\n")
    g(prepo, "commit", "-q", "-am", "later")
    os.remove(os.path.join(prepo, ".git", "objects", lost[:2], lost[2:]))
    # A checkout without the pinned commit; a package directory that is no
    # Git checkout (Git must not look in an enclosing repository).
    subprocess.run(["git", "init", "-q", os.path.join(pk, "W")], check=True, env=genv)
    os.makedirs(os.path.join(pk, "N"))
    # A checkout whose .git is a file (--separate-git-dir), at the pin.
    subprocess.run(["git", "init", "-q", "--separate-git-dir", os.path.join(work, "sgit"), os.path.join(pk, "S")],
                   check=True, env=genv)
    with open(os.path.join(pk, "S", "A.lean"), "w", encoding="utf-8") as f:
        f.write("def sep := 1\n")
    g(os.path.join(pk, "S"), "add", "A.lean")
    g(os.path.join(pk, "S"), "commit", "-q", "-m", "pin")
    srev0 = g(os.path.join(pk, "S"), "rev-parse", "HEAD")
    # A target that is a directory in the tree, and one that is no UTF-8.
    os.makedirs(os.path.join(hdir, "T", "D.lean"))
    with open(os.path.join(hdir, "T", "B.lean"), "wb") as f:
        f.write(b"def b := \xff\n")
    # Symbolic links in the repository's tree, followed as the scratch
    # copy follows them: a linked file, and a file under a linked
    # directory; a regular file where a package checkout should be.
    os.symlink("H.lean", os.path.join(hdir, "T", "L.lean"))
    os.makedirs(os.path.join(work, "real"))
    with open(os.path.join(work, "real", "In.lean"), "w", encoding="utf-8") as f:
        f.write("def via := 1\n")
    os.symlink(os.path.join(work, "real"), os.path.join(hdir, "LD"))
    with open(os.path.join(pk, "F"), "w", encoding="utf-8") as f:
        f.write("")
    os.mkfifo(os.path.join(hdir, "T", "P.lean"))

    def pm(i, f, *hunks):
        return hm(i, *(hunks or [("x", "y")]), file=f)
    cases = [pm("at-pin", ".lake/packages/R/A.lean", ("def pinned := 1 -- \u27e8\u27e9\ndef two := 2\n", "")),
             pm("drifted", ".lake/packages/R/A.lean", ("def later := 1", "def later := 2")),
             pm("renamed", ".lake/packages/R/Gone.lean"), pm("dirent", ".lake/packages/R/Dir"),
             pm("lost", ".lake/packages/R/Lost.lean"), pm("link", ".lake/packages/R/Link.lean"),
             pm("nocommit", ".lake/packages/W/X.lean"), pm("nogit", ".lake/packages/N/X.lean"),
             pm("unbuilt", ".lake/packages/U/X.lean"), pm("stray", ".lake/packages/V/X.lean"),
             pm("treelink", "T/L.lean"), pm("sepgit", ".lake/packages/S/A.lean", ("def sep := 1", "")),
             pm("treedir", "T/D.lean"), pm("treebytes", "T/B.lean"), pm("after", "T/H.lean", ("def a := 7", "")),
             pm("viadir", "LD/In.lean", ("def via := 1", "")), pm("fifo", "T/P.lean"),
             pm("filepkg", ".lake/packages/F/X.lean")]
    sk, unp = {}, set()
    pins = {"R": rev, "U": "0" * 40, "W": "0" * 40, "N": rev, "S": srev0, "F": rev}
    errs = mc.hunk_errors(hdir, cases, source=mc.pinned_source(pins, sk, unp))

    def err(i, text=""):
        return any(e.startswith(i + ":") and text in e for e in errs)
    check("read_file: links are followed, as the scratch copy follows them (a file, a directory)",
          err("treelink", "occurs 0") and not err("viadir"))
    check("read_file: a directory, a FIFO or a non-UTF-8 target is reported, and the sweep goes on",
          err("treedir", "not a regular file") and err("fifo", "not a regular file")
          and err("treebytes", "cannot be read") and err("after", "occurs 0"))
    check("pinned_source: a package the manifest does not pin is reported", unp == {"V"})
    # With a Git too old to be kept from fetching, a checkout is still
    # validated before its blobs are skipped.
    real_ok = mc.git_no_fetch_ok
    try:
        mc.git_no_fetch_ok = lambda: False
        osk = {}
        os.makedirs(os.path.join(pk, "E", ".git"))
        # A checkout whose packed-refs Git rejects.
        prc = os.path.join(pk, "PR")
        # A packed-refs file (genv: the files ref backend). Ambiguity
        # warnings are off in its configuration; the probe turns them on.
        subprocess.run(["git", "init", "-q", prc], check=True, env=genv)
        g(prc, "config", "core.warnAmbiguousRefs", "false")
        g(prc, "commit", "-q", "--allow-empty", "-m", "pin")
        prrev = g(prc, "rev-parse", "HEAD")
        g(prc, "pack-refs", "--all")
        with open(os.path.join(prc, ".git", "packed-refs"), "w", encoding="utf-8") as f:
            f.write("garbage-line\n")
        # Every Git call on this path is a metadata probe with exactly these
        # arguments; a pin that is no full object ID of the checkout's
        # format (an expression, the other format's length, a JSON number)
        # is refused before any probe resolves it. Upper-case digits are a
        # full object ID.
        calls = []
        real_run = mc.subprocess.run

        def logged_run(cmd, *a, **k):
            calls.append(list(cmd))
            return real_run(cmd, *a, **k)

        def probes(pin, pkg="R", want="Git older"):
            del calls[:]
            osk.clear()
            mc.subprocess.run = logged_run
            try:
                errs = mc.hunk_errors(hdir, [pm("old-pin", f".lake/packages/{pkg}/A.lean")],
                                      source=mc.pinned_source(dict(pins, **{pkg: pin}), osk, set()))
            finally:
                mc.subprocess.run = real_run
            gitdir = os.path.join(pk, pkg, ".git")
            fmt = ["git", "--no-replace-objects", "--git-dir", gitdir, "rev-parse", "--show-object-format"]
            verify = ["git", "--no-replace-objects", "--git-dir", gitdir, "-c", "core.warnAmbiguousRefs=true",
                      "rev-parse", "--verify", pin]
            if want == "Git older":
                # Skipped, read as empty (the merge-path sweep drops it).
                return (calls == [fmt, verify] and all("occurs 0 times" in e for e in errs)
                        and "Git older" in osk.get(f".lake/packages/{pkg}/A.lean", ""))
            return calls == [fmt] and not osk and any(e.startswith("old-pin:") and want in e for e in errs)
        pin_refused = (probes("HEAD:Dir", want="not a full sha1 object ID")
                       and probes("a" * 64, want="not a full sha1 object ID")
                       and probes(123, want="not a full sha1 object ID")
                       and probes(rev.upper()))
        # A SHA-256 checkout, on a Git that can make one: its 64-digit pin
        # is accepted, a 40-digit one refused.
        s256 = os.path.join(pk, "S256")
        if subprocess.run(["git", "init", "-q", "--object-format=sha256", s256], env=genv,
                          capture_output=True).returncode == 0:
            g(s256, "commit", "-q", "--allow-empty", "-m", "pin")
            r256 = g(s256, "rev-parse", "HEAD")
            pin_refused = (pin_refused and len(r256) == 64 and probes(r256, "S256")
                           and probes(rev, "S256", want="not a full sha256 object ID"))
        osk.clear()
        oerrs = mc.hunk_errors(hdir, [pm("old-nogit", ".lake/packages/N/X.lean"),
                                      pm("old-broken", ".lake/packages/E/X.lean"),
                                      pm("old-refs", ".lake/packages/PR/X.lean"),
                                      pm("old-r", ".lake/packages/R/A.lean")],
                               source=mc.pinned_source(dict(pins, E=rev, PR=prrev), osk, set()))
    finally:
        mc.git_no_fetch_ok = real_ok
    check("pinned_source: with an old Git, a pin that is no full object ID of the checkout's format is refused "
          "(upper-case digits and SHA-256 accepted; only the two metadata probes run)", pin_refused)
    check("pinned_source: with an old Git, no .git, a broken one or corrupt packed-refs still fails, a checkout is skipped",
          any(e.startswith("old-nogit:") and "not a Git checkout" in e for e in oerrs)
          and any(e.startswith("old-broken:") and "rev-parse" in e for e in oerrs)
          and any(e.startswith("old-refs:") and "packed-refs" in e for e in oerrs)
          and "Git older" in osk.get(".lake/packages/R/A.lean", ""))
    if mc.git_no_fetch_ok():
        check("pinned_source: a hunk is checked at the pin (CRLF and UTF-8 read as the tree is), not at HEAD",
              not err("at-pin") and err("drifted"))
        check("pinned_source: a file the pin does not have, or has as a directory, is reported",
              err("renamed", "no file") and err("dirent", "no file"))
        check("pinned_source: a lost object, an absent commit and a non-checkout are reported with the reason",
              err("lost", "git cat-file") and err("nocommit", "git ls-tree") and err("nogit", "not a Git checkout"))
        check("pinned_source: a symbolic link at the pin is refused", err("link", "symbolic link"))
        check("pinned_source: a checkout whose .git is a file is read", not err("sepgit"))
        check("pinned_source: a regular file where the checkout should be is reported", err("filepkg", "not a directory"))
        check("pinned_source: only a package with no checkout is skipped, with that reason",
              sk == {".lake/packages/U/X.lean": "no package checkout"})
        # A partial clone: the lookup of a blob it lacks fetches nothing
        # from its promisor remote, and fails.
        src = os.path.join(work, "src")
        subprocess.run(["git", "init", "-q", src], check=True, env=genv)
        with open(os.path.join(src, "A.lean"), "w", encoding="utf-8") as f:
            f.write("def a := 1\n")
        g(src, "add", "A.lean")
        g(src, "commit", "-q", "-m", "pin")
        srev = g(src, "rev-parse", "HEAD")
        origin = os.path.join(work, "origin")
        subprocess.run(["git", "init", "-q", "--bare", origin], check=True, env=genv)
        g(src, "push", "-q", origin, f"{srev}:refs/heads/main")
        g(origin, "config", "uploadpack.allowFilter", "true")
        os.makedirs(os.path.join(work, "pc", ".lake", "packages"))
        part = os.path.join(work, "pc", ".lake", "packages", "P")
        subprocess.run(["git", "clone", "-q", "--no-checkout", "--filter=blob:none", "file://" + origin, part],
                       check=True, env=genv, capture_output=True)
        ablob = g(part, "rev-parse", f"{srev}:A.lean")
        perrs = mc.hunk_errors(os.path.join(work, "pc"), [pm("partial", ".lake/packages/P/A.lean")],
                               source=mc.pinned_source({"P": srev}, {}, set()))
        still = subprocess.run(["git", "-C", part, "cat-file", "-e", ablob], env=genv, capture_output=True)
        check("pinned_source: a partial clone's missing blob is not fetched, and is reported",
              any(e.startswith("partial:") for e in perrs) and still.returncode != 0)
    else:
        check("pinned_source: with a Git older than 2.45 no package file is read (it could fetch), and said so",
              "Git older" in sk.get(".lake/packages/R/A.lean", ""))
    # The repository's files the scratch copy holds: a file under a
    # tracked link to a directory is not one of them, so it is missing
    # for the merge-path check as for the run.
    trepo = os.path.join(work, "trepo")
    os.makedirs(os.path.join(trepo, "real"))
    with open(os.path.join(trepo, "real", "In.lean"), "w", encoding="utf-8") as f:
        f.write("def via := 1\n")
    os.symlink("real", os.path.join(trepo, "LD"))
    with open(os.path.join(trepo, "c\rr.lean"), "w", encoding="utf-8") as f:
        f.write("def cr := 1\n")
    subprocess.run(["git", "init", "-q", trepo], check=True, env=genv)
    g(trepo, "add", "real/In.lean", "LD", "c\rr.lean")
    tlist = mc.copied_files(trepo, env=genv)
    check("copied_files: a path with a carriage return is listed exactly", "c\rr.lean" in tlist)
    # An archive extracted in an ignored directory of a checkout is no
    # checkout of its own: its files are read as they are.
    inner = os.path.join(trepo, "ign")
    os.makedirs(inner)
    with open(os.path.join(trepo, ".gitignore"), "w", encoding="utf-8") as f:
        f.write("ign/\n")
    check("copied_files: a tree inside another checkout, not its top, is no checkout (None)",
          mc.copied_files(inner, env=genv) is None and mc.copied_files(trepo, env=genv) is not None)
    terrs = mc.hunk_errors(trepo, [pm("linked-dir", "LD/In.lean", ("def via := 1", "")),
                                   pm("real", "real/In.lean", ("def via := 1", ""))],
                           source=mc.pinned_source({}, {}, set(), copied=mc.copied_files(trepo, env=genv)))
    check("pinned_source: with the copied files, a file under a tracked directory link is missing, as in the run",
          any(e.startswith("linked-dir:") and "no file" in e for e in terrs)
          and not any(e.startswith("real:") for e in terrs))
    # A checkout whose files Git cannot list (a corrupt index) stops,
    # rather than falling back to the files as they are.
    with open(os.path.join(trepo, ".git", "index"), "wb") as f:
        f.write(b"corrupt")
    try:
        mc.copied_files(trepo, env=genv)
        corrupt_stops = False
    except SystemExit:
        corrupt_stops = True
    check("copied_files: a checkout whose index is corrupt stops the check", corrupt_stops)
    # So does one whose configuration Git rejects (it cannot even be
    # inspected), rather than being taken for an archive.
    bad = os.path.join(work, "badcfg")
    subprocess.run(["git", "init", "-q", bad], check=True, env=genv)
    with open(os.path.join(bad, ".git", "config"), "w", encoding="utf-8") as f:
        f.write("[core\n")
    try:
        mc.copied_files(bad, env=genv)
        badcfg_stops = False
    except SystemExit:
        badcfg_stops = True
    check("copied_files: a checkout Git cannot inspect (malformed configuration) stops the check", badcfg_stops)
    # A nested tree whose .git is broken (an empty directory, a dangling
    # link) inside a healthy checkout: Git would list the enclosing
    # checkout; the check stops instead.
    outer = os.path.join(work, "outer")
    subprocess.run(["git", "init", "-q", outer], check=True, env=genv)
    with open(os.path.join(outer, "O.lean"), "w", encoding="utf-8") as f:
        f.write("-- outer\n")
    nested_stops = mc.copied_files(outer, env=genv) == ["O.lean"]
    nested = os.path.join(outer, "nested")
    os.makedirs(os.path.join(nested, ".git"))
    nested2 = os.path.join(outer, "nested2")
    os.makedirs(nested2)
    os.symlink(os.path.join(outer, "missing-gitdir"), os.path.join(nested2, ".git"))
    for n in (nested, nested2):
        try:
            mc.copied_files(n, env=genv)
            nested_stops = False
        except SystemExit:
            pass
    check("copied_files: a nested tree with a broken .git (empty directory, dangling link) stops the check",
          nested_stops)
    # A worktree set by GIT_DIR and GIT_WORK_TREE, with no .git of its own,
    # is a checkout, listed by Git.
    ext_wt = os.path.join(work, "extwt")
    os.makedirs(ext_wt)
    with open(os.path.join(ext_wt, "W.lean"), "w", encoding="utf-8") as f:
        f.write("-- w\n")
    ext_gd = os.path.join(work, "ext.git")
    subprocess.run(["git", "init", "-q", "--bare", ext_gd], check=True, env=genv)
    xenv = dict(genv, GIT_DIR=ext_gd, GIT_WORK_TREE=ext_wt)
    check("copied_files: a worktree set by GIT_DIR and GIT_WORK_TREE is listed",
          mc.copied_files(ext_wt, env=xenv) == ["W.lean"])
    with open(os.path.join(ext_gd, "config"), "w", encoding="utf-8") as f:
        f.write("[core\n")
    try:
        mc.copied_files(ext_wt, env=xenv)
        ext_stops = False
    except SystemExit:
        ext_stops = True
    try:
        mc.copied_files(ext_wt, env=dict(genv, GIT_DIR=""))
        ext_stops = False
    except SystemExit:
        pass
    # GIT_WORK_TREE alone, naming the enclosing checkout: no archive.
    plain = os.path.join(outer, "plain")
    os.makedirs(plain)
    try:
        mc.copied_files(plain, env=dict(genv, GIT_WORK_TREE=outer))
        ext_stops = False
    except SystemExit:
        pass
    check("copied_files: a worktree set by GIT_DIR and GIT_WORK_TREE whose Git directory is malformed, "
          "an empty GIT_DIR, or GIT_WORK_TREE naming another tree, stops the check", ext_stops)
    # A checkout whose directory name ends in a newline is a checkout.
    nl = os.path.join(work, "nl\n")
    subprocess.run(["git", "init", "-q", nl], check=True, env=genv)
    with open(os.path.join(nl, "N.lean"), "w", encoding="utf-8") as f:
        f.write("def n := 1\n")
    g(nl, "add", "N.lean")
    check("copied_files: a checkout whose path ends in a newline is listed", mc.copied_files(nl, env=genv) == ["N.lean"])
    # A package directory that cannot be reached is reported, not skipped.
    locked = os.path.join(work, "locked")
    os.makedirs(os.path.join(locked, ".lake", "packages", "L"))
    os.chmod(os.path.join(locked, ".lake", "packages"), 0)
    try:
        lerrs = mc.hunk_errors(locked, [pm("locked", ".lake/packages/L/X.lean")],
                               source=mc.pinned_source({"L": rev}, lsk := {}, set()))
        if os.geteuid() != 0:
            check("pinned_source: an unreachable package checkout is reported, not skipped",
                  any(e.startswith("locked:") and "cannot be reached" in e for e in lerrs) and lsk == {})
    finally:
        os.chmod(os.path.join(locked, ".lake", "packages"), 0o755)
    head_after = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True,
                                env=mc.git_env())
    check("pinned_source: the fixtures leave the repository's HEAD as it was",
          head_after.returncode == head_before.returncode and head_after.stdout == head_before.stdout)

    # --- The driver: a package's hunks are checked after the baseline
    #     build (a stub, which checks the package out at its pin, here
    #     rewriting the target), and a stale one stops the run (status 2)
    #     before any mutant.
    dtree = os.path.join(work, "dtree")
    os.makedirs(os.path.join(dtree, "T"))
    os.makedirs(os.path.join(dtree, ".lake", "packages", "D"))
    with open(os.path.join(dtree, "T", "H.lean"), "w", encoding="utf-8") as f:
        f.write("theorem t : True := trivial\n")
    with open(os.path.join(dtree, ".lake", "packages", "D", "X.lean"), "w", encoding="utf-8") as f:
        f.write("def before := 1\n")
    calls = []
    saved = (mc.make_copy, mc.run, mc.check, mc.MUTATIONS)

    def fake_run(cmd, cwd):
        calls.append(cmd[:2])
        if cmd[:2] == ["lake", "build"]:
            with open(os.path.join(cwd, ".lake", "packages", "D", "X.lean"), "w", encoding="utf-8") as f:
                f.write("def pinned := 1\n")
        return 0, ""
    try:
        mc.make_copy = lambda dest: shutil.copytree(dtree, dest, symlinks=True)
        mc.run = fake_run
        mc.check = lambda *a: calls.append(["mutant"]) or (a[2], "KILLED", "", 0)
        calls.clear()
        mc.MUTATIONS = [dict(id="r", file="T/H.lean", hunks=[("theorem gone", "")], test=("T/H.lean", "t"), what="")]
        rc = mc.main(["r"])
        check("main: a stale repository hunk stops the run before the baseline build (status 2)",
              rc == 2 and ["lake", "build"] not in calls and ["mutant"] not in calls)
        calls.clear()
        mc.MUTATIONS = [dict(id="g", file="T/H.lean", hunks=[("trivial", "trivial")], test=("T/Gone.lean", "t"),
                             what="")]
        try:
            rc = mc.main(["g"])
        except OSError:
            rc = None
        check("main: a missing named-test file stops the run before the baseline build (status 2)",
              rc == 2 and ["lake", "build"] not in calls and ["mutant"] not in calls)
        for hunk, want in [("def pinned := 1", 0), ("def before := 1", 2)]:
            calls.clear()
            mc.MUTATIONS = [dict(id="d", file=".lake/packages/D/X.lean", hunks=[(hunk, "")], test=("T/H.lean", "t"),
                                 what="")]
            rc = mc.main(["d"])
            check(f"main: a package hunk {'at' if want == 0 else 'off'} the pin the build checks out "
                  f"{'runs' if want == 0 else 'stops the run after the build, before any mutant (status 2)'}",
                  rc == want and ["lake", "build"] in calls
                  and (["mutant"] in calls) == (want == 0))
    finally:
        mc.make_copy, mc.run, mc.check, mc.MUTATIONS = saved

    # --- Every mutation's hunks apply: the repository's files as checked
    #     out, a package's at the manifest's pin (its Git blob, whatever
    #     revision the package's checkout is at now), so that the check
    #     needs no Lean build; a package with no checkout, or every
    #     package with a Git too old to be kept from fetching, is skipped,
    #     and the reason said; any other failed lookup fails.
    import json  # noqa: E402
    with open(os.path.join(ROOT, "lake-manifest.json"), encoding="utf-8") as f:
        pins = {p["name"]: p.get("rev") for p in json.load(f)["packages"]}
    skipped, unpinned = {}, set()
    # Without a Git checkout (an extracted archive), the repository's files
    # are read as they are, and said so.
    rcopied = mc.copied_files(ROOT)
    drift = mc.hunk_errors(ROOT, mc.MUTATIONS, source=mc.pinned_source(pins, skipped, unpinned, copied=rcopied))
    skipped_ids = {m["id"] for m in mc.MUTATIONS if m["file"] in skipped}
    drift = [e for e in drift if e.split(":", 1)[0] not in skipped_ids]  # read as empty: not checked
    for e in drift:
        check("hunk_errors: a hunk does not apply: " + e, False)
    for n in sorted(unpinned):
        check(f"hunk_errors: a mutation names the package {n}, which lake-manifest.json does not pin", False)
    npkg = sum(1 for m in mc.MUTATIONS if mc.in_package(m["file"]))
    check(f"hunk_errors: every mutation's hunks apply ({len(mc.MUTATIONS)} mutations, {npkg} in packages at their "
          f"pins; files skipped: {', '.join(f'{f} ({r})' for f, r in sorted(skipped.items())) or 'none'}"
          f"{'; no Git checkout, so the files as they are, not the scratch copy' if rcopied is None else ''})",
          drift == [] and not unpinned)
finally:
    shutil.rmtree(work, ignore_errors=True)

sys.exit(1 if fails else 0)
