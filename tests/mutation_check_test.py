"""Unit tests of scripts/mutation_check.py's helpers (run by tests/run.sh):
the test-span classifier (decl_span, classify) and the private scratch
copies (copy_private). Needs no Lean build. Prints one PASS/FAIL line per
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
finally:
    shutil.rmtree(work, ignore_errors=True)

sys.exit(1 if fails else 0)
