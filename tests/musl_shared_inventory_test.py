"""Unit tests of scripts/musl_shared_inventory.py (docs/design/MUSL-SHARED.md,
MUSL-SH-2; run by tests/run.sh, area scripts), on a stand-in musl tree, so
the tests need no musl build. The host gcc compiles it with the flags of
musl's that matter here (`-fPIC -ffunction-sections -fdata-sections`) and
links it as a simplified version of musl's `libc.so` link: `-shared
-nostdlib --dynamic-list`, with a link map and `libgcc.a`, and without
musl's other flags. The tree uses reserved spellings (`__environ`,
`__libc_malloc`, and the library's own `malloc` and `free`, C17
7.1.3p1–p2) on purpose, as musl's sources do: its bodies stand in for
library symbols and are inspected as ELF, never run, so a call such as
`free((void *)n)`, outside `free`'s contract (7.22.3.3p2) and with an
implementation-defined conversion (6.3.2.3p5), is only a relocation. All gcc, ld and readelf
runs of the fixtures are in the C locale.

Checked on the stock shape, which passes:
- the loader's store to the listed object `__environ` and a reached
  helper's read of it are data slots, and `__environ` is a defined
  `STT_OBJECT` (type, binding and section);
- the closure follows a static function, a hidden callee and the loader's
  own functions;
- a listed function that only unreached code calls is not in it (the
  control);
- the link map selects the objects (a stale object under `obj/` is not
  counted) and the `libgcc.a` member, in both of GNU ld's record layouts,
  without the archive table's heading, not counting `libgcc_eh.a`'s, and
  through absolute paths with a space;
- a map whose absolute inputs are under another tree's `obj/` is refused,
  and a map input deleted since the link is named;
- the objects outside the loader that name the loader data object
  `__environ` are the two C units that do, the planned split is empty
  (`loader_data_refs_planned_split`), and both gcc-built units are in the
  fail-closed evidence field (`loader_data_foreign_refs`): with
  `--require-checked` the run fails, naming the gcc-built `helper.lo`,
  which is on no list;
- a real `lean-cc` object with its AST record is checked
  (`lean_cc_checked`) and leaves the evidence field; it is foreign again
  without `--lean-cc`, once a byte of its note is edited (a modified
  object, refused by the record's object digest, before the note's level
  comparison), with another unit's record, and with no record;
- the image splits the loader data objects into those it does not export
  (`loader_data_objects_hidden`) and those it does, with their exporting
  dynamic symbols (`loader_data_objects_exported`), a hidden object
  exported only through an alias counting as exported;
- a LOCAL symbol spelled like a loader data object is not a reference, and
  an archive member the link does not select is not scanned (controls);
- the image report has the entry, program header fields with `p_paddr`,
  dynamic entry values and dynamic symbols, and only the dynamic tables'
  relocations (also for an image linked with `--emit-relocs`); an image
  with no dynamic relocation and a hidden entry symbol is reported.

Checked to fail (exit 1), naming the listed name; the helper case checks
the diagnostic's site, the others the reported names, objects or JSON
sections:
- a reached helper's call of the listed `malloc`, with the walk continuing
  into `malloc`'s body to its call of the listed `free`;
- the loader's own call of `malloc`;
- `malloc`'s address in a retained pointer table that reached code reads;
- `malloc`'s address in the initialiser of a listed object that the loader
  calls through;
- a hidden assembly label without `.type` that jumps to `malloc`;
- a label whose name starts with a dot;
- a weak definition that is not the first by file name;
- a listed name defined both as an object and as a function;
- in the planned split: an assembly object that names the loader data
  object `__environ`, a startup object under `obj/crt/` (of C source) that
  does, C units that MUSL.md's Q7 and O8.21 build with gcc (`fma`,
  `sigsetjmp_tail`, `strfmon`) naming `__libc`, a unit `--planned-foreign`
  names, GCC's `crtbeginS.o` (a stand-in the build's `CC` locates) naming
  `__environ`, its `crtendS.o` alone (located by a `CC` with an argument,
  run in the build directory, printing relative paths), a selected archive
  member (also in the evidence field), and, with no `config.mak`, the C
  units whose source is then unknown (foreign);
- with `--require-checked` and without `--map`, the selected inputs are not
  enumerated, so the evidence field is not evidence.

A listed common symbol is data. Block and `#` comments in the dynamic list
name nothing, and a `/*` inside a `#` comment opens nothing. `readelf` runs
in the C locale whatever the caller's: a wrapper refuses to run otherwise.

Usage and input errors exit 2:
- a malformed or undecodable dynamic list;
- a tree without the loader;
- an option without its value, with another option as its value, or
  repeated;
- `--libc` with `--no-libc`;
- a missing image, or a relocatable object given as the image;
- no image without `--no-libc`;
- a compiler that locates no `crtbeginS.o`;
- an image whose symbol table does not define a loader data object
  (stripped);
- a selected archive member the scan cannot read, and a loaded input that
  is neither a `.lo` object nor an archive.

`--libc` names an image outside the tree.

Prints one PASS/FAIL line per test, then "musl-shared-inventory-test: N
results"; exits 1 if any fails. Scratch goes to $TMPDIR, else /var/tmp.
Usage: python3 -I tests/musl_shared_inventory_test.py"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "scripts", "musl_shared_inventory.py")

fails = 0
count = 0


def check(name, ok, why=""):
    global fails, count
    count += 1
    print(("PASS " if ok else "FAIL ") + "musl-shared-inventory-test: " + name + ("" if ok else f" ({str(why)[:2000]})"))
    if not ok:
        fails += 1


work = tempfile.mkdtemp(prefix="vcc-musl-shared-inventory-test-", dir=os.environ.get("TMPDIR") or "/var/tmp")

DLIST = "{\n__environ;\nmalloc;\nfree;\n};\n"

# The loader stores to `__environ` and calls `helper`; `helper` reads
# `__environ` (getenv's shape) through the static `inner` and calls the hidden
# `__libc_malloc`; `cmul` needs libgcc's `__muldc3`; `unreached` calls
# `malloc`, but nothing reached calls `unreached`.
HID = '__attribute__((visibility("hidden")))'
STOCK = {
    "ldso/dynlink.c": "extern char **__environ; int helper(void); "
                      "int __dls3(void) { __environ = 0; return helper(); }",
    "ldso/dlstart.c": "int __dls3(void); int _dlstart_c(void) { return __dls3(); }",
    "src/env/__environ.c": "char **__environ = 0;",
    "src/env/helper.c": f"extern char **__environ; {HID} void *__libc_malloc(unsigned long); "
                        "__attribute__((noinline)) static int inner(void) { return __environ != 0; } "
                        "int helper(void) { return inner() + (__libc_malloc(1) != 0); }",
    "src/malloc/malloc.c": f"{HID} void *__libc_malloc(unsigned long n) {{ return (void *)n; }} "
                           "void *malloc(unsigned long n) { return __libc_malloc(n); } "
                           "void free(void *p) { (void)p; }",
    "src/misc/unreached.c": "void *malloc(unsigned long); void *unreached(void) { return malloc(2); }",
    "src/complex/cmul.c": "double _Complex cmul(double _Complex a, double _Complex b) { return a * b; }",
}


CENV = dict(os.environ, LC_ALL="C", LANG="C", LANGUAGE="")


def sh(args, what):
    r = subprocess.run(args, capture_output=True, text=True, env=CENV)
    if r.returncode != 0:
        raise SystemExit(f"musl-shared-inventory-test: {what} failed: {r.stderr}")
    return r.stdout


def tree(name, files, dlist=DLIST, link=True, emit_relocs=False, flags=None, absolute=False, entry="_dlstart_c"):
    """A stand-in build tree: obj/*.lo compiled from FILES (C, or assembly for
    a `.s` name) under src-c/, config.mak naming src-c/ as musl's `srcdir`,
    dynamic.list, and unless not LINK lib/libc.so linked from them with its
    map libc.map."""
    root = os.path.join(work, name)
    los = []
    for rel, src in files.items():
        c = os.path.join(root, "src-c", rel)
        os.makedirs(os.path.dirname(c), exist_ok=True)
        with open(c, "w") as f:
            f.write(src + "\n")
        lo = os.path.join(root, "obj", os.path.splitext(rel)[0] + ".lo")
        os.makedirs(os.path.dirname(lo), exist_ok=True)
        sh(["gcc", "-O1", "-fPIC", "-ffunction-sections", "-fdata-sections", *(flags or {}).get(rel, []),
            "-c", c, "-o", lo], f"gcc on {rel}")
        los.append(lo if absolute else os.path.relpath(lo, root))
    with open(os.path.join(root, "dynamic.list"), "w") as f:
        f.write(dlist)
    with open(os.path.join(root, "config.mak"), "w") as f:
        f.write("srcdir = src-c\n")
    if link:
        os.makedirs(os.path.join(root, "lib"), exist_ok=True)
        r = subprocess.run(["gcc", "-nostdlib", "-shared", f"-Wl,-e,{entry}", "-Wl,--dynamic-list=dynamic.list",
                            "-Wl,-Map,libc.map", *(["-Wl,--emit-relocs"] if emit_relocs else []),
                            "-o", "lib/libc.so", *los, "-lgcc"], cwd=root, capture_output=True, text=True, env=CENV)
        if r.returncode != 0:
            raise SystemExit(f"musl-shared-inventory-test: the stand-in link failed: {r.stderr}")
    return root


def run(root, extra=(), env=None, dlist=None):
    r = subprocess.run([sys.executable, "-I", SCRIPT, root, dlist or os.path.join(root, "dynamic.list"), *extra],
                       capture_output=True, text=True, env=env)
    rep = None
    if r.returncode in (0, 1):
        try:
            rep = json.loads(r.stdout)
        except ValueError:
            pass
    return r.returncode, rep, r.stderr


LEANCC = os.path.join(ROOT, ".lake", "build", "bin", "lean-cc")


def ent(obj, source, names, checked=False):
    return dict(object=obj, source=source, names=names, lean_cc_checked=checked)


def R(rep):
    return rep or {}


def fslots(rep):
    return sorted((s["name"], s["object"], s["section"]) for s in (rep or {}).get("pre_handoff", {}).get("function_slots", []))


def symline(lo, name):
    out = sh(["readelf", "-sW", lo], "readelf")
    return next((l.split() for l in out.splitlines() if l.split()[-1:] == [name]), [])


try:
    stock = tree("stock", STOCK)
    mapped = ["--map", os.path.join(stock, "libc.map")]
    rc, rep, err = run(stock, mapped)
    check("the stock shape passes", rc == 0 and rep is not None, (rc, err))
    pre = (rep or {}).get("pre_handoff", {})
    dnames = sorted((d["name"], d["object"]) for d in pre.get("data_slots", []))
    check("the loader's store to and a reached function's read of a listed object are data slots",
          dnames == [("__environ", "ldso/dynlink.lo"), ("__environ", "src/env/helper.lo")], dnames)
    check("the listed object is a defined STT_OBJECT of the stand-in",
          symline(os.path.join(stock, "obj/src/env/__environ.lo"), "__environ")[3:5] == ["OBJECT", "GLOBAL"]
          and symline(os.path.join(stock, "obj/src/env/__environ.lo"), "__environ")[6] not in ("UND", "COM"))
    check("the data symbols the closure reads through a slot are listed once each",
          pre.get("data_symbols") == ["__environ"], pre.get("data_symbols"))
    check("the objects the loader references are its pre-handoff writes, without its own or functions",
          pre.get("loader_data_objects") == ["__environ"], pre.get("loader_data_objects"))
    check("the objects outside the loader that name a loader data object are the C units that do",
          pre.get("loader_data_refs") == [ent("src/env/__environ.lo", "c", ["__environ"]),
                                          ent("src/env/helper.lo", "c", ["__environ"])],
          pre.get("loader_data_refs"))
    check("the planned split of the stock shape is empty",
          pre.get("loader_data_refs_planned_split") == [], pre.get("loader_data_refs_planned_split"))
    check("no foreign object names a loader data object in the stock shape",
          pre.get("loader_data_foreign_refs") == [ent("src/env/__environ.lo", "c", ["__environ"]),
                                                  ent("src/env/helper.lo", "c", ["__environ"])],
          pre.get("loader_data_foreign_refs"))
    fns = pre.get("functions", [])
    check("the closure follows a static function, a hidden callee and the loader's own functions",
          {"src/env/helper.lo:inner", "src/env/helper.lo:helper", "src/malloc/malloc.lo:__libc_malloc",
           "ldso/dynlink.lo:__dls3", "ldso/dlstart.lo:_dlstart_c"} <= set(fns), fns)
    check("the hidden callee is hidden in its definition and its declaration",
          symline(os.path.join(stock, "obj/src/malloc/malloc.lo"), "__libc_malloc")[5:6] == ["HIDDEN"]
          and symline(os.path.join(stock, "obj/src/env/helper.lo"), "__libc_malloc")[5:6] == ["HIDDEN"])
    check("a listed function only unreached code calls is not in the closure (control)",
          "src/misc/unreached.lo:unreached" not in fns and pre.get("function_slots") == [], pre)
    check("the inventory lists the map's objects and the loader's undefined references",
          rep is not None and rep["objects"] == 7 and rep["objects_from"] == "map"
          and "src/env/helper.lo" in rep["object_paths"]
          and "helper" in rep["loader_undefined"]["ldso/dynlink.lo"]
          and rep["loader_objects"] == ["ldso/dlstart.lo", "ldso/dynlink.lo"], rep and rep.get("objects"))
    check("the objects are listed in the map's link order",
          R(rep).get("object_paths") == [os.path.splitext(k)[0] + ".lo" for k in STOCK], R(rep).get("object_paths"))
    check("the map shows libgcc's member selected", (rep or {}).get("libgcc_members") == ["_muldc3.o"],
          (rep or {}).get("libgcc_members"))
    img = (rep or {}).get("libc_so", {})
    check("the image report has the entry, program header fields and dynamic values",
          img.get("entry") == ["_dlstart_c"]
          and any(p["type"] == "DYNAMIC" and p["vaddr"] > 0 and "RW" in p["flags"] for p in img.get("phdrs", []))
          and any(d["tag"] == "GNU_HASH" or d["tag"] == "HASH" for d in img.get("dynamic", []))
          and all(d["value"] for d in img.get("dynamic", []))
          and all("paddr" in p for p in img.get("phdrs", []))
          and img.get("dynsym", {}).get("objects") == ["__environ"] and img.get("exported_objects_unlisted") == [], img)
    check("the image's symbolic dynamic relocations name the listed object and unreached code's malloc",
          img.get("symbolic_names") == ["__environ", "malloc"] and "R_X86_64_GLOB_DAT" in img.get("relocs", {}), img)

    # A stale object under obj/ that the map does not name.
    stale = os.path.join(stock, "obj", "src", "malloc", "stale.lo")
    shutil.copy(os.path.join(stock, "obj", "src", "misc", "unreached.lo"), stale)
    rc, rep, err = run(stock, mapped)
    check("with a map, an object the link did not select is not counted",
          rc == 0 and R(rep).get("objects") == 7 and "src/malloc/stale.lo" not in R(rep).get("object_paths", []),
          (rc, err))
    rc, rep, err = run(stock)
    check("without a map, the census of obj/ counts it, and says so",
          rc == 0 and R(rep).get("objects") == 8 and R(rep).get("objects_from") == "directory", (rc, err))
    os.remove(stale)

    # GNU ld's short record: the reason on the member's own line.
    with open(os.path.join(stock, "libc.map")) as f:
        text = f.read()
    short = re.sub(r"(libgcc\.a\(_muldc3\.o\))\n\s+", r"\1 ", text)
    with open(os.path.join(stock, "short.map"), "w") as f:
        f.write(short)
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "short.map")])
    check("a map record with the reason on the member's line is parsed",
          short != text and rc == 0 and R(rep).get("libgcc_members") == ["_muldc3.o"], (rc, err, short[:300]))
    local = text.replace("Archive member included to satisfy reference by file (symbol)",
                         "Membre d'archive inclus pour satisfaire la référence par fichier (symbole)")
    eh = sh(["gcc", "-print-file-name=libgcc_eh.a"], "gcc -print-file-name").strip()
    ehm = sh(["ar", "t", eh], "ar t").split()[0]
    with open(os.path.join(stock, "local.map"), "w") as f:
        f.write(local + f"\n{eh}({ehm})\n                              obj/x.lo (_Unwind_Find_FDE)\n")
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "local.map")])
    check("archive records are read without the table's heading, and libgcc_eh.a's are not libgcc.a's",
          rc == 0 and R(rep).get("libgcc_members") == ["_muldc3.o"]
          and f"{eh}({ehm})" in R(rep).get("pre_handoff", {}).get("loader_data_archive_members", []), (rc, err))
    with open(os.path.join(stock, "gone.map"), "w") as f:
        f.write(text + "\n/usr/lib/gcc/x/libgcc_eh.a(unwind.o)\n                              obj/x.lo (_Unwind_Find_FDE)\n")
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "gone.map")])
    check("a selected archive member the scan cannot read is an input error",
          rc == 2 and "ar p /usr/lib/gcc/x/libgcc_eh.a unwind.o" in err, (rc, err))
    with open(os.path.join(stock, "other-input.map"), "w") as f:
        f.write(text + "\nLOAD /usr/lib/extra.o\n")
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "other-input.map")])
    check("a loaded input neither a .lo object nor an archive is an input error",
          rc == 2 and "the map loads /usr/lib/extra.o" in err, (rc, err))

    emit = tree("emit-relocs", STOCK, emit_relocs=True)
    rc, rep, err = run(emit)
    retained = "R_X86_64_PLT32" in sh(["readelf", "-rW", os.path.join(emit, "lib/libc.so")], "readelf")
    check("an image linked with --emit-relocs reports only its dynamic tables' relocations",
          retained and rc == 0 and R(rep).get("libc_so", {}).get("relocs") == img.get("relocs")
          and R(rep).get("libc_so", {}).get("symbolic_names") == img.get("symbolic_names"), (rc, R(rep).get("libc_so")))

    spaced = tree("with space", STOCK, absolute=True)
    rc, rep, err = run(spaced, ["--map", os.path.join(spaced, "libc.map")])
    check("a map's absolute input paths with a space are read",
          rc == 0 and R(rep).get("objects") == 7 and R(rep).get("libgcc_members") == ["_muldc3.o"], (rc, err))
    other = os.path.join(work, "other")
    shutil.copytree(spaced, other)
    rc, rep, err = run(other, ["--map", os.path.join(spaced, "libc.map")])
    check("a map whose inputs are under another tree's obj/ is an input error",
          rc == 2 and "is not under" in err, (rc, err))
    ldo = dict(STOCK)
    ldo["ldso/dynlink.c"] = (f"extern char **__environ; extern {HID} int __hidden_state; int helper(void); "
                             "static int own; int own_global = 1; "
                             "int __dls3(void) { __environ = 0; __hidden_state = 2; own = own_global; return helper() + own; }")
    ldo["src/internal/state.c"] = f"{HID} int __hidden_state = 0;"
    ldt = tree("loader-data", ldo)
    rc, rep, err = run(ldt, ["--map", os.path.join(ldt, "libc.map")])
    check("a hidden object the loader writes is a loader data object; its own objects are not",
          rc == 0 and R(rep).get("pre_handoff", {}).get("loader_data_objects") == ["__environ", "__hidden_state"],
          (rc, err, R(rep).get("pre_handoff", {}).get("loader_data_objects")))
    check("the image splits the loader data objects: the hidden one is not exported, the listed one is",
          R(rep).get("pre_handoff", {}).get("loader_data_objects_hidden") == ["__hidden_state"]
          and R(rep).get("pre_handoff", {}).get("loader_data_objects_exported")
          == [dict(name="__environ", exported_as=["__environ"])], (rc, err, R(rep).get("pre_handoff")))
    ali = dict(ldo)
    ali["ldso/dynlink.c"] = (f"extern char **__environ; extern {HID} int __hidden_state; extern {HID} int __aliased; "
                             "int helper(void); "
                             "int __dls3(void) { __environ = 0; __hidden_state = 2; __aliased = 3; return helper(); }")
    ali["src/internal/aliased.c"] = (f"{HID} int __aliased = 0; "
                                     'extern int aliased __attribute__((weak, alias("__aliased")));')
    alt = tree("loader-data-alias", ali, dlist="{\n__environ;\naliased;\nmalloc;\nfree;\n};\n")
    rc, rep, err = run(alt, ["--map", os.path.join(alt, "libc.map")])
    pre = R(rep).get("pre_handoff", {})
    check("a hidden loader data object exported through an alias is exported, with the alias named",
          rc == 0 and pre.get("loader_data_objects_hidden") == ["__hidden_state"]
          and dict(name="__aliased", exported_as=["aliased"]) in pre.get("loader_data_objects_exported", []),
          (rc, err, pre.get("loader_data_objects_hidden"), pre.get("loader_data_objects_exported")))
    stripped = os.path.join(alt, "stripped.so")
    sh(["strip", "--strip-all", "-o", stripped, os.path.join(alt, "lib", "libc.so")], "strip")
    rc, rep, err = run(alt, ["--map", os.path.join(alt, "libc.map"), "--libc", stripped])
    check("an image whose symbol table does not define a loader data object is an input error",
          rc == 2 and "defines no object" in err, (rc, err))
    gone = os.path.join(work, "gone")
    shutil.copytree(stock, gone)
    gone_lo = os.path.join(gone, "obj", "src", "env", "helper.lo")
    os.remove(gone_lo)
    rc, rep, err = run(gone, ["--map", os.path.join(gone, "libc.map")])
    check("a map input deleted since the link is an input error naming its path",
          rc == 2 and f"{gone_lo} does not exist" in err, (rc, err))

    tiny = {"ldso/dynlink.c": f"{HID} int __dls3(void) {{ return 0; }}",
            "ldso/dlstart.c": f"{HID} int __dls3(void); {HID} int _dlstart_c(void) {{ return __dls3(); }}"}
    t = tree("tiny", tiny, dlist="{\nmalloc;\n};\n")
    rc, rep, err = run(t)
    check("an image without dynamic relocations, entered at a hidden symbol, is reported",
          rc == 0 and R(rep).get("libc_so", {}).get("relocs") == {}
          and R(rep).get("libc_so", {}).get("entry") == ["_dlstart_c"], (rc, err, R(rep).get("libc_so")))

    mut = dict(STOCK)
    mut["src/env/helper.c"] = ("extern char **__environ; void *malloc(unsigned long); "
                               "__attribute__((noinline)) static int inner(void) { return __environ != 0; } "
                               "int helper(void) { return inner() + (malloc(1) != 0); }")
    mut["src/malloc/malloc.c"] = (f"{HID} void *__libc_malloc(unsigned long n) {{ return (void *)n; }} "
                                  "__attribute__((noinline)) void free(void *p) { (void)p; } "
                                  "void *malloc(unsigned long n) { free((void *)n); return __libc_malloc(n); }")
    helper = tree("mutant-helper", mut)
    rc, rep, err = run(helper)
    check("a pre-handoff helper's call of the listed malloc fails, and the walk goes on into malloc's call of free",
          rc == 1 and fslots(rep) == [("free", "src/malloc/malloc.lo", ".text.malloc"),
                                      ("malloc", "src/env/helper.lo", ".text.helper")], (rc, fslots(rep)))
    check("the failure names the reference and its site",
          "listed name malloc" in err and "listed name free" in err
          and "src/env/helper.lo, .text.helper+0x" in err and "R_X86_64_PLT32" in err, err)
    # A readelf that refuses to run unless the caller set the C locale.
    wrap = os.path.join(work, "wrapbin")
    os.makedirs(wrap)
    real = shutil.which("readelf")
    with open(os.path.join(wrap, "readelf"), "w") as f:
        f.write(f'#!/bin/sh\n[ "$LC_ALL" = C ] || {{ echo "not the C locale" >&2; exit 3; }}\nexec {real} "$@"\n')
    os.chmod(os.path.join(wrap, "readelf"), 0o755)
    fr = dict(os.environ, LC_ALL="fr_FR.UTF-8", LANG="fr_FR.UTF-8", PATH=wrap + os.pathsep + os.environ["PATH"])
    rc2, rep2, err2 = run(helper, env=fr)
    check("readelf runs in the C locale whatever the caller's", rc2 == 1 and fslots(rep2) == fslots(rep), (rc2, err2))
    commented = os.path.join(helper, "commented.list")
    with open(commented, "w") as f:
        f.write("{\n__environ;\n/* malloc is\n   disabled */\nfree;\n};\n")
    rc, rep, err = run(helper, dlist=commented)
    check("a block comment in the dynamic list names nothing",
          rc == 1 and "malloc" not in R(rep).get("listed", []) and "disabled" not in R(rep).get("listed", [])
          and [s[0] for s in fslots(rep)] == ["free"], (rc, R(rep).get("listed")))
    with open(commented, "w") as f:
        f.write("{\n__environ; # malloc;\nfree;\n};\n")
    rc, rep, err = run(helper, dlist=commented)
    check("a # comment names nothing", rc == 1 and R(rep).get("listed") == ["__environ", "free"], (rc, err))
    with open(commented, "w") as f:
        f.write("{\n__environ; # /*\nmalloc;\n# */\nfree;\n};\n")
    rc, rep, err = run(helper, dlist=commented)
    check("a /* inside a # comment opens no comment",
          rc == 1 and R(rep).get("listed") == ["__environ", "free", "malloc"], (rc, err))
    with open(commented, "w") as f:
        f.write("{\n__environ;\nmalloc\nfree;\n};\n")
    rc, rep, err = run(helper, dlist=commented)
    check("a malformed dynamic list is an input error", rc == 2 and "name and ';'" in err, (rc, err))
    rc, rep, err = run(helper, dlist="/bin/ls")
    check("an undecodable dynamic list is an input error", rc == 2 and "not text" in err, (rc, err))

    mut2 = dict(STOCK)
    mut2["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); void *malloc(unsigned long); "
                              "int __dls3(void) { __environ = malloc(8); return helper(); }")
    rc, rep, err = run(tree("mutant-loader", mut2))
    check("the loader's own call of the listed malloc fails",
          rc == 1 and fslots(rep) == [("malloc", "ldso/dynlink.lo", ".text.__dls3")], (rc, fslots(rep)))

    mut3 = dict(STOCK)
    mut3["src/env/helper.c"] = ("void *malloc(unsigned long); typedef void *(*fn)(unsigned long); "
                                "fn volatile table[1] = { malloc }; "
                                "int helper(void) { return table[0](1) != 0; }")
    rc, rep, err = run(tree("mutant-pointer", mut3))
    sl = fslots(rep)
    check("malloc's address in a retained table that reached code reads fails, at the table's relocation",
          rc == 1 and len(sl) == 1 and sl[0][:2] == ("malloc", "src/env/helper.lo") and sl[0][2].startswith(".data"),
          (rc, sl))

    mut4 = dict(STOCK)
    mut4["src/misc/hook.c"] = "void *malloc(unsigned long); void *(*hook)(unsigned long) = malloc;"
    mut4["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); extern void *(*hook)(unsigned long); "
                              "int __dls3(void) { __environ = hook(8); return helper(); }")
    rc, rep, err = run(tree("mutant-hook", mut4, dlist="{\n__environ;\nhook;\nmalloc;\nfree;\n};\n"))
    sl = fslots(rep)
    check("malloc's address in a listed object's initialiser fails; the object is a data slot",
          rc == 1 and [s[:2] for s in sl] == [("malloc", "src/misc/hook.lo")]
          and "hook" in R(rep).get("pre_handoff", {}).get("data_symbols", []), (rc, sl, R(rep).get("pre_handoff")))

    mut6 = dict(STOCK)
    mut6["src/misc/hook.c"] = "int hook;"
    mut6["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); extern int hook; "
                              "int __dls3(void) { __environ = 0; return helper() + hook; }")
    rc, rep, err = run(tree("common-hook", mut6, dlist="{\n__environ;\nhook;\nmalloc;\nfree;\n};\n",
                            flags={"src/misc/hook.c": ["-fcommon"]}), ["--no-libc"])
    check("a listed common symbol is data", rc == 0 and R(rep).get("pre_handoff", {}).get("data_symbols") ==
          ["__environ", "hook"], (rc, err, R(rep).get("pre_handoff")))
    check("a common object outside the loader is a loader data object",
          R(rep).get("pre_handoff", {}).get("loader_data_objects") == ["__environ", "hook"], R(rep).get("pre_handoff"))
    mut6b = dict(STOCK)
    mut6b["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); int own; "
                               "int __dls3(void) { __environ = 0; own = 1; return helper() + own; }")
    rc, rep, err = run(tree("loader-common", mut6b, flags={"ldso/dynlink.c": ["-fcommon"]}), ["--no-libc"])
    check("a loader's own common object is not a loader data object",
          rc == 0 and R(rep).get("pre_handoff", {}).get("loader_data_objects") == ["__environ"],
          (rc, err, R(rep).get("pre_handoff")))

    mut7 = dict(STOCK)
    mut7["src/misc/weird.s"] = ".data\n.weak weird\n.type weird, @object\nweird: .quad 0"
    mut7["src/misc/weird2.c"] = "int weird(void) { return 1; }"
    mut7["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); int weird(void); "
                              "int __dls3(void) { __environ = 0; return helper() + weird(); }")
    rc, rep, err = run(tree("mixed-kinds", mut7, dlist="{\n__environ;\nweird;\nmalloc;\nfree;\n};\n",
                            link=False), ["--no-libc"])
    check("a listed name defined both as an object and as a function is a function candidate",
          rc == 1 and [s[0] for s in fslots(rep)] == ["weird"], (rc, fslots(rep)))
    check("a name defined both as an object and as a function is not a loader data object",
          "weird" not in R(rep).get("pre_handoff", {}).get("loader_data_objects", ["weird"]), R(rep).get("pre_handoff"))

    mut8 = dict(STOCK)
    mut8["src/misc/a.c"] = "__attribute__((weak)) int helper2(void) { return 0; }"
    mut8["src/misc/z.c"] = ("void *malloc(unsigned long); "
                            "__attribute__((weak)) int helper2(void) { return malloc(1) != 0; }")
    mut8["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); int helper2(void); "
                              "int __dls3(void) { __environ = 0; return helper() + helper2(); }")
    rc, rep, err = run(tree("weak-order", mut8, link=False), ["--no-libc"])
    check("every weak definition of a reached name is walked",
          rc == 1 and fslots(rep) == [("malloc", "src/misc/z.lo", ".text.helper2")], (rc, fslots(rep)))

    mut9 = dict(STOCK)
    mut9["src/misc/dot.s"] = (".section .text.dot,\"ax\"\n.globl .dothelp\n.hidden .dothelp\n"
                              ".dothelp: jmp malloc@PLT")
    mut9["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); "
                              '__attribute__((visibility("hidden"))) int dh(void) __asm__(".dothelp"); '
                              "int __dls3(void) { __environ = 0; return helper() + dh(); }")
    rc, rep, err = run(tree("dot-label", mut9, link=False), ["--no-libc"])
    check("a label whose name starts with a dot is a label, not a section",
          rc == 1 and fslots(rep) == [("malloc", "src/misc/dot.lo", ".text.dot")], (rc, fslots(rep)))

    fenv = dict(STOCK)
    fenv["src/env/aenv.s"] = ".text\n.globl aenv\naenv: movq __environ@GOTPCREL(%rip), %rax\n ret"
    fasm = tree("foreign-asm", fenv)
    rc, rep, err = run(fasm, ["--map", os.path.join(fasm, "libc.map")])
    check("an assembly object that names a loader data object fails, named",
          rc == 1 and R(rep).get("pre_handoff", {}).get("loader_data_refs_planned_split")
          == [ent("src/env/aenv.lo", "assembly", ["__environ"])]
          and "src/env/aenv.lo, planned foreign (assembly), names the loader data object __environ" in err, (rc, err))
    crt = tree("foreign-crt", STOCK)
    os.makedirs(os.path.join(crt, "obj", "crt"))
    with open(os.path.join(crt, "src-c", "crt.c"), "w") as f:
        f.write("extern char **__environ; char ***crt_env(void) { return &__environ; }\n")
    sh(["gcc", "-O1", "-fPIC", "-c", os.path.join(crt, "src-c", "crt.c"), "-o", os.path.join(crt, "obj", "crt", "Scrt1.o")],
       "gcc on crt.c")
    rc, rep, err = run(crt, ["--map", os.path.join(crt, "libc.map")])
    check("a startup object under obj/crt/ that names a loader data object fails, though its source is C",
          rc == 1 and R(rep).get("pre_handoff", {}).get("loader_data_refs_planned_split")
          == [ent("crt/Scrt1.o", "crt", ["__environ"])], (rc, err))
    q7 = dict(STOCK)
    q7["ldso/dynlink.c"] = ("extern char **__environ; extern int __libc; int helper(void); "
                            "int __dls3(void) { __environ = 0; __libc = 1; return helper(); }")
    q7["src/internal/libc.c"] = "int __libc = 0;"
    q7["src/math/x86_64/fma.c"] = "extern int __libc; double fma(double x, double y, double z) { return x * y + z + __libc; }"
    q7["src/signal/sigsetjmp_tail.c"] = "extern int __libc; int sigsetjmp_tail(int r) { return r + __libc; }"
    q7["src/locale/strfmon.c"] = "extern int __libc; int strfmon(void) { return __libc; }"
    q7t = tree("foreign-q7", q7)
    rc, rep, err = run(q7t, ["--map", os.path.join(q7t, "libc.map")])
    pre = R(rep).get("pre_handoff", {})
    check("a C unit Q7 builds with gcc that names a loader data object fails, though its source is C",
          rc == 1 and pre.get("loader_data_objects") == ["__environ", "__libc"]
          and pre.get("loader_data_refs_planned_split") == [ent("src/math/x86_64/fma.lo", "gcc-c", ["__libc"]),
                                                            ent("src/signal/sigsetjmp_tail.lo", "gcc-c", ["__libc"]),
                                                            ent("src/locale/strfmon.lo", "gcc-c", ["__libc"])]
          and ent("src/internal/libc.lo", "c", ["__libc"]) in pre.get("loader_data_refs", []),
          (rc, err, pre.get("loader_data_refs_planned_split")))
    gcrt = tree("foreign-gcc-crt", STOCK)
    fake = os.path.join(gcrt, "fakecrt")
    os.makedirs(fake)
    with open(os.path.join(fake, "crtbeginS.c"), "w") as f:
        f.write("extern char **__environ; char ***crtbegin_env(void) { return &__environ; }\n")
    with open(os.path.join(fake, "crtendS.c"), "w") as f:
        f.write("int crtend_marker;\n")
    for n in ("crtbeginS", "crtendS"):
        sh(["gcc", "-O1", "-fPIC", "-c", os.path.join(fake, n + ".c"), "-o", os.path.join(fake, n + ".o")], f"gcc on {n}.c")
    cc = os.path.join(fake, "cc")
    with open(cc, "w") as f:
        f.write(f'#!/bin/sh\ncase "$1" in\n-print-file-name=crtbeginS.o) echo {fake}/crtbeginS.o ;;\n'
                f'-print-file-name=crtendS.o) echo {fake}/crtendS.o ;;\n*) exit 1 ;;\nesac\n')
    os.chmod(cc, 0o755)
    with open(os.path.join(gcrt, "config.mak"), "a") as f:
        f.write(f"CC = {cc}\n")
    rc, rep, err = run(gcrt, ["--map", os.path.join(gcrt, "libc.map")])
    check("GCC's crtbeginS.o, as the build's compiler locates it, naming a loader data object fails",
          rc == 1 and R(rep).get("pre_handoff", {}).get("loader_data_refs_planned_split")
          == [ent(os.path.join(fake, "crtbeginS.o"), "gcc-crt", ["__environ"])], (rc, err))
    with open(cc, "w") as f:
        f.write("#!/bin/sh\necho crtbeginS.o\n")
    rc, rep, err = run(gcrt, ["--map", os.path.join(gcrt, "libc.map")])
    check("a compiler that finds no crtbeginS.o is an input error", rc == 2 and "found no crtbeginS.o" in err, (rc, err))
    # CC with its arguments, run in the build directory, printing relative paths; only crtendS.o names one.
    with open(os.path.join(fake, "crtbeginS.c"), "w") as f:
        f.write("int crtbegin_marker;\n")
    with open(os.path.join(fake, "crtendS.c"), "w") as f:
        f.write("extern char **__environ; char ***crtend_env(void) { return &__environ; }\n")
    for n in ("crtbeginS", "crtendS"):
        sh(["gcc", "-O1", "-fPIC", "-c", os.path.join(fake, n + ".c"), "-o", os.path.join(fake, n + ".o")], f"gcc on {n}.c")
    with open(cc, "w") as f:
        f.write('#!/bin/sh\n[ "$1" = "-B fakecrt" ] || exit 1\ncase "$2" in\n'
                '-print-file-name=crtbeginS.o) echo fakecrt/crtbeginS.o ;;\n'
                '-print-file-name=crtendS.o) echo fakecrt/crtendS.o ;;\n*) exit 1 ;;\nesac\n')
    with open(os.path.join(gcrt, "config.mak"), "w") as f:
        f.write("srcdir = src-c\nCC = ./fakecrt/cc '-B fakecrt'\n")
    rc, rep, err = run(gcrt, ["--map", os.path.join(gcrt, "libc.map")])
    check("CC's arguments are passed, it runs in the build directory, and its relative answer is the build's; "
          "a crtendS.o naming a loader data object fails alone",
          rc == 1 and R(rep).get("pre_handoff", {}).get("loader_data_refs_planned_split")
          == [ent(os.path.join(fake, "crtendS.o"), "gcc-crt", ["__environ"])], (rc, err))
    # An archive member the link selects is scanned; one it does not select is not.
    arc = tree("archive-member", STOCK, link=False)
    ad = os.path.join(arc, "ar")
    os.makedirs(ad)
    with open(os.path.join(ad, "sel.c"), "w") as f:
        f.write("extern char **__environ; int selmember(void) { return __environ != 0; }\n")
    with open(os.path.join(ad, "unsel.c"), "w") as f:
        f.write("extern char **__environ; int unselmember(void) { return __environ == 0; }\n")
    for n in ("sel", "unsel"):
        sh(["gcc", "-O1", "-fPIC", "-c", os.path.join(ad, n + ".c"), "-o", os.path.join(ad, n + ".o")], f"gcc on {n}.c")
    sh(["ar", "rc", os.path.join(arc, "libsel.a"), os.path.join(ad, "sel.o"), os.path.join(ad, "unsel.o")], "ar")
    with open(os.path.join(arc, "src-c", "src", "env", "helper.c"), "a") as f:
        f.write("int selmember(void); int pull(void) { return selmember(); }\n")
    sh(["gcc", "-O1", "-fPIC", "-c", os.path.join(arc, "src-c", "src", "env", "helper.c"),
        "-o", os.path.join(arc, "obj", "src", "env", "helper.lo")], "gcc on helper.c")
    os.makedirs(os.path.join(arc, "lib"))
    r = subprocess.run(["gcc", "-nostdlib", "-shared", "-Wl,-e,_dlstart_c", "-Wl,--dynamic-list=dynamic.list",
                        "-Wl,-Map,libc.map", "-o", "lib/libc.so",
                        *[os.path.join("obj", os.path.splitext(k)[0] + ".lo") for k in STOCK], "libsel.a", "-lgcc"],
                       cwd=arc, capture_output=True, text=True, env=CENV)
    if r.returncode != 0:
        raise SystemExit(f"musl-shared-inventory-test: the archive stand-in link failed: {r.stderr}")
    rc, rep, err = run(arc, ["--map", os.path.join(arc, "libc.map")])
    pre = R(rep).get("pre_handoff", {})
    selname = os.path.join(arc, "libsel.a") + "(sel.o)"
    check("a selected archive member naming a loader data object is scanned, never lean-cc's, and fails",
          rc == 1 and ent(selname, "archive", ["__environ"]) in pre.get("loader_data_refs_planned_split", [])
          and ent(selname, "archive", ["__environ"]) in pre.get("loader_data_foreign_refs", [])
          and selname in pre.get("loader_data_archive_members", []) and pre.get("loader_data_inputs_complete") is True,
          (rc, err, pre.get("loader_data_refs_planned_split")))
    check("an archive member the link does not select is not scanned (control)",
          not any("unsel.o" in e["object"] for e in pre.get("loader_data_refs", [])), pre.get("loader_data_refs"))
    rc, rep, err = run(stock, ["--require-checked", "--no-libc"])
    check("without --map the selected inputs are not enumerated, so --require-checked fails",
          rc == 1 and R(rep).get("pre_handoff", {}).get("loader_data_inputs_complete") is False
          and "loader_data_foreign_refs is not evidence" in err, (rc, err))
    # A unit's own LOCAL symbol of the same spelling names no loader data object.
    loc = dict(STOCK)
    loc["src/misc/localenv.c"] = "static char **__environ; char ***localenv(void) { return &__environ; }"
    loct = tree("local-same-name", loc)
    rc, rep, err = run(loct, ["--map", os.path.join(loct, "libc.map")])
    check("a LOCAL symbol spelled like a loader data object is not a reference (control)",
          rc == 0 and symline(os.path.join(loct, "obj/src/misc/localenv.lo"), "__environ")[4:5] == ["LOCAL"]
          and not any(e["object"] == "src/misc/localenv.lo" for e in R(rep).get("pre_handoff", {}).get("loader_data_refs", [])),
          (rc, err))
    # A route's own selections (--planned-foreign) join the planned split.
    pf = os.path.join(stock, "planned-foreign.txt")
    with open(pf, "w") as f:
        f.write("# (A3)'s outlined object\nsrc/env/helper.c\n")
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "libc.map"), "--planned-foreign", pf])
    check("a unit --planned-foreign names that names a loader data object is planned foreign, and fails",
          rc == 1 and R(rep).get("pre_handoff", {}).get("loader_data_refs_planned_split")
          == [ent("src/env/helper.lo", "gcc-c", ["__environ"])], (rc, err))
    nosrc = tree("no-srcdir", STOCK)
    os.remove(os.path.join(nosrc, "config.mak"))
    rc, rep, err = run(nosrc, ["--map", os.path.join(nosrc, "libc.map")])
    check("without musl's srcdir an object's source is unknown, so foreign: it fails",
          rc == 1 and sorted(e["object"] for e in R(rep).get("pre_handoff", {}).get("loader_data_refs_planned_split", [])
                             if e["source"] == "unknown") == ["src/env/__environ.lo", "src/env/helper.lo"], (rc, err))
    # Fail-closed evidence: only an object `lean-cc --check-ast-record` accepts is lean-cc's.
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "libc.map"), "--require-checked"])
    check("with --require-checked, a gcc-built unit on no list naming a loader data object fails",
          rc == 1 and "src/env/helper.lo, which lean-cc is not shown to have compiled, names the loader data "
          "object __environ" in err, (rc, err))
    lcc = tree("lean-cc-unit", STOCK)
    envlo = os.path.join(lcc, "obj", "src", "env", "__environ.lo")
    sh([LEANCC, "-O1", "-fPIC", "-c", os.path.join(lcc, "src-c", "src", "env", "__environ.c"), "-o", envlo,
        f"-fvcc-ast-record={envlo}.vcc-ast-record"], "lean-cc on __environ.c")
    lflags = ["--map", os.path.join(lcc, "libc.map"), "--no-libc", "--lean-cc", LEANCC]
    rc, rep, err = run(lcc, lflags)
    pre = R(rep).get("pre_handoff", {})
    check("a lean-cc object whose record lean-cc --check-ast-record accepts is checked, not foreign",
          rc == 0 and ent("src/env/__environ.lo", "c", ["__environ"], True) in pre.get("loader_data_refs", [])
          and pre.get("loader_data_foreign_refs") == [ent("src/env/helper.lo", "c", ["__environ"])], (rc, err, pre))
    rc, rep, err = run(lcc, ["--map", os.path.join(lcc, "libc.map"), "--no-libc"])
    check("without --lean-cc no object is shown lean-cc's, so the lean-cc object is foreign too",
          len(R(rep).get("pre_handoff", {}).get("loader_data_foreign_refs", [])) == 2, (rc, err))
    with open(envlo, "rb") as f:
        good = f.read()
    i = good.find(b"pic2\x00O1\x00")
    check("the stand-in's unit record note names its level", i >= 0)
    forged = good[:i] + b"pic2\x00O2\x00" + good[i + 8:]
    with open(envlo, "wb") as f:
        f.write(forged)
    rc, rep, err = run(lcc, lflags)
    check("a lean-cc object whose note was edited (level O1 to O2) is refused by the record check, so foreign",
          ent("src/env/__environ.lo", "c", ["__environ"]) in R(rep).get("pre_handoff", {}).get("loader_data_foreign_refs", []),
          (rc, err))
    with open(envlo, "wb") as f:
        f.write(good)
    other = os.path.join(lcc, "other.c")
    with open(other, "w") as f:
        f.write("int other_unit = 1;\n")
    sh([LEANCC, "-O1", "-fPIC", "-c", other, "-o", os.path.join(lcc, "other.lo"),
        f"-fvcc-ast-record={envlo}.vcc-ast-record"], "lean-cc on other.c")
    rc, rep, err = run(lcc, lflags)
    check("a lean-cc object paired with another unit's record is foreign",
          ent("src/env/__environ.lo", "c", ["__environ"]) in R(rep).get("pre_handoff", {}).get("loader_data_foreign_refs", []),
          (rc, err))
    os.remove(envlo + ".vcc-ast-record")
    rc, rep, err = run(lcc, lflags)
    check("a lean-cc object with no record beside it is foreign",
          ent("src/env/__environ.lo", "c", ["__environ"]) in R(rep).get("pre_handoff", {}).get("loader_data_foreign_refs", []),
          (rc, err))

    mut5 = dict(STOCK)
    mut5["src/misc/ahelp.s"] = ".text\n.globl ahelp\n.hidden ahelp\nahelp: jmp malloc@PLT"
    mut5["ldso/dynlink.c"] = ("extern char **__environ; int helper(void); "
                              '__attribute__((visibility("hidden"))) int ahelp(void); '
                              "int __dls3(void) { __environ = 0; return helper() + ahelp(); }")
    asm = tree("mutant-asm", mut5)
    rc, rep, err = run(asm)
    check("a hidden assembly label without .type, jumping to malloc, fails",
          symline(os.path.join(asm, "obj/src/misc/ahelp.lo"), "ahelp")[3:4] == ["NOTYPE"]
          and rc == 1 and fslots(rep) == [("malloc", "src/misc/ahelp.lo", ".text")], (rc, fslots(rep)))

    noload = dict(STOCK)
    del noload["ldso/dlstart.c"]
    rc, rep, err = run(tree("no-loader", noload, link=False), ["--no-libc"])
    check("a tree without the loader is an input error", rc == 2 and "no loader object" in err, (rc, err))
    rc, rep, err = run(stock, ["--map"])
    check("an option without its value is a usage error", rc == 2, (rc, err))
    rc, rep, err = run(stock, ["--libc", "--map", os.path.join(stock, "libc.map")])
    check("an option does not take another option as its value", rc == 2, (rc, err))
    rc, rep, err = run(stock, ["--libc", os.path.join(stock, "missing.so")])
    check("a missing image is an input error", rc == 2 and "no file" in err, (rc, err))
    rc, rep, err = run(stock, ["--libc", os.path.join(stock, "obj/src/env/helper.lo")])
    check("a relocatable object given as the image is an input error", rc == 2 and "not an x86-64" in err, (rc, err))
    unlinked = tree("unlinked", STOCK, link=False)
    rc, rep, err = run(unlinked)
    check("no image without --no-libc is an input error", rc == 2 and "no image" in err, (rc, err))
    rc, rep, err = run(unlinked, ["--no-libc"])
    check("--no-libc makes an inventory of the objects only", rc == 0 and rep is not None and "libc_so" not in rep,
          (rc, err))
    rc, rep, err = run(unlinked, ["--libc", os.path.join(stock, "lib/libc.so")])
    check("--libc names the image when the tree has none",
          rc == 0 and R(rep).get("libc_so", {}).get("entry") == ["_dlstart_c"], (rc, err))
    rc, rep, err = run(stock, ["--libc", os.path.join(stock, "lib/libc.so"), "--no-libc"])
    check("--libc with --no-libc is a usage error", rc == 2, (rc, err))
    rc, rep, err = run(stock, ["--map", os.path.join(stock, "libc.map"), "--map", os.path.join(stock, "libc.map")])
    check("a repeated option is a usage error", rc == 2, (rc, err))
finally:
    shutil.rmtree(work, ignore_errors=True)

print(f"musl-shared-inventory-test: {count} results")
sys.exit(1 if fails else 0)
