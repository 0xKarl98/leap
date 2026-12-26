"""LSP test: `lean --server` on a file outside any Lake project (#1053). Lean's server runs `lake setup-file` for it in its
own directory, whose project configures the file, and finds the other imports by `LEAN_PATH`, for each top-level module in
the first directory that has it. `lsp_outside_files.py LEAN DIRECTORY` prints the messages of each case as JSON; the
directory has the projects `a`, `b`, `custom` and `app`, which has a package, and the empty directory `outside`."""
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

lean, root = sys.argv[1], Path(sys.argv[2]).resolve()
OUT = ".lake/build/lib/lean"
A, B, CUSTOM = f"{root}/a/{OUT}", f"{root}/b/{OUT}", f"{root}/custom/artifacts/oleans"
VALUE, ONLY_B = "import Lib.Basic\n#eval value\n", "import OnlyB\n#eval valB\n"
# Only `b` turns `autoImplicit` off.
IMPLICIT = "def ident (x : \u03b1) := x\n"
# The server's directory, LEAN_PATH, and the file.
CASES = {
    "in the project": ("a", None, VALUE),
    "in the project, with its LEAN_PATH": ("a", A, VALUE),
    "with neither": ("outside", None, VALUE),
    "LEAN_PATH alone": ("outside", A, VALUE),
    "a directory without modules first": ("outside", f"{root}/outside:{A}", VALUE),
    "a relative directory": ("outside", f"../a/{OUT}", VALUE),
    "the first of two": ("outside", f"{A}:{B}", VALUE),
    "the first of two, the other way": ("outside", f"{B}:{A}", VALUE),
    "a module of the second": ("outside", f"{A}:{B}", ONLY_B),
    "the project's own before LEAN_PATH": ("a", B, VALUE),
    "beside the project": ("a", B, ONLY_B),
    # `b` has the module, and `a` only others below the same name.
    "a module that the first lacks": ("outside", f"{A}:{B}", "import Lib.Extra\n#eval extra\n"),
    "a module of the second alone": ("outside", f"{B}:{A}", "import Lib.Extra\n#eval extra\n"),
    "a project with a package": ("outside", f"{root}/app/.lake/packages/dep/{OUT}:{root}/app/{OUT}", "import Dep\nimport Lib.Basic\n#eval value + dep\n"),
    "modules of two projects": ("outside", f"{A}:{B}", "import OnlyA\nimport OnlyB\n#eval valA + valB\n"),
    "the project's options": ("b", None, VALUE + IMPLICIT),
    "no options by LEAN_PATH": ("outside", B, VALUE + IMPLICIT),
    "no imports and no options": ("outside", B, IMPLICIT),
    "the server's options beside LEAN_PATH": ("b", A, "import OnlyA\n#eval valA\n" + IMPLICIT),
    "a directory that the project names": ("outside", CUSTOM, VALUE),
    "one that it doesn't have": ("outside", f"{root}/custom/{OUT}", VALUE),
}
results = {}
for name, (directory, lean_path, text) in CASES.items():
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
    file = root / "outside" / "Open.lean"
    file.write_text(text)
    client = LspClient([lean, "--server"], root / directory, env)
    client.start()
    try:
        client.initialize((root / "outside").as_uri())
        client.did_open(file.as_uri(), text, 1)
        client.wait_for_diagnostics(file.as_uri(), 1)
        results[name] = [d["message"].strip().replace(str(root), "ROOT") for d in client.diagnostics.get(file.as_uri())]
    finally:
        client.close()
print(json.dumps(results, ensure_ascii=False))
