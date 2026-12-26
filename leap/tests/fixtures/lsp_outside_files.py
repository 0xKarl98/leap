"""LSP test: `lean --server` on a file outside any Lake project (#1053). Its imports come from the project in the server's
own directory, as Lean's server runs `lake setup-file` there, or else from `LEAN_PATH`. Run with stock's `lean` and with
leap's: `lsp_outside_files.py LEAN PROJECT EMPTY-DIRECTORY`."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

lean, project, outside = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve()
TEXT = "import Lib.Basic\n#eval value\n"
BUILT = f"{project}/.lake/build/lib/lean"
# The server's directory, LEAN_PATH, and whether the import is found.
CASES = [
    ("in the project", project, None, True),
    ("in the project, with LEAN_PATH", project, BUILT, True),
    ("with LEAN_PATH", outside, BUILT, True),
    ("with several entries", outside, f"{outside}:{BUILT}", True),
    ("with neither", outside, None, False),
]
wrong = []
for name, directory, lean_path, found in CASES:
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
    file = outside / "Open.lean"
    file.write_text(TEXT)
    client = LspClient([lean, "--server"], directory, env)
    client.start()
    try:
        client.initialize(outside.as_uri())
        client.did_open(file.as_uri(), TEXT, 1)
        client.wait_for_diagnostics(file.as_uri(), 1)
        messages = [d["message"].strip() for d in client.diagnostics.get(file.as_uri())]
    finally:
        client.close()
    if messages != ["7"] if found else not any("unknown module prefix 'Lib'" in m for m in messages):
        wrong.append(f"{name}: {messages}")
sys.exit("\n".join(wrong) or None)
