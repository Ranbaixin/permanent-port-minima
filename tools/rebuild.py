"""Build and inspect the comparison targets using official Lean 4.37.1."""
import json
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import tomllib


ROOT = Path(__file__).resolve().parents[1]
ENV = dict(os.environ, LEAN_NUM_THREADS="1")


def run(*command, **options):
    return subprocess.run(command, cwd=ROOT, env=ENV, check=True, **options)


def main():
    for line in (ROOT / "SHA256SUMS").read_text("utf-8").splitlines():
        h, name = line.split("  ", 1)
        file = (ROOT / name).resolve()
        if not file.is_relative_to(ROOT) or hashlib.sha256(file.read_bytes()).hexdigest() != h:
            raise ValueError("File mismatch " + name)
    config = tomllib.loads((ROOT / "lakefile.toml").read_text("utf-8"))
    comparator = json.loads((ROOT / "comparator.json").read_text("utf-8"))
    names = comparator["theorem_names"]
    if names != ['PortGlobal.classification', 'PortFour.classification']:
        raise ValueError("Unexpected targets")
    for module in config["lean_lib"][0]["roots"]:
        if not re.fullmatch("[a-zA-Z][a-zA-Z0-9]*", module):
            raise ValueError("Unexpected module name")
        run("lake", "build", "+" + module)
    run("lake", "build", "Challenge")
    run("lake", "build")
    with TemporaryDirectory(dir=ROOT / ".lake") as temp:
        path = Path(temp) / "Check.lean"
        code = "import Solution\n" + "".join("#print axioms " + t + "\n" for t in names)
        path.write_text(code, encoding="utf-8")
        result = run("lake", "env", "lean", "-j1", str(path),
                     stdout=subprocess.PIPE, encoding="utf-8")
        print(result.stdout, end="")
        expected = (ROOT / "evidence/axioms.txt").read_text("utf-8")
        if expected.splitlines() != result.stdout.splitlines():
            raise ValueError("Axiom report differs from the recorded output")


if __name__ == "__main__":
    main()
