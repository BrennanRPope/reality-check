"""Every Lean file of a layer is on that layer's list.

A layer is built and audited from the list at its top (`RealityCheck.lean`, `RealityCheckCalculus.lean`, `Theories.lean`). A file that no
list names is never compiled, and nothing says so. This says so.

    python3 scripts/imports.py          # exit 1 if a file is on no list, or a list names a file that isn't there or names one twice
"""

import re
import sys
from pathlib import Path

LAYERS = ("RealityCheck", "RealityCheckCalculus", "Theories")


def problems(top: Path, layer: str) -> list[str]:
    """What is wrong with one layer's list, one line each."""
    folder = top / layer
    files = {".".join(f.relative_to(top).with_suffix("").parts) for f in folder.rglob("*.lean")}
    # an import inside a comment names nothing; one with a comment after it still counts
    text = re.sub(r"/-.*?-/|--[^\n]*", "", (top / f"{layer}.lean").read_text(encoding="utf-8"), flags=re.S)
    named = re.findall(rf"^(?:public )?import ({layer}\.\S+)\s*$", text, re.M)
    return (
        ([] if files else [f"{layer}/ has no Lean files"])
        + [f"{f} is a file, but {layer}.lean doesn't import it: it is never built" for f in sorted(files - set(named))]
        + [f"{layer}.lean imports {n}, which has no file" for n in sorted(set(named) - files)]
        + [f"{layer}.lean imports {n} twice" for n in sorted({n for n in named if named.count(n) > 1})]
    )


def main() -> int:
    top = Path(__file__).resolve().parent.parent
    wrong = [p for layer in LAYERS for p in problems(top, layer)]
    for p in wrong:
        print(f"::error::{p}")
    if not wrong:
        print("ok: every Lean file is on its layer's list")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
