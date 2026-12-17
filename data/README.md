# data

**What this is.** The target list as one JSON file, [targets.json](targets.json), for a program or an agent to load
without reading Lean. It is written by `scripts/targets_md.py` from
[RealityCheck/Targets.lean](../RealityCheck/Targets.lean), the same source as [TARGETS.md](../TARGETS.md), and CI
fails if it falls out of date. Edit the Lean file, never this one. Parent: [README.md](../README.md).

Each target has its `id`, `area`, `domains`, `form` (`D` a derived number, `S` a statement about the theory's pieces, `W` a windowed statement), the text (`observed`,
`measured`, `via`, `test`), `via_kind` (`raw`, `bound` or `inferred`: how far the number is from the bare
measurement), the `window` a derived number must land in (unit, low, high, or null), the quantities the theory must
compute itself (`own`), and the `provisional`, `weak` and `retired` notes, empty when they don't apply.

To load it in Python:

```python
import json
targets = json.load(open("data/targets.json", encoding="utf-8"))["targets"]
live = [t for t in targets if not t["retired"]]
```
