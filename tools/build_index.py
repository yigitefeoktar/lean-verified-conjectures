"""Write results.json, a machine-readable list of every result in this repository.

Run from the repository root after adding a result:  python tools/build_index.py
The list is built from the results table in README.md, the proof documents in proofs/ and the
Lean statement files, so it never needs to be edited by hand.
"""
from __future__ import annotations

import datetime as dt
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = "https://github.com/yigitefeoktar/lean-verified-conjectures"
SITE = "https://yigitefeoktar.github.io/lean-verified-conjectures"
ROW = re.compile(r"^\| (?P<src>.+?) \| \"(?P<quote>.*)\" \| (?P<result>.+?) \| \[proofs/(?P<name>[^\]]+)\.md\]")


def added_date(path: Path) -> str:
    out = subprocess.run(["git", "log", "--diff-filter=A", "--format=%cs", "--", str(path)],
                         cwd=ROOT, capture_output=True, text=True).stdout.split()
    return out[-1] if out else dt.date.today().isoformat()


def lean_claim(statement: Path) -> str | None:
    if not statement.exists():
        return None
    m = re.search(r"^def Claim\b.*?(?=\n\s*\n|\Z)", statement.read_text(encoding="utf-8"), re.M | re.S)
    return m.group(0).strip() if m else None


def main() -> None:
    results = []
    earlier = False  # rows below "## Proved elsewhere first" were settled by others before us
    for line in (ROOT / "README.md").read_text(encoding="utf-8").splitlines():
        if line.startswith("## "):
            earlier = line.strip() == "## Proved elsewhere first"
        m = ROW.match(line)
        if not m:
            continue
        name = m["name"]
        result = m["result"].strip()
        status = "disproved" if result.lower().startswith("disproved") else "proved"
        note = re.search(r"\((.*)\)", result)
        doc = ROOT / "proofs" / f"{name}.md"
        title = doc.read_text(encoding="utf-8").splitlines()[0].lstrip("# ").strip()
        folder = f"MathsFactory/Oeis{name}" if re.fullmatch(r"A\d{6}", name) else None
        statement = ROOT / folder / "Statement.lean" if folder else None
        entry = {
            "id": name,
            "source": f"https://oeis.org/{name}" if re.fullmatch(r"A\d{6}", name) else m["src"],
            "question": m["quote"].replace("\\|", "|"),
            "result": status,
            "result_note": note.group(1) if note else None,
            "summary": title,
            "proof_page": f"{SITE}/proofs/{name}.html",
            "lean_statement": f"{REPO}/blob/main/{folder}/Statement.lean" if folder else None,
            "lean_proof": f"{REPO}/blob/main/{folder}/Proof.lean" if folder else None,
            "lean_claim": lean_claim(statement) if statement else None,
            "added": added_date(doc),
            "new_result": not earlier,
            "earlier_work": line.rstrip(" |").rsplit(" | ", 1)[1] if earlier else None,
        }
        results.append(entry)
    data = {
        "name": "Lean-verified conjectures",
        "description": ("Open conjectures and questions, mostly from OEIS entries, that have been "
                        "settled with a complete proof checked by the Lean 4 proof assistant with "
                        "Mathlib. If you are choosing open problems to work on, these are no longer open. "
                        "Entries with new_result false were settled by others first; earlier_work names them."),
        "repository": REPO,
        "website": SITE,
        "doi": "10.5281/zenodo.25685013",
        "how_to_verify": "lake exe cache get && lake build && lake env lean Verify.lean",
        "axioms_used": ["propext", "Classical.choice", "Quot.sound"],
        "count": len(results),
        "new_results": sum(r["new_result"] for r in results),
        "proved": sum(r["result"] == "proved" for r in results),
        "disproved": sum(r["result"] == "disproved" for r in results),
        "results": sorted(results, key=lambda r: r["id"]),
    }
    (ROOT / "results.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n",
                                       encoding="utf-8")
    print(f"results.json: {len(results)} results")


if __name__ == "__main__":
    main()
