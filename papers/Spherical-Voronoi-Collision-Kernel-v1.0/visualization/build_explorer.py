
"""Embed the checked geometry and local source into a standalone HTML file."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
data = json.loads((HERE/"geometry.json").read_bytes())
embedded = json.dumps(data, ensure_ascii=True, separators=(",",":")).replace("<","\\u003c")
script = (HERE/"explorer.js").read_text(encoding="utf-8")
template = (HERE/"explorer-template.html").read_text(encoding="utf-8")
assert template.count("@@DATA@@") == template.count("@@SCRIPT@@") == 1
assert "</script" not in script.lower()
(HERE/"explorer.html").write_bytes(template.replace("@@DATA@@",embedded).replace("@@SCRIPT@@",script).encode())
