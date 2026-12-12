#!/usr/bin/env python3
import os
from pathlib import Path

def has_module_header(text):
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index + 2)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith("/--", index):
            end = text.find("-/", index + 2)
            if end < 0:
                return False
            index = end + 2
        else:
            return text.startswith("module", index) and (
                index + 6 == len(text) or text[index + 6].isspace()
            )
    return False

root = Path(__file__).resolve().parents[1]
failed = False
for directory, dirs, names in os.walk(root, followlinks=False):
    dirs[:] = [d for d in dirs if d not in {".git", ".lake", "node_modules"}]
    for name in names:
        if not name.endswith(".lean"):
            continue
        path = Path(directory) / name
        if path.is_symlink():
            print(f"{path.relative_to(root)}: symbolic link")
            failed = True
            continue
        text = path.read_text(encoding="utf-8")
        if name != "lakefile.lean" and not has_module_header(text):
            print(f"{path.relative_to(root)}: missing module header")
            failed = True
        if len(text.splitlines()) > 10_000:
            print(f"{path.relative_to(root)}: exceeds 10,000 lines")
            failed = True
raise SystemExit(failed)
