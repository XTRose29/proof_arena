"""Review a submission and its local import closure as one immutable source bundle."""
from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

COMPLETE_PREFIX = "-- File: Submission.lean\n"
INCOMPLETE_PREFIX = "-- Incomplete submission: missing local modules: "


def lean_imports(source: str) -> list[str]:
    # Mask nested Lean comments and strings before looking for import commands.
    masked = list(source)
    depth = 0
    string = False
    i = 0
    while i < len(source):
        pair = source[i:i + 2]
        if not string and pair == "/-":
            depth += 1
            masked[i:i + 2] = "  "
            i += 2
            continue
        if depth and pair == "-/":
            depth -= 1
            masked[i:i + 2] = "  "
            i += 2
            continue
        if not depth and not string and pair == "--":
            end = source.find("\n", i)
            end = len(source) if end < 0 else end
            masked[i:end] = " " * (end - i)
            i = end
            continue
        if not depth and source[i] == '"':
            string = not string
            masked[i] = " "
        elif string and source[i] == "\\":
            masked[i:i + 2] = "  "
            i += 2
            continue
        elif depth or string:
            if source[i] != "\n":
                masked[i] = " "
        i += 1
    imports = []
    for match in re.finditer(r"^\s*(?:(?:public|meta|private)\s+)*import\s+([^\n]+)", "".join(masked), re.M):
        imports.extend(match.group(1).split())
    return imports


def local_module_path(module: str) -> str:
    parts = module.split(".")
    if not all(part and re.fullmatch(r"[\w'’]+", part) for part in parts):
        raise ValueError(f"Unsupported local module name: {module}")
    return "/".join(parts) + ".lean"


@dataclass(frozen=True)
class SubmissionBundle:
    files: tuple[tuple[str, str], ...]
    missing: tuple[str, ...]

    def require_complete(self) -> "SubmissionBundle":
        if self.missing:
            raise ValueError("Incomplete submission: missing local modules: " + ", ".join(self.missing))
        return self

    @property
    def content(self) -> str:
        warning = INCOMPLETE_PREFIX + ", ".join(self.missing) + "\n" if self.missing else ""
        return warning + "\n\n".join(f"-- File: {name}\n{source.rstrip()}" for name, source in self.files) + "\n"


def collect_submission(primary: str, read_support: Callable[[str], str | None]) -> SubmissionBundle:
    files = {"Submission.lean": primary}
    missing: set[str] = set()
    visiting: set[str] = set()
    visited: set[str] = set()

    def visit(name: str) -> None:
        if name in visiting:
            raise ValueError(f"Cyclic local import: {name}")
        if name in visited:
            return
        visiting.add(name)
        for module in lean_imports(files[name]):
            if module != "Submission" and not module.startswith("Submission."):
                continue
            rel = local_module_path(module)
            if rel not in files:
                source = read_support(rel)
                if source is None:
                    missing.add(module)
                    continue
                files[rel] = source
            visit(rel)
        visiting.remove(name)
        visited.add(name)

    visit("Submission.lean")
    return SubmissionBundle(tuple(files.items()), tuple(sorted(missing)))


def load_submission(path: Path) -> SubmissionBundle:
    support = path.with_name(path.stem + "_support")

    def read_support(rel: str) -> str | None:
        target = support / rel
        if not target.resolve().is_relative_to(support.resolve()):
            raise ValueError(f"Local module escapes submission directory: {rel}")
        return target.read_text(encoding="utf-8") if target.is_file() else None

    return collect_submission(path.read_text(encoding="utf-8"), read_support)
