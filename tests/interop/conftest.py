"""Shared pytest fixtures for cross-implementation interop suites."""

from __future__ import annotations

import sys
from collections.abc import Iterator
from pathlib import Path

import pytest

INTEROP_DIR = Path(__file__).resolve().parent
if str(INTEROP_DIR) not in sys.path:
    sys.path.insert(0, str(INTEROP_DIR))

from helpers import PureRustHelper  # noqa: E402


@pytest.fixture(scope="session")
def rust_helper() -> Iterator[PureRustHelper]:
    with PureRustHelper() as helper:
        yield helper
