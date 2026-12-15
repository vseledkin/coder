"""Share the reference suite's temporary state directory with Coder."""

import pytest


@pytest.fixture(autouse=True)
def coder_home(isolated_home, monkeypatch):
    monkeypatch.setenv("CODER_HOME", str(isolated_home))
