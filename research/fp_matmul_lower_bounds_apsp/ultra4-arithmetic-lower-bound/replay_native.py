"""Cross-check finite normal-range fixtures in independent native fp16 arithmetic."""
from pathlib import Path
import tempfile, subprocess, os
P=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as temp:
    for source in ('native_winograd.c','native_strassen.c'):
        exe=Path(temp)/source[:-2]
        subprocess.run([os.environ.get('CC','cc'),'-std=c11','-O2','-fno-fast-math',
                        '-ffp-contract=off',str(P/source),'-lm','-o',str(exe)],check=True)
        subprocess.run([str(exe)],check=True)
