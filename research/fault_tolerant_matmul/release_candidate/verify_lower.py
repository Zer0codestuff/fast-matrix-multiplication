"""Rebuild the signed seed fixture, compile the small right-first enumerator in a temp dir."""
from pathlib import Path
import tempfile,subprocess
from verify import D,states
expected=str(len(states))+'\n'+'\n'.join(' '.join(map(str,row)) for row in states)+'\n'
assert (D/'signed_inputs.txt').read_text()==expected
with tempfile.TemporaryDirectory() as td:
    dest=Path(td);(dest/'signed_inputs.txt').write_text(expected);exe=dest/'lower'
    subprocess.run(['c++','-O3','-std=c++17',str(D/'triple_dual.cpp'),'-o',str(exe)],check=True)
    res=subprocess.run([str(exe)],cwd=dest,text=True,capture_output=True,check=False)
    report='EXHAUSTED right triples=22369536 unary survivors=158900 left completions before pruning=5047289 full survivors=0'
    assert res.returncode==1 and not res.stdout and res.stderr.strip().splitlines()[-1]==report
    print(report)
    print('No three binary rank-one probes detect every error; the four-probe clean path is optimal.')
