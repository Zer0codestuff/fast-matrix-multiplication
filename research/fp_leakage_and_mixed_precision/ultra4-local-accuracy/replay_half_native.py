"""Independent native binary16 replay; validates all 191 normal-target zero pairs."""
from fractions import Fraction
from pathlib import Path
import tempfile, subprocess, gzip, json, os
P=Path(__file__).resolve().parent
def read(n):return json.loads(gzip.decompress((P/n).read_bytes()))
circuits=read('circuits.json.gz'); cases=read('half.json.gz')
words=[str(len(circuits))]; expected=[]; references=[]
for name,((m,n,p),prog) in circuits.items():
    for width,gates,outs in prog:
        words.extend(map(str,(width,len(gates),len(outs))))
        words.extend(str(x) for pair in gates for x in pair)
        words.extend(map(str,outs))
    tests=[(g,d) for g,d in enumerate(cases[name]) if d]
    words.append(str(len(tests)))
    for g,(A,B,j,z) in tests:
        k,i=divmod(g,m); t=Fraction(1,2**7)
        a=[Fraction(32*v)+(t if h==i*n+j else 0) for h,v in enumerate(A)]
        b=[Fraction(32*v)+(t if h==j*p+k else 0) for h,v in enumerate(B)]
        words.extend(map(str,(g,7)))
        for v in a+b:
            f=float(v);assert Fraction(f)==v;words.append(f.hex())
        expected.append(Fraction(z,2**14))
        references.append(sum(a[i*n+h]*b[h*p+k] for h in range(n)))
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/'roundoff'
    subprocess.run([os.environ.get('CC','cc'),'-std=c11','-O2','-fno-fast-math',
                    '-ffp-contract=off','-DBINARY16=1',str(P/'native.c'),'-lm','-o',str(exe)],check=True)
    got=subprocess.run([str(exe)],input='\n'.join(words),text=True,capture_output=True,check=True)
    actual=[Fraction(float.fromhex(v)) for v in got.stdout.splitlines()]
assert len(actual)==len(references)==len(expected)==191
assert actual==expected==[0]*191
assert references==[Fraction(1,2**14)]*191
print('Native binary16: all 191 normal reference values are computed as zero.')
