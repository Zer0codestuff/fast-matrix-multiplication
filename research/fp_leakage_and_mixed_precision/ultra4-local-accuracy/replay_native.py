"""Portable replay of the stored artifacts on an independent native binary32 path."""
from fractions import Fraction
from pathlib import Path
import tempfile, subprocess, gzip, json, os
P=Path(__file__).resolve().parent
def read(n):return json.loads(gzip.decompress((P/n).read_bytes()))
circuits=read('circuits.json.gz'); cases=read('finite.json.gz')
words=[str(len(circuits))]; expected=[]; references=[]
for name,((m,n,p),prog) in circuits.items():
    for width,gates,outs in prog:
        words.extend(map(str,(width,len(gates),len(outs))))
        words.extend(str(x) for pair in gates for x in pair)
        words.extend(map(str,outs))
    tests=[(g,d) for g,d in enumerate(cases[name]) if 'y' in d]
    words.append(str(len(tests)))
    for g,d in tests:
        k,i=divmod(g,m); Y=d['y']; j=max(range(n),key=lambda j:abs(Y[j]))
        q=d['q']; t=Fraction(1,2**q)
        a=[Fraction(v)+(t if h==i*n+j else 0) for h,v in enumerate(d['a'])]
        b=[Fraction(v)+(t*Y[h//p] if h%p==k else 0) for h,v in enumerate(d['b'])]
        words.extend(map(str,(g,q)))
        for v in a+b:
            f=float(v);assert Fraction(f)==v;words.append(f.hex())
        expected.append(Fraction(d['out'][1],2**(2*q)))
        references.append(sum(a[i*n+h]*b[h*p+k] for h in range(n)))
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/'roundoff'
    subprocess.run([os.environ.get('CC','cc'),'-std=c11','-O2','-fno-fast-math',
                    '-ffp-contract=off',str(P/'native.c'),'-lm','-o',str(exe)],check=True)
    got=subprocess.run([str(exe)],input='\n'.join(words),text=True,capture_output=True,check=True)
    actual=[Fraction(float.fromhex(v)) for v in got.stdout.splitlines()]
assert actual==expected
assert all(real and abs(obs-real)>=abs(real) for obs,real in zip(actual,references))
errors=[abs(obs-real)/abs(real) for obs,real in zip(actual,references)]
print(f'Native binary32: {len(errors)} exactly matched nonzero reference products; '
      f'{sum(v==0 for v in actual)} rounded to zero, '
      f'{sum(abs(v)>1 for v in errors)} larger than unit local scaled error.')
print('Maximum local scaled error:',max(errors))
