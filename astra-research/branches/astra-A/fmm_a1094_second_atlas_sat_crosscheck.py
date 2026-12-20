"""Independent unary finite-domain check of the published local capacity list."""
import argparse,collections,time
from pathlib import Path
import z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=65);a=p.parse_args()
name='FMM-A1054-transfer-capacity-cover-offset1-round2.txt'
B=iter(map(int,Path(name).read_text().split()));assert next(B)==1
n,z=next(B),next(B);h=[next(B)for _ in range(5)]
C=[[(next(B),next(B))for j in range(next(B))]for i in range(z)];assert next(B,None)is None
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
A0=Path('FMM-A1054-second-three-external-capacity-atlas-round2.log').read_text().splitlines();assert 'complete' in A0[-1]
V=[tuple(map(int,r.split()[1:]))for r in A0 if r.startswith('CAPACITY ')]
assert len(V)==len(set(V)) and all(len(m)==n and sum(m)==15 for m in V)
assert all(any(sum(m[j]for j in bits(M))>=t for M,t in g)for m in V for g in C)
print('Known capacity entries independently satisfy all rows:',len(V),len(C),flush=True)
Y=[[z3.Bool(f'm_{i}_{k}')for k in range(15)]for i in range(n)]
S=z3.SolverFor('QF_FD')
S.add(z3.PbEq([(b,1)for v in Y for b in v],15))
for r in Y:
    for x,y in zip(r,r[1:]):S.add(z3.Implies(y,x))
cache={}
def cut(M,t):
    v=(M,t)
    if v not in cache:cache[v]=z3.PbGe([(b,1)for j in bits(M)for b in Y[j][:t]],t)
    return cache[v]
for g in C:S.add(z3.Or(*[cut(M,t)for M,t in g]))
for m in V:S.add(z3.Or(*[Y[j][t]for j,t in enumerate(m)if t<15]))
S.set(timeout=a.seconds*1000)
q=S.check();print('Capacity atlas completeness SAT cross-check:',q,flush=True)
if q==z3.sat:
    z=S.model();print('COUNTERMODEL',[sum(z3.is_true(z.eval(x,model_completion=True))for x in r)for r in Y],flush=True)
