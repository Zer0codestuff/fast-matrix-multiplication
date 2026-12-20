"""Measure exact quadratic obstruction to combining the two helper motions."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=6)
p.add_argument('--offset',type=int,default=0);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a954_helper_tangent_newton_lift.py').read_text()
exec(s[s.index("s=Path('fmm_a951"):s.index('out=[];saved=[]')])
E=json.load(open('FMM-A954-helper-tangent-newton-lift.json'))
def primitive(d):
    k=min(d);q=d[k];return tuple(sorted((i,x/q)for i,x in d.items()))
out=[]
for d in E[a.offset:a.offset+a.limit]:
    if time.monotonic()>deadline:break
    h=d['helpers'];J=I+h;T=compact(J);x={tuple(k):Q(v)for k,v in next(q for q in G if q['helpers']==h)['first_nontrivial_tangent']}
    L,_=directions(T,None);L=[u for u in L if any(k[0]>=14 for k in u)and primitive(u)!=primitive(x)]
    M,vs,A=variables(T);Mi=set(M);prep=None
    def obstruction(y):
        global prep
        if any(k not in Mi for k in y):return 'outside row support'
        if not y:return None
        if prep is None:prep=prepare(A)
        rows,cols,W,Jp=prep;B=flint.fmpq_mat([[str(y.get(i,0))]for i in M])
        v=W*flint.fmpq_mat([[B[i,0]]for i in rows])
        return None if Jp*v==B else 'outside exact linear image'
    X=coefficient([T,pack(T,x)],2);assert not obstruction(X)
    tests=[]
    for y in L:
        if time.monotonic()>deadline:break
        Y=coefficient([T,pack(T,y)],2);z=dict(x)
        for k,r in y.items():z[k]=z.get(k,0)+r
        S=coefficient([T,pack(T,z)],2);C0=collections.Counter(S);C0.subtract(X);C0.subtract(Y)
        mixed=obstruction({k:v for k,v in C0.items()if v});other=obstruction(Y)
        tests.append(dict(second_individual=other,mixed_bilinear=mixed))
    print(h,tests,flush=True)
    out.append(dict(helpers=h,tests=tests))
with Path(f'FMM-A961-helper-tangent-mixed-second-jet-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),flush=True)
