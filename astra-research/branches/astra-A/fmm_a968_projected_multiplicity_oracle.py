"""Contraction-capacity lower bounds allowing arbitrary fixed-factor multiplicities."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=12);p.add_argument('--separations',type=int,default=50);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
E0={}
for f in glob.glob('FMM-A966-fixed-axis-slice-rank-forcing-offset*.json'):
 for w in json.load(open(f)):E0[tuple(w['helpers'])]=w
def normal(v):
    g=math.gcd(*v)
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v)
def solve(T,k,F0):
    u,v=[i for i in range(3)if i!=k];X=np.array([t[k]for t in T],dtype=np.int64)
    A=np.array([np.outer(t[u],t[v])for t in T],dtype=np.int64)
    P0=list(dict.fromkeys(normal(t[k])for t in T));I0={x:i for i,x in enumerate(P0)}
    slots=[I0[normal(t[k])]for t in T]
    Y=[z3.Int('m'+str(i))for i in range(len(P0))];S=z3.Solver()
    S.add(z3.Sum(*Y)<=18,*[x>=0 for x in Y]);counts=collections.Counter()
    C={}
    def add(J,r,ell):
        J=tuple(sorted(set(J)))
        if not J or C.get(J,{}).get('rank',0)>=r:return False
        C[J]=dict(rank=r,ell=ell);S.add(z3.Sum(*[Y[j]for j in J])>=r);return True
    if F0:
        for d in F0['certificates']:
            add([slots[i]for i in d['slots']],d['slice_rank'],{'native_slots':d['slots'],'weights':d['weights']})
    def cut(ell,m=None):
        h=math.lcm(*(Q(x).denominator for x in ell));z=np.array([int(h*Q(x))for x in ell],dtype=np.int64)
        if max(map(abs,z))>10**12:return False
        v=X@z
        J=tuple(sorted({slots[i]for i,t in enumerate(v)if t}))
        if not J:return False
        g=None if m is None else sum(m[j]for j in J)
        if g is not None and g>=sum(bool(x)for x in v):return False
        r=flint.nmod_mat((np.einsum('i,ijk->jk',v%101,A,optimize=True)%101).tolist(),101).rank()
        if m is not None and g>=r:return False
        return add(J,r,list(map(int,z)))
    def projection_cut(W,m):
        C=[]
        for ell in W:
            h=math.lcm(*(Q(x).denominator for x in ell));z=[int(h*Q(x))for x in ell]
            if max(map(abs,z))>10**12:return False
            C.append(z)
        P=np.array(C,dtype=np.int64)
        U=P@X.T
        J=tuple(sorted({slots[i]for i in range(len(T))if any(U[:,i])}))
        if not J:return False
        g=sum(m[j]for j in J)
        if g>=sum(bool(any(U[:,i]))for i in range(len(T))):return False
        B=np.einsum('pi,ijk->pjk',U%101,A,optimize=True)%101
        r=max(flint.nmod_mat(np.moveaxis(B,k,0).reshape(B.shape[k],-1).tolist(),101).rank()for k in range(3))
        if B.shape[0]==3:
            A0,A1,A2=B;Z=np.zeros_like(A0)
            K=np.block([[Z,-A2,A1],[A2,Z,-A0],[-A1,A0,Z]])%101
            r=max(r,(flint.nmod_mat(K.tolist(),101).rank()+1)//2)
        return add(J,r,{'projection':C}) if g<r else False
    d=X.shape[1]
    for i in range(d):cut([int(j==i)for j in range(d)])
    for i,j in itertools.combinations(range(d),2):
        cut([int(k==i)+int(k==j)for k in range(d)])
    result='unknown';m=None
    for it in range(a.separations):
        if time.monotonic()>deadline:break
        S.set(timeout=max(100,int(1000*min(2,deadline-time.monotonic()))))
        r=S.check();result=str(r)
        if r!=z3.sat:break
        R=S.model();m=[R.eval(y).as_long()for y in Y]
        hit=False
        for b in range(30):
            # Candidate witnesses annihilate an independent collection of
            # highly allocated factor lines.
            J=sorted(range(len(P0)),key=lambda i:(-m[i]+rng.randrange(0,3)/4,rng.random()))
            B=[];L=sp.zeros(0,d);cnt=0
            desired=d-1-rng.randrange(0,4)
            for i in J:
                x=sp.Matrix([P0[i]])
                if L.col_join(x).rank()>cnt:
                    L=L.col_join(x);cnt+=1
                if cnt>=desired:break
            W=L.nullspace()
            if len(W)>1 and projection_cut(W,m):hit=True
            for v0 in W+[sum((rng.choice((1,2,-1))*z for z in W),sp.zeros(d,1)) for _ in range(2)]:
                if cut(v0,m):hit=True
        if not hit:break
    return dict(axis=k,lines=len(P0),answer=result,cuts=[dict(lines=J,**d)for J,d in C.items()],
                last_multiplicity=m)
out=[]
for h in R:
    if time.monotonic()>deadline:break
    T=compact(I+h);f=E0.get(tuple(h));B=[]
    for k in range(3):
        q=solve(T,k,f['axes'][k]if f else None);B.append(q)
    print(h,[(q['answer'],len(q['cuts']))for q in B],flush=True)
    out.append(dict(helpers=h,axes=B))
with Path(f'FMM-A968-projected-multiplicity-oracle-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'),default=str);file.write('\n')
print('TOTAL',len(out),collections.Counter(q['answer']for x in out for q in x['axes']),flush=True)
