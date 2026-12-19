"""Exact-model lazy PB enumeration of arbitrary same-deleted-direction W substitutions."""
from binary425_D109_single_axis_tangent import *
from pathlib import Path
from functools import lru_cache
import random,sys,numpy as np,z3
from collections import defaultdict, Counter

def subspaces(d):
    Y=[(1,())];Z={1}
    for V,C in Y:
        for i in range(1,1<<d):
            if V>>i&1:continue
            u=V|sum(1<<(i^j) for j in bits(V))
            if u not in Z:Z.add(u);Y.append((u,C+(i,)))
    return Y[1:]
def line(u,v):return sum(u<<(j*4)for j in bits(v))
def lb(a,b):
    if a>b:a,b=b,a
    return (2*b if a==1 else (7*b+1)//2 if a==2 else (24*b+6)//5 if a==3 else 26 if b==4 else 32)
SUB=[
    ([line(u,v)for u in U for v in V],lb(len(U),len(V)))
    for _,U in subspaces(4)for _,V in subspaces(5) if (len(U),len(V))!=(4,5)
]
assert len(SUB)==24617
rank_path=Path('binary425-D179-physical-cut-slice-ranks.npy')
if rank_path.exists():RR=np.load(rank_path)
else:
    def rank(q):
        E=[0]*4;r=0
        for j in range(5):
            x=(q>>(4*j))&15
            while x:
                k=x.bit_length()-1
                if E[k]:x^=E[k]
                else:E[k]=x;r+=1;break
        return 2*r
    RR=np.fromiter((rank(q)for q in range(1<<20)),dtype=np.uint8,count=1<<20);np.save(rank_path,RR)
INDEX=np.arange(1<<20,dtype=np.uint32)
def physical_tests(T,w,D0):
    enable=np.bitwise_count(INDEX&w)&1
    assert len(INDEX)==len(D0)
    out={}
    for Q,r in SUB:
        m=0;n=0;ok=False
        for q in Q:
            t=int(D0[q]);m|=t
            if enable[q]:n|=t^0xffffffff;ok=True
            else:n|=t
        if not ok:
            assert m.bit_count()>=r
            continue
        plus=m^0xffffffff;minus=n^0xffffffff
        assert not plus&minus
        other=(0xffffffff^plus^minus).bit_count()
        need=r-other
        if need>0:out[plus,minus]=max(out.get((plus,minus),0),need)
    return out,enable
def run(T,w,limit,seconds,seed,FP):
    W=[t[2]for t in T];U=np.asarray([sum(1<<i for i in range(32)if W[i]>>k&1)for k in range(20)],dtype=np.uint32)
    D0=np.zeros(1<<20,dtype=np.uint32)
    for k in range(20):D0[(1<<k):1<<(k+1)]=D0[:1<<k]^U[k]
    forms,on=physical_tests(T,w,D0)
    m=np.asarray(on,dtype=bool);assert all(np.bitwise_count(D0[~m])>=RR[~m])
    X=D0[m];Y=RR[m];Q=INDEX[m]
    z=z3.Solver();z.set(timeout=seconds*1000)
    E=[z3.Bool('s'+str(j))for j in range(32)]
    for i in range(32):
        if W[i]==w:z.add(z3.Not(E[i]))
    for (a,b),c in forms.items():
        terms=[(E[j],1)for j in bits(a)]+[(z3.Not(E[j]),1)for j in bits(b)]
        if len(terms)<c:
            z.add(False);break
        z.add(z3.PbGe(terms,c))
    violated=set();n=0;t=time.time();trials=0;hist=Counter()
    while n<limit:
        r=z.check();trials+=1
        if r==z3.unknown:return {'status':'timeout','n':n,'trials':trials,'forms':len(forms),'scalar_added':len(violated),'hist':hist,'time':time.time()-t}
        if r==z3.unsat:return {'status':'complete','n':n,'trials':trials,'forms':len(forms),'scalar_added':len(violated),'hist':hist,'time':time.time()-t}
        M=z.model();p=sum(int(z3.is_true(M.eval(E[j],model_completion=True)))<<j for j in range(32))
        y=np.bitwise_count(X^np.uint32(p));bad=np.flatnonzero(y<Y)
        if len(bad):
            # Strongest violated constraints first; every other cut is screened
            # again before accepting a model. Repeated masks need only maximal rhs.
            cand=bad if len(bad)<64 else bad[np.r_[0:32,len(bad)-32:len(bad)]]
            cand=sorted(cand,key=lambda j:(int(y[j])-int(Y[j]),int(Q[j])))
            for v in cand:
                a=int(X[v]);b=int(Y[v]);k=(a,b)
                if k in violated:continue
                violated.add(k)
                z.add(z3.PbGe([(z3.Not(E[j]) if a>>j&1 else E[j],1)for j in range(32)],b))
            continue
        print('CANDIDATE',seed,w,p,p.bit_count(),file=FP,flush=True)
        n+=1;hist[p.bit_count()]+=1
        z.add(z3.Or([z3.Not(E[j])if p>>j&1 else E[j]for j in range(32)]))
    return {'status':'cap','n':n,'trials':trials,'forms':len(forms),'scalar_added':len(violated),'hist':hist,'time':time.time()-t}
if __name__=='__main__':
    lo,hi,lim,seconds=map(int,sys.argv[1:5]);P=Path('binary425-D167-seed-drop-kernel-input.json')
    S=json.loads(P.read_text())['pool'];path=Path(f'binary425-D179-annotation-{lo}-{hi}.log')
    with path.open('w')as f:
        for i in range(lo,hi):
            z=S[i];w=z['initial_deleted'][2]
            G=run(z['terms'],w,lim,seconds,i,f)
            print(i,G,flush=True)
