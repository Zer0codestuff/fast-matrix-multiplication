"""One-cube gate synthesis over finite exact formal vector dictionaries."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,deque
from e12_cube_steiner import A as states,targets
import json,sys,time
sys.path.insert(0,str(Path('_deps').resolve()))
import z3

N=12
def canonical(v):
 q=next((x for x in v if x),0)
 return tuple(-x for x in v) if q<0 else tuple(v)
def convert(y):
 L=[0]*N
 for j,u in enumerate(y):
    if u:L[4*j+abs(u)-1]=1 if u>0 else -1
 return canonical(L)
def basis():
 Q=set();u=N//3
 for j in range(3):
    for k in range(u):
        a=[0]*N;a[j*u+k]=1;Q.add(tuple(a));a[j*u+k]=2;Q.add(tuple(a))
        for l in range(k+1,u):
            a[j*u+k]=1
            for c in (-1,1):
                a[j*u+l]=c;Q.add(tuple(a))
            a[j*u+l]=0
 return sorted(Q)

def run(cap=14,timeout=60,enrich=0):
 B=basis();G=sorted(map(convert,targets(0)))
 V=sorted(set(map(convert,states))-{(0,)*N}-set(B)-set(G))
 if enrich:
    USE=defaultdict(set)
    for i,g in enumerate(G):
        for v in set(B)|set(V)|set(G):
            for s in (-1,1):
                u=canonical(tuple(x-s*y for x,y in zip(g,v)))
                if u not in B and u not in G and u not in V and any(u):USE[u].add(i)
    V+=sorted(USE,key=lambda q:(-len(USE[q]),sum(bool(i) for i in q),sum(abs(i) for i in q),q))[:enrich]
 A=B+G+V;n=len(A);b=len(B);k=len(G)+b;I={a:i for i,a in enumerate(A)};R={};uses=defaultdict(set)
 for ix,x in enumerate(A):
    if ix<b:continue
    D={}
    for j,y in enumerate(A):
        if j==ix:continue
        for s in (1,-1):
            d=tuple(u-s*v for u,v in zip(x,y));v=canonical(d);l=I.get(v)
            if l is None or l==ix:continue
            t=1 if v==d else -1
            if j<=l:D[j,l]=(s,t)
            else:D[l,j]=(t,s)
    R[ix]=D
 U=[z3.Bool('sel'+str(j)) if j>=k else z3.BoolVal(True) for j in range(n)]
 S=z3.SolverFor('QF_FD');S.add(z3.PbLe([(U[j],1) for j in range(k,n)],cap-len(G)))
 E={(i,j,h):z3.simplify(z3.And(U[i],U[j],U[h])) for i,D in R.items() for j,h in D}
 for (i,j,h),v in E.items():
    if j>=k:uses[j].add(v)
    if h>=k:uses[h].add(v)
 for i,D in R.items():S.add(z3.Implies(U[i],z3.Or(*(z3.And(U[j],U[h]) for j,h in D))))
 for j in range(k,n):S.add(z3.Implies(U[j],z3.Or(*uses[j])))
 print('signals',n,'gates',len(E),'max paid',cap,'enrich',enrich,flush=True)
 start=time.monotonic();rounds=0;C=set();status='unknown';out=dict(n=n,gates=len(E),budget=cap,seconds=timeout,enrich=enrich)
 while (sec:=timeout-(time.monotonic()-start))>0:
    S.set(timeout=max(5,int(sec*1000)))
    status=S.check()
    if status!=z3.sat:break
    M=S.model();sel=set(range(k))|{i for i in range(k,n) if z3.is_true(M.eval(U[i],model_completion=True))}
    todo=sel-set(range(b));ok=set(range(b));outG=[]
    change=True
    while change:
        change=False
        for i in sorted(todo):
            hit=next(((j,h) for j,h in R[i] if j in ok and h in ok),None)
            if hit is None:continue
            u,v=hit;s,t=R[i][hit]
            assert A[i]==tuple(s*y+t*z for y,z in zip(A[u],A[v]))
            outG.append((A[i],A[u],A[v],s,t));ok.add(i);todo.remove(i);change=True
    rounds+=1
    miss=set(range(b,k))-ok
    if not miss:
        out.update(circuit=outG,exact_cost=len(outG));break
    frontier={i for i in range(k,n) if i not in ok and any(j in ok and h in ok for j,h in R[i])};S.add(z3.Or(*(U[i] for i in frontier)))
    for i in miss:
        G0={i};P=deque([i])
        while P:
            j=P.popleft()
            for u,v in R[j]:
                if u not in sel or v not in sel or u in G0 or v in G0:continue
                q=next((h for h in (u,v) if h in todo),None);assert q is not None
                G0.add(q);P.append(q)
        g=frozenset(G0)
        if g not in C:
            C.add(g);S.add(z3.Or(*(E[j,u,v] for j in g for u,v in R[j] if u not in g and v not in g)))
    if rounds%100==1:print('models',rounds,'miss',len(miss),'cuts',len(C),flush=True)
 out.update(status=str(status) if 'circuit' in out or status!=z3.sat else 'timeout-finished-after-last-model',
            models=rounds,cuts=len(C),used=time.monotonic()-start)
 print({k:v for k,v in out.items() if k!='circuit'},flush=True)
 Path(f'E12-CUBE-MULTIGATE-{cap}-{enrich}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
