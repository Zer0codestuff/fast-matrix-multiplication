"""Index-three lattice moves in all vertex modes, including exact nonflip families."""
from collections import defaultdict, Counter
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import math,json
import numpy as np
from packet_313_rational_nonflip_families import write_germ,candidate,physical,X,score,canonical,sha
from packet_six_tangent_rank import projective
from invariant_gauge import val3
D=X.dims

def normalize_rows(M):
    out=[]
    for A in M:
        idx=next((k for k,q in enumerate(A) if q.any()),None)
        if idx is None:raise RuntimeError('primitive matrix reduced to zero')
        a=A[idx,:];j=int(np.flatnonzero(a)[0]);a=a*int(a[j])%3
        out.append(tuple(a.tolist()) if all(np.array_equal(z,z[j]*a%3) for z in A) else None)
    return out

def all_changes(R,V,ax,enlarge):
    # Left A and right C about the ax-th ambient vertex.
    n,b,c=D[ax],D[(ax+1)%3],D[(ax-1)%3]
    A=R[ax].reshape(-1,n,b);C=R[(ax-1)%3].reshape(-1,c,n)
    P0=A.transpose(0,2,1) if enlarge else C
    P1=C.transpose(0,2,1) if enlarge else A
    refs=normalize_rows(P0)
    idx=defaultdict(list)
    for i,r in enumerate(refs):
        if r is not None:idx[r].append(i)
    M=P1.transpose(1,0,2).reshape(n,-1)
    Q0=np.asarray(list(projective(n)),dtype=np.int16)
    crt=[]
    for j in range(0,len(Q0),384):
        S=Q0[j:j+384]
        danger=np.any(((S@M)%3).reshape(len(S),len(V),-1),axis=2).astype(np.int8)
        gain=np.zeros_like(danger)
        for k,r in enumerate(S):
            ix=idx.get(tuple(r.tolist()),())
            gain[k,list(ix)]=1
        L=V[None,:]+gain-danger
        B=np.sum(L<0,axis=1);F=-np.sum(np.minimum(0,L),axis=1)
        for q in range(len(S)):
            crt.append((int(B[q]),int(F[q]),S[q].tolist()))
    return crt

def states():
    G=write_germ();D0=[]
    orig=[(w,*[tuple(int(c) for c in X.A[a][k]) for a in range(3)]) for k,(w,F) in enumerate(X.T)]
    todo=[('base',orig)]
    for k,g in enumerate(G):
        seen=set();j0=sorted({j for j,_ in g['affected']})
        for v in (Q(-9),Q(-3),Q(-2),Q(-1),Q(-2,3),Q(-1,3),Q(-1,9),Q(1,9),Q(1,3),Q(2,3),Q(1),Q(2),Q(3),Q(9)):
            H=candidate(g,v)
            if H is None:continue
            s=score(canonical(H))
            if s[-1] or s[:3]>(18,9,11):continue
            V=orig.copy()
            for j in j0:
                z=physical(H[j]);Z=[]
                for l,f in enumerate(z['factors']):
                    u=[0]*X.N[l]
                    for i,c in f:u[i]=c
                    Z.append(tuple(u))
                V[g['ids'][j]]=(Q(z['w']),*Z)
            sig=tuple((val3(V[g['ids'][j]][0]),tuple(tuple(t%3 for t in a) for a in V[g['ids'][j]][1:])) for j in j0)
            if sig not in seen:
                seen.add(sig)
                todo.append((str((k,str(v))),V))
    return todo

def run():
    O=[]
    for label,T0 in states():
        R=[np.array([a[i+1] for a in T0],dtype=np.int16)%3 for i in range(3)]
        V=np.array([val3(w) for w,*_ in T0],dtype=np.int16)
        start=(int(np.sum(V<0)),-int(np.minimum(V,0).sum()))
        q=[]
        for i in range(3):
            for e in (False,True):
                L=all_changes(R,V,i,e)
                L.sort(key=lambda t:(t[0],t[1],t[2]))
                q.append(dict(axis=i,enlarged=e,rank_budget=[L[0][0],L[0][1]],direction=L[0][2],tested=len(L),
                    improving=sum((x,y)<start for x,y,_ in L),top=L[:5]))
        out=dict(label=label,base=start,scout=q)
        O.append(out);print(dict(label=label,base=start,scout=[r['rank_budget'] for r in q]),flush=True)
        Path('packet_313_lattice_search_result.json').write_text(json.dumps(dict(sha=sha,states=O),indent=2)+'\n')
if __name__=='__main__':run()
