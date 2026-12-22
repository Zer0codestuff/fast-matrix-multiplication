#!/usr/bin/env python3
"""Exact independent rank-8 rectangle obstruction for each complete physical leg."""
from row_primitive import *
from collections import Counter

def bmask(x):return sum((int(t)%2)<<i for i,t in enumerate(x))
def bits(u):
    while u:
        l=u&-u;u^=l;yield l.bit_length()-1
def span(values):
    q=[0]*8
    for a in values:
        for i in range(7,-1,-1):
            if a>>i&1:
                if q[i]:a^=q[i]
                else:q[i]=a;break
    return tuple(q)
def rin(S):return sum(bool(a)for a in S)
def modulo(a,S):
    for i in range(7,-1,-1):
        if a>>i&1 and S[i]:a^=S[i]
    return a
def compatible(a,X,Y):
    V=np.ones((len(X),len(Y)),dtype=bool)
    for K in CY[a]:V&=(abs(X@K@Y.T)<=1)
    return [int.from_bytes(np.packbits(L,bitorder='little').tobytes(),'little')for L in V]
def task(a,rec,all_states=False):
    X=np.array(rec['terminal_rows'][a],dtype=np.int64).reshape(-1,8)
    Y=np.array(rec['terminal_columns'][(a+1)%3],dtype=np.int64).reshape(-1,8)
    P=compatible(a,X,Y);sx=list(map(bmask,X));sy=list(map(bmask,Y))
    full=(1<<len(Y))-1;ok=rin(span(sx))==8 and rin(span(sy))==8;Q=[full]if ok else [];seen={full}if ok else set();L=[];dead=set();cert=None;N=0;high=Counter()
    while Q:
        z=Q.pop();N+=1
        A=[i for i,m in enumerate(P)if m&z==z]
        S=span(sx[i]for i in A)
        if rin(S)==8:
            high[z.bit_count()]+=1
            L.append((z,A))
            if cert is None:
                cert=dict(left=[X[i].tolist()for i in A],right=[Y[i].tolist()for i in bits(z)])
                if not all_states:break
            # This node is already a live state; its children can still yield
            # other rank-8 bicliques. A dual family census branches on all
            # masks not in closure; a feasibility decision stops above.
            C0=set(P[i]&z for i in range(len(P))if (P[i]&z)!=z)
        else:
            C0={P[i]&z for i in range(len(P))if modulo(sx[i],S)}
        C0-=seen;C0-=dead
        for c in sorted(C0,key=int.bit_count,reverse=False):
            if c.bit_count()<8 or rin(span(sy[j]for j in bits(c)))<8:dead.add(c);continue
            seen.add(c);Q.append(c)
        if N%100000==0:print('step',a,N,len(Q),len(seen),len(dead),len(L),flush=True)
    stats=dict(leg=a,left_count=len(X),right_count=len(Y),visited=N,states=len(seen),dead=len(dead),
         feasibility=bool(cert),certificate=cert,counts=dict(high),done=not Q)
    return stats,L,[P,X,Y]
if __name__=='__main__':
    rec=json.loads((H/'gauge-complete.json').read_text())
    records=[]
    for a in range(3):
        q,_,_=task(a,rec)
        records.append(q);print({k:v for k,v in q.items()if k!='certificate'},flush=True)
    (H/'rank-eight-bicliques.json').write_text(json.dumps(records,separators=(',',':'))+'\n')
