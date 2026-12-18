"""Compress a modular E20 specialization into exact equality-orbit coefficient dictionaries."""
from pathlib import Path
from collections import defaultdict
import json,sys
from finite_e20_d13_orbit_kernel import axes
from e12_circuit import circuit
from evaluate_mod_fmm import clone
from modular_common_factor import SparseRows

def tag(T,d):
    k,V,b=T
    V=tuple(v if v<5 else 5 if v==d-1 else -1 if v==d else v+1 for v in V)
    def rep(v):
        M={};w=tuple(u if u<6 else M.setdefault(u,6+len(M)) for u in v)
        return w,M
    Q=[rep(V[i:]+V[:i]) for i in range(3)] if k=='triangle_cube' else [rep(V)]
    q,D=min(Q,key=lambda t:t[0])
    return (k,q,b),D
def shape_coeff(u,v,active):
    M=active.copy()
    h,j=(x if x<6 else M.setdefault(x,6+len(M)) for x in (u[1],v[1]))
    return u[0],h,v[0],j

def run(d,p):
    H,T,out,W,syn,front,L=circuit(d,variant='e20',meta=True)
    U,O=zip(*(clone(t,o,p) for t,o in zip(T,out,strict=True)),strict=True)
    R=[SparseRows(q,p) for q in U];A=axes(d)
    C=[[(u,v) for u in A[j] for v in A[(j+1)%3]] for j in range(3)]
    groups={}
    for i,T0 in enumerate(L):
        k,act=tag(T0,d)
        if k not in groups:groups[k]=(i,act)
    D=[]
    for k,(i,act) in sorted(groups.items()):
        F=[]
        for j in range(3):
            m={}
            for q,v in R[j].row(O[j][i]).items():
                a,b=C[j][q];r=shape_coeff(a,b,act)
                assert r not in m or m[r]==v,(k,j,r,m[r],v)
                m[r]=v
            F.append(sorted(m.items()))
        D.append((k,F))
    J=dict(d_reference=d,prime=p,residue=d%p,shape=H,rank_reference=len(W),distinct_templates=len(D),forms=D)
    Path(f'E20-ORBIT-COEFFICIENTS-d{d}-p{p}.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
    print({k:v for k,v in J.items() if k!='forms'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
