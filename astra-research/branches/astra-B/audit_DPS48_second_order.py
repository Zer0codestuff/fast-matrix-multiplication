"""Quadratic obstruction space for the ten-dimensional exact full tangent chart."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from flint import nmod_mat,fmpq_mat
from fractions import Fraction as F
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data,physical,froze

def run(name,p):
    J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[]
    F0,D=get_data(name);assert D==J['reference_common_denominator'];A,G,place=physical(F0)
    fixed=set(J['chart_fixed_indices']);cols=[i for i in range(2304)if i not in fixed];d=len(J['vectors'])
    for S in J['vectors']:
        v=[0]*2304
        for i,x in S:v[i]=int(x)
        assert all(not v[i]for i in fixed);K.append(v)
    anchorCO=[];fr=froze(F0)if name=='201'else set()
    for a,r,i in product(range(3),sorted(fr),range(16)):anchorCO.append([u[place(a,r,i)]for u in K])
    anchor_rank=fmpq_mat(anchorCO).rank()if anchorCO else 0
    M=list(combinations_with_replacement(range(d),2));Z=[[0]*len(M)for _ in range(4096)]
    Q=[[[[(i,int(k[place(a,r,i)])%p)for i in range(16)if k[place(a,r,i)]%p]for r in range(48)]for a in range(3)]for k in K]
    R=[[[((i,x%p))for i,x in enumerate(V)if x%p]for V in P]for P in F0]
    for s,(i,j)in enumerate(M):
        for h in range(48):
            for a,b in ((0,1),(0,2),(1,2)):
                c=3-a-b
                for u,v in ((i,j),(j,i))if i!=j else ((i,i),):
                    P=[None]*3;P[a],P[b],P[c]=Q[u][a][h],Q[v][b][h],R[c][h]
                    for (x,w),(y,z),(k,t)in product(*P):Z[(16*x+y)*16+k][s]+=w*z*t
    print('data',name,d,'anchor strict subspace',d-anchor_rank,flush=True)
    t0=time.monotonic();B=nmod_mat([[U[i]for i in cols]+Z[j]for j,U in enumerate(A)],p);R0,n=B.rref()
    rr=len(cols)-d
    G=[]
    for i in range(rr,n):
        assert all(not R0[i,j]for j in range(len(cols)))
        G.append([(u,v,int(R0[i,len(cols)+h]))for h,(u,v)in enumerate(M)if R0[i,len(cols)+h]])
    O=dict(name=name,p=p,variables=d,anchor_preserving_dim=d-anchor_rank,quadratic_obstruction_dim=len(G),equations=G,seconds=time.monotonic()-t0,scope='modular quadratics, full exact chart tangent; neither tangent nor vanishing mod p guarantees rational integration')
    Path(f'DPS48-FULL-TANGENT-{name}-SECOND-ORDER-p{p}.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='equations'else [len(e)for e in v]for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521)
