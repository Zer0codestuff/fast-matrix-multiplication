"""Recompute exact modular tangency after nontrivial exact elementary flips."""
from collections import defaultdict,Counter
from itertools import combinations,product
from fractions import Fraction as F
from pathlib import Path
from random import Random
from time import perf_counter
import json
import numpy as np
from flint import nmod_mat
from edge_pair_abstract import abstract
from edge_pair_collision_beam import canonical,plus,merge,delta
from edge_pair_hidden_exact_deformation import raw
from orbit_dependency_transport import recon
from obstruction_collision_packet_ranks import P
HERE=Path(__file__).resolve().parent
N=13

def jac(T):
    n=N;r=len(T);D=3*n*r;A=np.zeros((n**3,D),dtype=np.int64)
    def ix(i,j,k):return (3*i+j)*n+k
    def m(x):q=F(x);return q.numerator*pow(q.denominator,-1,P)%P
    for i,(w,*B) in enumerate(T):
        for j,k in product(range(3),range(n)):
            H=B.copy();H[j]=tuple(int(k==l) for l in range(n));d=m(w)
            A[:,ix(i,j,k)]=(d*(np.einsum('u,v,w->uvw',*(np.array(list(map(m,t)),dtype=np.int64) for t in H))%P)).ravel()%P
    return A

def elementary(T):
    n=N;r=len(T);N0=n*r*3;G=[]
    def v(moves):
        A=np.zeros(N0,dtype=np.int64)
        for i,j,D,g in moves:
            for k,x in enumerate(D):A[(3*i+j)*n+k]=(g.numerator*pow(g.denominator,-1,P)*x)%P
        return A
    for i,(w,*A) in enumerate(T):
        for j in (0,1):G.append(v([(i,j,A[j],F(1)),(i,2,A[2],F(-1))]))
    for j in range(3):
        U=defaultdict(list);k,l=(j+1)%3,(j+2)%3
        for i,(w,*A) in enumerate(T):U[A[j]].append(i)
        for g in U.values():
            for a,b in combinations(g,2):
                for i,h in ((a,b),(b,a)):
                    x,y=T[i],T[h];G.append(v([(i,k,y[k+1],F(1)),(h,l,x[l+1],-x[0]/y[0])]))
    return np.column_stack(G)

def flip_cases(T):
    for j in range(1,4):
        U=defaultdict(list);k=(j%3)+1;l=((j+1)%3)+1
        for i,X in enumerate(T):U[X[j]].append(i)
        for h in U.values():
            for a,b in combinations(h,2):
                for i,q in ((a,b),(b,a)):
                    X,Y=T[i],T[q]
                    if any(X[t]==Y[t] for t in (k,l)):continue
                    for x in (F(1),F(-1)):
                        X0,Y0=list(X),list(Y);X0[k]=plus(X[k],Y[k],F(1),x);Y0[l]=plus(Y[l],X[l],F(1),-x*X[0]/Y[0])
                        A=canonical([a for p,a in enumerate(T) if p not in (i,q)]+[X0,Y0]);yield (i,q,j,str(x)),A

def choose(S,n):
    if n==0:return []
    D=nmod_mat(S.tolist(),P);R=D.rref()[0];cols=[]
    for i in range(D.nrows()):
        q=next((k for k in range(D.ncols()) if R[i,k]),None)
        if q is None:break
        cols.append(q)
    return cols

def polys(T,X):
    # Polynomial residual coefficient at degrees 1,2,3 in a linear parameter.
    D=[defaultdict(F) for _ in range(4)]
    for k,(w,*U) in enumerate(T):
        for l in product((0,1),repeat=3):
            s=sum(l)
            if not s:continue
            V=[U[j] if not l[j] else X[(3*k+j)*N:(3*k+j+1)*N] for j in range(3)]
            S=[[(i,v) for i,v in enumerate(R) if v] for R in V]
            for (i,u),(j,v),(k0,x) in product(*S):D[s][i,j,k0]+=w*u*v*x
    return [sum(bool(x) for x in v.values()) for v in D[1:]]

def exactify(T,v):
    if not any(v):return None
    A=[recon(int(a),P) for a in v]
    if any(x is None for x in A):return None
    return A if not polys(T,A)[0] else None

def analyze(T):
    J=jac(T);H=nmod_mat(J.tolist(),P);r=H.rank();d=J.shape[1]-r;G=elementary(T);g=nmod_mat(G.tolist(),P).rank();assert g<=d
    out=dict(jacobian_rank=r,nullity_upper=d,elementary_span=g,excess=d-g,linear_paths=[])
    if d>g:
        D,d0=H.nullspace();assert d==d0
        K=np.array([D[i,j] for i,j in product(range(J.shape[1]),range(d))],dtype=np.int64).reshape(J.shape[1],d)
        A=np.column_stack((G,K));P0=choose(A,d);out['tangent_witnesses']=[]
        for i in P0:
            if i>=G.shape[1]:
                v=A[:,i];u=exactify(T,v)
                out['tangent_witnesses'].append(dict(exact_rational_lift=u is not None, support=int(np.count_nonzero(v)),residual=polys(T,u) if u else None))
                if u and not any(polys(T,u)):
                    out['linear_paths'].append([str(q) for q in u])
                    for k in range(len(T)):
                        for j in range(3):
                            old=T[k][j+1];v=u[(3*k+j)*N:(3*k+j+1)*N];index=next((h for h,z in enumerate(v) if z),None)
                            if index is None:continue
                            a=-F(old[index])/v[index]
                            if a and not any(h+a*z for h,z in zip(old,v)):
                                S=canonical((w,*[tuple(k0+a*x for k0,x in zip(A,u[(3*i+j0)*N:(3*i+j0+1)*N])) for j0,A in enumerate(V)]) for i,(w,*V) in enumerate(T))
                                if len(S)<len(T) or merge(S):
                                    S=merge(S) or S;assert not delta(T,S)
                                    return out,S
    return out,None

def run(samples,variant):
    base=canonical(raw(F(variant))) if variant else canonical((w,*F0) for w,F0 in abstract())
    C=list(flip_cases(base));rng=Random(9678);rng.shuffle(C);out=[];t0=perf_counter();dest=HERE/f'edge-pair-fibre-neighbor-scan-{variant}.json'
    for k,(path,T) in enumerate(C[:samples]):
        d,W=analyze(T);d['flip']=path;out.append(d)
        print(k,path,{a:b for a,b in d.items() if a!='linear_paths'},'seconds',round(perf_counter()-t0,1),flush=True)
        if W:
            dest.write_text(json.dumps(dict(gain=True,rank=len(W),witness=[[str(w),*X] for w,*X in W],out=out),indent=2));return
    dest.write_text(json.dumps(dict(gain=False,out=out),indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]),int(__import__('sys').argv[2]))
