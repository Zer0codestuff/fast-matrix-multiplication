"""Simultaneous rational-family contact and rank-loss scout."""
from itertools import product,combinations
from fractions import Fraction as Q
from pathlib import Path
from collections import defaultdict, Counter
import math,json
import numpy as np
from sympy import Matrix
from flint import nmod_mat
from packet_313_rational_nonflip_families import write_germ,candidate,expand,X,sha,score,canonical,physical
from packet_18_multimode_pivot_beam import nparen,START as T

def pencil(G):
    out={}
    a=G['special'][-1] if G['special'] else 0
    for j,k in G['affected']:
        x,y,z=(expand(G[s][j][k],k) for s in ('A','G','H'))
        if any(z):y=[a*v+w for v,w in zip(x,z)]
        out[j,k]=(x,y)
    return out

def exact_intersections(G):
    proj=[pencil(g) for g in G];out=[]
    for i,j in combinations(range(len(G)),2):
        for (u,k),(x,y) in proj[i].items():
            for (v,l),(a,b) in proj[j].items():
                if k!=l:continue
                N=Matrix([x,y,a,b]).T.nullspace()
                if not N:continue
                cand=[]
                if len(N)==1:
                    a0,b0,c0,d0=map(Q,N[0])
                    if a0 and c0:cand.append((b0/a0,d0/c0))
                else: # finitely sample the overlap of two projective pencils
                    a0,b0=a,b
                    for t in (Q(-3),Q(-1,3),Q(-1),Q(1,3),Q(1),Q(3)):
                        z=nparen(a0,b0,[u+t*v for u,v in zip(x,y)])
                        if z:cand.append((t,z))
                for t,s in cand:
                    u0=candidate(G[i],t);u1=candidate(G[j],s)
                    if u0 is None or u1 is None:continue
                    Z=list(T)
                    for q in G[i]['affected']:Z[q[0]]=u0[q[0]]
                    for q in G[j]['affected']:Z[q[0]]=u1[q[0]]
                    a=score(canonical(Z))
                    if a[-1] or a[:3]>score(T)[:3]:continue
                    out.append(dict(first=i,second=j,axes=k,pair=[G[0]['ids'][u],G[0]['ids'][v]],params=[str(t),str(s)],score=a))
    return out

p=65521
def fm(M):return nmod_mat(M.shape[0],M.shape[1],M.astype(np.int64).ravel().tolist(),p)
def arr(A):return np.array([[int(A[i,j]) for j in range(A.ncols())] for i in range(A.nrows())],dtype=np.int64)
def piv(A,r):return [next(i for i in range(A.ncols()) if int(A[j,i])) for j in range(r)]
def f(q):return q.numerator*pow(q.denominator,-1,p)%p

def pair_poly(G,j,k,l):
    P=[]
    alpha=G['special'][-1] if G['special'] else 0
    for ax in (k,l):
        U=expand(G['A'][j][ax],ax)
        V=expand(G['G'][j][ax],ax)
        W=expand(G['H'][j][ax],ax)
        if any(W):V=[alpha*u+w for u,w in zip(U,W)]
        P.append((np.array(U,dtype=np.int64),np.array(V,dtype=np.int64)))
    (u,v),(x,y)=P
    return np.array([np.outer(u,x).ravel(),(np.outer(u,y)+np.outer(v,x)).ravel(),np.outer(v,y).ravel()],dtype=np.int64)

def rank_scout(G,mode,seeds):
    k,l=(mode+1)%3,(mode+2)%3
    x={}
    for i,g in enumerate(G):
        for j,a in g['affected']:
            if a in (k,l):x[g['ids'][j]]=i,j
    qidx=tuple(sorted(x))
    F=np.array([np.outer(X.A[k][j],X.A[l][j]).ravel() for j in range(len(X.T)) if j not in x],dtype=np.int64)%p
    C=np.concatenate([pair_poly(G[x[t][0]],x[t][1],k,l) for t in qidx],axis=0)%p
    H,r=fm(F).rref();assert r==len(F)
    K=piv(H,r);U=arr(H)[:r]
    Z=(C-C[:,K]@U)%p
    _,rank=fm(Z).rref()
    H,r=fm(Z).rref();J=piv(H,r)
    Z=Z[:,J].reshape(-1,3,rank)
    funcs=np.array([x[t][0] for t in qidx])
    wins=[]
    for t in product(seeds,repeat=len(G)):
        if any(g['special'] and t0==-Q(1,g['special'][-1]) for g,t0 in zip(G,t)):continue
        w=np.array([f(t0) for t0 in t],dtype=np.int64)[funcs]
        Y=(Z[:,0]+w[:,None]*Z[:,1]+(w*w%p)[:,None]*Z[:,2])%p
        if fm(Y).rank()<len(x):
            wins.append([str(s) for s in t])
    return dict(axis=mode,changed_columns=len(x),quotient_coefficient_span=rank,scanned=len(seeds)**len(G),modular_rankloss=wins)
if __name__=='__main__':
    G=write_germ();Q0=exact_intersections(G)
    print('joint contacts',Q0,flush=True)
    seeds=sorted({Q(i,j) for i in range(-5,6) for j in (1,3,9)})
    O=[]
    for ax in range(3):
        q=rank_scout(G,ax,seeds);print(q,flush=True);O.append(q)
        Path('packet_313_nonflip_joint_result.json').write_text(json.dumps(dict(sha=sha,exact_contacts=Q0,rank_scout=O),indent=2)+'\n')
