"""Find maximum mutually clean independent rank-one contractions on the remaining new cores."""
import itertools as it,json,collections as co
from pathlib import Path
import sympy as sp
from fmm_a1360_rectangular_native_scalar_splits import contractions
from fmm_a1334_independent_spectral_pin_replay import readtensor
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fractions import Fraction as Q
def dot(x,y):return sum(Q(z)*Q(y.get(i,0))for i,z in x.items())
def outer(u,v,n):return {i*n+j:Q(a)*Q(b)for i,a in u.items()for j,b in v.items()}
def exact_catalogue(T,d):
    L=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        W=[]
        for A in contractions(T,d,h,kmax=4):
            q=outer(A[a],A[b],d[b])
            W.append((h,A,q))
        L+=W
    return L

def search(L,d):
    N=len(L);M=[]
    for i,(h,A,U)in enumerate(L):
        D=set()
        for j,(g,B,V)in enumerate(L):
            if i>=j or h==g:continue
            if dot(A[h],B[h])or dot(B[g],A[g]):D.add(j)
        M.append(D)
    P0=[{}for _ in range(3)];best=[];C=0
    def go(I,Q,P):
        nonlocal best,C
        C+=1
        if C>180000:return
        if len(I)>len(best):best=I.copy()
        if len(I)+len(Q)<=len(best):return
        for s,j in enumerate(Q):
            if len(I)+len(Q)-s<=len(best):break
            h,A,V=L[j]
            if not residue(V,P[h]):continue
            p=list(P);p[h]=pivots([*p[h].values(),V])
            go(I+[j],[k for k in Q[s+1:]if k not in M[j]],p)
    go([],list(range(N)),P0)
    return best,C

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text());R=[]
 for A in H:
    if A['idx']==0:continue
    T=readtensor(A['residual']);D=A['shape'];V=exact_catalogue(T,D)
    L,C=search(V,D)
    P=[{h:{i:str(z)for i,z in W.items()}for h,W in V[j][1].items()}for j in L]
    print(A['idx'],D,'rankone contractions discovered',len(V),'clean lower count',len(L),'states',C,flush=True)
    R.append(dict(idx=A['idx'],shape=D,candidates=len(V),states=C,clean=[dict(contraction=V[j][0],vectors=W)for j,W in zip(L,P)]))
 with Path('FMM-A1413-clean-slice-catalogue-new-cores-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
