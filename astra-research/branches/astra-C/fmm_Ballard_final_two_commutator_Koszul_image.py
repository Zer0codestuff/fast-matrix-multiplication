"""Rank 11 auxiliary flattening forces a common wedge-image subspace for rank8."""
from pathlib import Path
src=Path('fmm_Ballard_final_three_commutator_Koszul.py').read_text();exec(src[:src.index('O=[]')])
from sympy import Matrix
from itertools import product,combinations
def wedge_template(k):
 d=4;Q=list(combinations(range(d),3));out=[]
 for j,l in combinations(range(d),2):
    A=Matrix.zeros(4*k,4*k)
    for i in range(d):
       if i in (j,l):continue
       r=Q.index(tuple(sorted((i,j,l))));s=(-1)**(int(i>j)+int(i>l))
       for t in range(k):A[r*k+t,i*k+t]=s
    out.append(A)
 return out
def spaces(F,k):
    n=F.rows
    A=Matrix.hstack(*F.T.nullspace()).T
    E=Matrix.vstack(*(A*W for W in wedge_template(k)))
    return E.nullspace()
def native(n,vals):
 A,B,C1=vals
 M=[B*Matrix.diag(*list(v*A))*C1.T for v in J]
 L=M[0]
 if L.det()==0:return
 R=[s*L.inv() for s in M[1:]]
 F=Matrix.zeros(4*n,4*n)
 for i,j in combinations(range(4),2):
   C=R[i]*R[j]-R[j]*R[i]
   for z in range(4):
    if z in (i,j):continue
    u=list(combinations(range(4),3)).index(tuple(sorted((i,j,z))))
    F[u*n:(u+1)*n,z*n:(z+1)*n]=(-1)**(int(i>z)+int(j>z))*C
 return F
O=[]
for ix,ids in S.items():
 for m in range(3):
    A,B,C1=make_terms(ids,m,None)
    if min(B.rows,C1.rows)!=6:continue
    n=6
    M=[B*Matrix.diag(*list(A[k,:]))*C1.T for k in range(A.rows)]
    MM=np.asarray([Q.tolist() for Q in M],dtype=np.int64)
    found=0
    for st in range(160):
       JJ=np.eye(A.rows,dtype=np.int64)[:5,:] if st==0 else np.asarray([[rng.randrange(-2,3) for _ in range(A.rows)] for _ in range(5)])
       T=np.einsum('pi,ijk->pjk',JJ,MM);den=rank(T[0],True)
       if den is None:continue
       L=comp([(A0@den)%p for A0 in T[1:]])
       rk=rank(L)
       if rk not in (9,10):continue
       J=[Matrix([v]) for v in JJ.tolist()]
       F=native(6,(A,B,C1));assert F.rank()==rk
       found+=1
       W=spaces(F,6)
       # Identify the dual of Lambda^1 with Lambda^3 by volume; input dual basis e_i^* maps to (-1)^i e_complement.
       H=Matrix.zeros(24)
       I=list(combinations(range(4),3))
       for i in range(4):
          r=I.index(tuple(x for x in range(4) if x!=i))
          H[r*6:(r+1)*6,i*6:(i+1)*6]=(-1)**i*Matrix.eye(6)
       V=spaces(H*F.T,6)
       z=dict(case=int(ix),ids=ids,mode=m,first=JJ.tolist(),comm_rank=rk,possible=[len(W),len(V)],dimension_closed=max(len(W),len(V))<2)
       print(z,flush=True);O.append(z)
       if found>=3 or z['dimension_closed']:break
    print(ix,m,'rank11 tested',found,flush=True)
 Path('C-FMM-389-Ballard-final-two-Koszul-image.json').write_text(json.dumps(O,indent=2))
