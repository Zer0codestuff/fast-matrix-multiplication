"""Independent exact oriented-arc proof of selected-triangle bulk replacement."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import json
from audit_E40_post_cubic_local_edge_palette import add,mul,subst,pairmaps,tag,pair_rank
E=Path('../astra-E')

def v(*x):return {x:F(1)}
def ent(a,c,i,j):
 if a==0:return mul(v('A',c//2,i,j),-1 if c%2 else 1)
 if a==2:return mul(v('C',c//2,i,j),-1 if c%2 else 1)
 U,W=v('U',i),v('V',j);X,Y=v('X',i),v('Y',j)
 return (mul(add(U,W),-1),add(v('B',1,i,j),X,Y),add(v('B',0,i,j),U,W),mul(add(X,Y),-1))[c]
def factor(t,a):
 k,V,s=t
 if k=='cube':
    i,j,l=V;Q=add(ent(a,3*s,i,j),ent(a,3*s,j,l),ent(a,3*s,l,i))
 else:
    assert k=='tri'
    i,j,l=V[(-a)%3:]+V[:(-a)%3]
    Q=add(ent(a,2-s,j,l),ent(a,1+s,l,i),mul(ent(a,3*s,i,j),-1))
 return mul(Q,-1 if a==2 and s else 1)
def expand(T):
 R=defaultdict(F)
 for A,B,C in T:
    for x,y,z in product(A,B,C):R[x,y,z]+=A[x]*B[y]*C[z]
 return {k:x for k,x in R.items() if x}
def AF(i,j):return add(v('A',0,i,j),v('A',1,i,j))
def BF(z,i,j):return v('B',z,i,j)
def CF(z,i,j):return v('C',z,i,j)

def rhs(V):
 S=[]
 for m in range(3):
    i,j,k=V[m:]+V[:m]
    a=AF(i,j);b0=BF(0,j,k);b1=BF(1,j,k);c0=CF(0,k,i);c1=CF(1,k,i)
    S += [(a,b0,c0),(a,mul(b1,-1),c1)]
    Z=add(BF(0,i,j),v('X',j),mul(v('U',j),-1),v('Y',k),mul(v('V',k),-1))
    S += [(a,add(Z,b1),CF(0,i,j)),(a,add(Z,mul(b0,-1)),CF(1,i,j)),
          (a,add(v('Y',i),mul(v('V',i),-1)),add(c0,c1)),
          (AF(j,k),add(BF(1,i,j),v('X',i),mul(v('U',i),-1)),add(CF(0,i,j),CF(1,i,j))),
          (AF(k,i),add(BF(0,i,j),BF(1,i,j)),CF(0,i,j))]
 return S

def run():
 J=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text());data=[]
 for W in J:
   V=tuple(W['orientation'])
   R={tag(t):F(c)for t,c in W['terms']if t[0]!='edge'}
   p=('cube',V,1)
   T={t:[factor(t,a)for a in range(3)]for t in R}
   # Full BC relation includes edge terms, but these only update edges.
   # The pure factors' update is obtained by restricting the same recorded pivot ratios.
   assert R[p]
   subst(T,[(p,R)],0)
   Q=list(T);n,N=pair_rank(pairmaps(T,0,2,Q));assert n==6 and len(N)==1
   U={Q[j]:v for j,v in N[0].items()};p0=('cube',V,0);assert U[p0]
   subst(T,[(p0,U)],1);assert all(k[0]=='tri'for k in T)
   L0=expand(T.values());R0=expand(rhs(V))
   assert L0==R0,(V,L0.keys()^R0.keys(),[(k,L0[k],R0[k])for k in L0.keys()&R0.keys()if L0[k]!=R0[k]][:20])
   data.append(dict(orientation=V,after_first_A_cube_pivot=len(Q),after_B_cube_pivot=len(T),exact_cyclic_coefficients=len(L0),A_pivot=p,B_pivot=p0,second_pair=[(t,str(v/U[p0]))for t,v in U.items()]))
 Path('audit_B_selected_bulk_cyclic_result.json').write_text(json.dumps(data,indent=2)+'\n');print(data,flush=True)
if __name__=='__main__':run()
