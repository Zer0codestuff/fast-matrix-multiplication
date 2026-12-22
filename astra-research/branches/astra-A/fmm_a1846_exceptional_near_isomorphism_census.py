"""Find an exact signed-coordinate equivalence of all six exceptional tensors."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def labels(T,d,c):
 O=[[[]for _ in range(k)]for k in d]
 for X,q in T.items():
    for h in range(3):O[h][X[h]].append((abs(q),tuple(c[j][X[j]]for j in range(3)if j!=h)))
 return [[(c[h][i],tuple(sorted(V)))for i,V in enumerate(W)]for h,W in enumerate(O)]
def refinement(S,T,d):
 C=[[h]*n for h,n in enumerate(d)];D=[U.copy()for U in C]
 for _ in range(5):
    A=labels(S,d,C);B=labels(T,d,D);K={R:j for j,R in enumerate(sorted(set(sum(A+B,[]))))}
    C=[[K[q]for q in W]for W in A];D=[[K[q]for q in W]for W in B]
 return C,D
def signs(S,T,P,d):
 A={}
 for X,z in S.items():
    Y=tuple(P[h][X[h]]for h in range(3));w=T[Y]
    if abs(z)!=abs(w):return
    s=sum(1<<(sum(d[:h])+Y[h])for h in range(3))
    r=int(z!=w)
    while s:
       k=s.bit_length()-1
       if k not in A:A[k]=(s,r);break
       t,u=A[k];s^=t;r^=u
    if not s and r:return
 val={}
 for k,(s,r)in sorted(A.items()):
    val[k]=r^sum(v for j,v in val.items()if (s>>j)&1)%2
 return [[1-2*val.get(sum(d[:h])+i,0)for i in range(d[h])]for h in range(3)]
def iso(S,T,d):
 A,B=refinement(S,T,d);L=[]
 for h in range(3):
    K=[]
    for p in it.permutations(range(d[h])):
       if all(A[h][i]==B[h][j]for i,j in enumerate(p)):K.append(p)
    L.append(K)
 for P in it.product(*L):
    if any(tuple(P[h][X[h]]for h in range(3))not in T for X in S):continue
    V=signs(S,T,P,d)
    if V:return dict(permutations=P,signs=V)
 return None
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[];V=[]
 for A in E:
    U,W=get(A,S);T,d=compact(tensor([x for x in U+W if all(x)]));V.append(T)
 for i,A in enumerate(E):
    O=[]
    for j in (0,3):
       r=iso(V[i],V[j],(7,6,4))
       if r:O.append(dict(target=E[j]['exterior'],**r))
    print(A['exterior'],O,flush=True)
    R.append(dict(E=A['exterior'],equiv=O))
 with Path('FMM-A1846-exceptional-near-isomorphism-census-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
