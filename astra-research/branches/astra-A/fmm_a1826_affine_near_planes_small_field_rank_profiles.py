"""Small-field characteristics on all points of the exact affine planes."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1825_near_affine_plane_rank_nine_orbit import absc
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1789_binary_paired_quotient_planes import bits,dyad,add,drop
def bit(S):
 return {i:Q(v)for i,v in enumerate(S)if v}
def project(Z,h):
 t,q=(h+1)%3,(h+2)%3
 P=marginal_pivots(Z);K=[dict(zip(U,range(len(U))))for U in P]
 R=co.defaultdict(dict)
 for X,v in Z.items():
    if all(X[d]in K[d]for d in range(3)):R[K[h][X[h]]][K[t][X[t]]*len(P[q])+K[q][X[q]]]=v
 return list(R.values()),len(P[t]),len(P[q])
def calc(A,n,d):
 E={}
 for X in A:add(E,bits(X))
 r=len(E)
 V=co.defaultdict(list)
 for a,b in it.product(range(1,1<<n),range(1,1<<d)):
    x=dyad(a,b,d);V[drop(E,x)].append(x)
 Z=V[0];stats=co.Counter();cand=[]
 def rank(C):
    R={}
    for x in C:add(R,x)
    return len(R)
 if r==8:
    if rank(Z)==8:cand.append((0,0))
    for k,Y in V.items():
       if not k:continue
       if len(Z)+len(Y)<9:continue
       stats['enough']+=1
       if rank(Z+Y)>=9:cand.append((k,))
 if r==7:
    L=sorted(k for k in V if k)
    for k in L:
       if len(Z)+len(V[k])>=8 and rank(Z+V[k])>=8:cand.append((k,))
    for a,b in it.combinations(L,2):
       c=a^b
       if c in V and c<b:continue
       K=Z+V[a]+V[b]+V.get(c,[])
       if len(K)<9:continue
       stats['enough']+=1
       if rank(K)>=9:cand.append((a,b,c))
 return dict(slice_rank=r,zero=len(Z),cosets=len(V)-1,max_occupancy=max(map(len,V.values())),tally=stats,win=len(cand),examples=cand[:5])
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for X in E:
    I=X['near'];axis=X['axes'];aa,b=[decode(X[x])for x in ('a','near_b')]
    P=list(pivots(S[i][axis[2]]for i in I).values())
    F=[[S[i][h]for h in axis]for i in I];O=[]
    for u,v in it.product(range(2),repeat=2):
       z=absc(X,u,v);W={}
       for j,q in enumerate(z):m.add(W,P[j],Q(q))
       H=[*F,[aa,b,W]]
       Y,n,d=project(tensor(H),0)
       r=calc(Y,n,d)
       print(X['exterior'],z,r,flush=True)
       O.append(dict(parameters=[u,v],v=list(z),**r))
    R.append(dict(E=X['exterior'],cases=O))
 with Path('FMM-A1826-affine-near-planes-small-field-rank-profiles-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
