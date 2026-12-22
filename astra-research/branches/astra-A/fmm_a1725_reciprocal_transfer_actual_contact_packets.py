"""Static exact marginal closures and physical contact graph on reciprocal seeds."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1724_six_parameter_shared_contact_family import make,eval
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,outer
from fmm_a1316_one_plus_marginal_closure_census import extend
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1245_portal_jet_rank_cleanup import tensor,pairtrim
def packet(S):
 G=[tuple([i])for i in range(len(S))];R=[]
 while True:
    P=[[list(pivots(S[i][h]for i in I).values())for h in range(3)]for I in G]
    B=[[extend({},[bit(z)for z in U])for U in W]for W in P]
    Q=[tuple(len(P[i][h])==len(B[i][h])for h in range(3))for i in range(len(G))]
    U=[set([i])for i in range(len(G))];edges=[]
    for i,j in it.combinations(range(len(G)),2):
     if U[i] is U[j]:continue
     for h in range(3):
       p,q=P[i][h],P[j][h]
       if Q[i][h]and Q[j][h]and len(extend(B[i][h],[bit(v)for v in q]))==len(p)+len(q):continue
       if len(pivots(p+q))==len(p)+len(q):continue
       C=U[i]|U[j]
       for k in C:U[k]=C
       edges.append([G[i],G[j],h]);break
    R.append(edges)
    if not edges:break
    G=sorted(tuple(sorted(i for j in I for i in G[j]))for I in {tuple(sorted(W))for W in U})
 return G,R
def orbits(S):
 F=co.defaultdict(list)
 for i,X in enumerate(S):
    for h,W in enumerate(X):F[h,m.ray(W)].append(i)
 return sorted([(h,I)for (h,k),I in F.items()if len(I)>1])
def main():
 B,H=make();C=tensor(B)
 J=set(i for g in H for i in g['I']);D=[]
 for t0 in ((1,1,1),(-2,-2,-2),(Q(1,2),1,-2),(2,2,2),(Q(1,3),Q(1,2),Q(2,3))):
    t=list(map(Q,t0));V=t+[1/s for s in t];S=eval(B,H,V);assert tensor(S)==C and m.brent(S)==36**3
    G,E=packet(S);print('parameters',[str(z)for z in V],'packets',dict(co.Counter(map(len,G))),
             'max',max(map(len,G)),'touches',sum(len(I)for I in G if set(I)&J),flush=True)
    N=[I for I in G if len(I)>4];print('large',N,flush=True)
    R=[]
    for h in range(3):
       u,v=(h+1)%3,(h+2)%3
       K=[outer(x,y)for I in G for x,y in it.product(pivots(S[i][u]for i in I).values(),pivots(S[i][v]for i in I).values())]
       R.append([len(K),len(pivots(K))])
    D.append(dict(t=list(map(str,V)),packet=G,actions=E,actual=orbits(S),grids=R))
    if t0==(1,1,1):m.dump_tape('FMM-A1725-six-reciprocal-contacts-t1-r153.json',S,dict(parameters=list(map(str,V))))
 with Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
