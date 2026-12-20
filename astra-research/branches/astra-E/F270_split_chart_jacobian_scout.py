"""Certified tangent dimension upper bounds at exact pair-splitting points."""
from collections import Counter,defaultdict
from itertools import product,permutations
from flint import fmpq,nmod_mat,fmpq_poly
from F243_pair_splitting_branch_arc_scout import prepare
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,rows0,cols0,pv
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def run(lift,arcs,menu):
 tt=time.perf_counter();J,q,T,D,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);A,B,C=D;n=len(T);N=len(JC);ds=sum(D);off=B+C;pr=65521
 A0=json.load(open(arcs));Z=[]
 md=lambda w:rational_mod(w,pr)
 for row in A0['records']:
    DD=fmpq_poly([fmpq(w)for w in row['denominator']]);P=[]
    for L in row['numerators']:
       Q=[fmpq(0)]*(max((i for i,w in L),default=-1)+1)
       for i,w in L:Q[i]=fmpq(w)
       P.append(fmpq_poly(Q))
    for t in menu:
       t=fmpq(t)
       if not DD(t):continue
       S=[w(t)/DD(t)for w in P];L0=[(S[g*A:(g+1)*A],S[size+g*off:size+g*off+B],S[size+g*off+B:size+(g+1)*off])for g in range(n)]
       L=[tuple([(j,md(w))for j,w in enumerate(Q)if w and md(w)]for Q in U)for U in L0]
       K=nmod_mat(V,N,pr)
       for g,(X,Y,Z0)in enumerate(L):
          for i,(Y0,Z1)in enumerate([(Y,Z0),(X,Z0),(X,Y)]):
             k=(0,A,A+B)[i]
             for (j,a),(l,b)in product(Y0,Z1):
                for h in range(D[i]):
                   s=[j,l];s.insert(i,h);u=(s[0]*B+s[1])*C+s[2]
                   K[u,g*ds+k+h]=a*b%pr
       r=K.rank();hist=[]
       for g in range(3):
          G0=Counter()
          for U in L0:
             a=next(w for w in U[g]if w);G0[tuple(w/a for w in U[g])]+=1
          hist.append(Counter(G0.values()))
       Z.append(dict(probe=row['probe'],parameter=str(t),mod_rank_lower=r,tangent_dimension_upper=N-r,proportionality_histograms=hist))
       print(Z[-1],time.perf_counter()-tt,flush=True)
    (p/'F270-C411-REGULAR-SPLIT-JACOBIAN-RANK.json').write_text(json.dumps(dict(records=Z,source=J['source'],prime=pr,scope='Evaluation exact at the pinned rational splitting arc, rank lower over Q proved by modular rank. No matching upper rank unless separate exact nullspace shows it.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3:]or ['1','2'])
