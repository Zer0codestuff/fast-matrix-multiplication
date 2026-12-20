"""Rank-63 exact tangent basis at a genuine c411 pair-splitting point."""
from collections import defaultdict,Counter
from itertools import product,permutations
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat,nmod_mat
from F243_pair_splitting_branch_arc_scout import prepare
from F193_nine_column_exact_tangent_lift import rational_lift
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F04_materialize_grouped_outer import put
from F68_block_channel_transfer_scout import check_q
from compose_E20_exact_rectangular import pack
from F176_full_tensor_nine_columns_cross_group import unpack
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def run(lift,arcs,s,pr):
 tt=time.perf_counter();J,q,T,D,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);A,B,C=D;n=len(T);N=len(JC);ds=sum(D);off=B+C
 A0=json.load(open(arcs));row=A0['records'][0];DD=fmpq_poly([fmpq(w)for w in row['denominator']]);P=[];t=fmpq(s);assert DD(t)
 for L in row['numerators']:
    Q=[fmpq(0)]*(max((i for i,w in L),default=-1)+1)
    for i,w in L:Q[i]=fmpq(w)
    P.append(fmpq_poly(Q)(t)/DD(t))
 L0=[(P[g*A:(g+1)*A],P[size+g*off:size+g*off+B],P[size+g*off+B:size+(g+1)*off])for g in range(n)]
 T0=[tuple(fmpq_mat(q[j],q[(j+1)%3],V0)for j,V0 in enumerate(U))for U in L0]
 assert check_q(q,T0)
 Q,Z=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U0)if w}for U0 in U))for U in L0]);assert check_q(Q,unpack(Q,Z))
 name='3x3x9_m63_Q_F274-c411-pair-split-t'+str(t).replace('/','-')+'.txt.gz'
 sha=put(p/name,Q,n,iter(Z));L0=[[U.entries()for U in R]for R in unpack(Q,Z)]
 T0=unpack(Q,Z);print('exact point',name,sha,time.perf_counter()-tt,flush=True)
 V,cert=rational_lift(q,T0,pr)
 mod=lambda w:rational_mod(w,pr)
 R=[[[(i,mod(w))for i,w in enumerate(W)if w]for W in U]for U in L0];O=[0,A,A+B]
 Z=[]
 for j,d0 in enumerate(q):
    for u,v in product(range(d0),repeat=2):
       h0={}
       for h,W in enumerate(R):
          k=(j-1)%3;q0=q[(j+1)%3]
          for a,x in W[j]:
             if a//q0==v:h0[ds*h+O[j]+u*q0+a%q0]=x
          for a,x in W[k]:
             if a%d0==u:h0[ds*h+O[k]+a//d0*d0+v]=-x
       Z.append(h0)
 for h,W in enumerate(R):
    for j in range(2):Z.append({**{ds*h+O[j]+a:x for a,x in W[j]},**{ds*h+O[2]+a:-x for a,x in W[2]}})
 G0=defaultdict(list);Sc=[]
 for i,U in enumerate(L0):
    a=next(w for w in U[0]if w);G0[tuple(w/a for w in U[0])].append(i);Sc.append(a)
 for L in G0.values():
    for i,j in permutations(L,2):
       k=mod(Sc[j]/Sc[i]);Z.append({**{i*ds+O[1]+a:k*w%pr for a,w in R[j][1]},**{j*ds+O[2]+a:(-w)%pr for a,w in R[i][2]}})
 dg=len(Z)
 Z.extend({i:mod(w)for i,w in U}for U in V)
 M=nmod_mat(N,len(Z),[U.get(i,0)%pr for i in range(N)for U in Z],pr);ix=pv(M);del M
 gv=sum(i<dg for i in ix);extra=[i-dg for i in ix if i>=dg]
 AF=nmod_mat(n*A,len(V),[Z[dg+j].get(g*ds+i,0)%pr for g in range(n)for i in range(A)for j in range(len(V))],pr)
 Afirst=AF.rank();Aexact=fmpq_mat(n*A,len(V))
 for j,U in enumerate(V):
    for i,w in U:
       g,k=divmod(i,ds)
       if k<A:Aexact[g*A+k,j]=fmpq(str(w))
 assert Aexact.rank()==Afirst
 print('tangent dimension',len(V),'actual gauge rank',gv,'extra',extra,'fixed-A tangent dim',len(V)-Afirst,flush=True)
 out=dict(source=J['source'],split_arc=arcs,parameter=str(t),point=name,point_SHA=sha,shape=q,exact_Brent=V and 6561,certificate=cert,tangent=[[(a,str(b))for a,b in v]for v in V],gauge_rank=gv,extra_ids=extra,fixed_A_tangent_dimension=len(V)-Afirst,seconds=time.perf_counter()-tt,scope='Exact rational tangent basis and differential subspace at one genuine split point. No smoothness assumption. Chosen gauge lower plus exact tangent basis.')
 (p/'F274-C411-SPLIT-T1-EXACT-TANGENT-GAUGES.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]))
