"""Look for paired (a,l) contact via exact width20 quotient-bank lifting."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,roots,wedge,diff,contact_parameters
from fmm_a1724_six_parameter_shared_contact_family import make,add
from fmm_a1714_targeted_shared_ray_quotient_rank19 import quot,groups
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1245_portal_jet_rank_cleanup import tensor,canon,shorten
from fmm_a1373_bridge_local_flip_beam import factor_key
def bank(S,h):
 g,k=(h+1)%3,(h+2)%3
 return [outer(X[g],X[k])for X in S]
def lift(S,h,v,l,M,E,T):
 a,b=(h+1)%3,(h+2)%3
 P=bank(S,h)
 R=[outer(U,l)for U in E]
 Z=coordinate_target(P+R,M)
 if Z is None:return
 U={}
 for i,c in Z.items():
    if i>=len(P):m.add(U,E[i-len(P)],c)
 if not U:raise RuntimeError('zero slice would contradict verified rank21')
 K=[None]*3;K[h]=v;K[a]=U;K[b]=l
 S0=[[X.copy()for X in X0]for X0 in S]
 for i,Q0 in enumerate(S0):
    if i in Z:m.add(Q0[h],v,Z[i])
 F=[*S0,K]
 assert len(F)==21 and tensor(F)==T
 return F
def candidates(S,h,i,j,v_target,P,E):
 # Following a shared held-axis flip, paired columns move linearly in the parameter.
 if m.ray(S[i][h])!=m.ray(S[j][h]):return []
 Q0=[D for k,D in enumerate(P)if k not in (i,j)]+E
 B=pivots(Q0+[v_target])
 c,d=flip(S[i],S[j],h,Q(0));e,f=flip(S[i],S[j],h,Q(1))
 G,H=bank([c,d],h);V,W=bank([e,f],h);U0,U1=residue(G,B),residue(H,B);L0,L1=residue(diff(V,G),B),residue(diff(W,H),B)
 P0=wedge(U0,U1);P1=add((wedge(U0,L1),1),(wedge(L0,U1),1));P2=wedge(L0,L1)
 Z=roots([(P0.get(k,0),P1.get(k,0),P2.get(k,0))for k in P0.keys()|P1.keys()|P2.keys()])
 return [Q(1),Q(-1),Q(2)] if Z is None else [x for x in Z if x]
def main():
 t0=time.monotonic();rr=random.Random(1761);B,H=make()
 files=['FMM-A1457-full-r153-core-variant-0.json','FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1538-inner-sequential-v2-3-r153.json','FMM-A1542-isolated-expansion-0-r153.json','FMM-A1467-exact-seed-1-line-0-endpoint-1-rank-153.json','FMM-A1469-boundary-seed-3-point-2-rank-153.json','FMM-A1469-boundary-seed-4-point-1-rank-153.json','FMM-A1490-common-wire-direct-c4-r153-0.json']
 O=[(f,read(f)[1][132:])for f in files];T=tensor(B[132:]);O=[(f,X)for f,X in O if tensor(X)==T]
 D=[]
 for g in H:
    h,a,b=g['axis'];V=g['V'];v=V[4][0][0];l=diff(V[0][2][0],V[2][2][0]);assert v and l
    pivot=min(v)
    M={};E=list(pivots(X[a]for X in O[0][1]).values())
    for X in O[0][1]:
        k=X[h].get(pivot,0)/v[pivot]
        if k:m.add(M,outer(X[a],X[b]),k)
    L=[outer(x,l)for x in E]
    seen=set();front=[];stats=co.Counter();hit=None
    def track(S,f,note):
       S=canon(S);U=factor_key(S)
       if U in seen:return
       seen.add(U)
       stats['candidates']+=1
       Y=lift(S,h,v,l,M,E,T)
       if Y is not None:
          A=[*B[:132],*Y];assert len(A)==153 and m.brent(A)==36**3
          dest=f'FMM-A1761-second-shared-contact-T21-chart{g["j"]}-r153.json'
          m.dump_tape(dest,A,dict(chart=g['j'],source=f,step=note))
          return dict(file=dest,source=f,steps=note)
       return None
    for f,X in O:
       S=shorten(quot(X,h,v));assert len(S)<=20
       z=track(S,f,[])
       if z:hit=z;break
       front.append((S,f,[]))
    for dep in range(3):
       if hit or time.monotonic()-t0>104:break
       tmp=[]
       for S,f,J in front:
          P=bank(S,h)
          for k,i,j in groups(S):
             if time.monotonic()-t0>104:break
             C1=candidates(S,k,i,j,M,P,L)if h==k else []
             C2=contact_parameters(S,k,i,j)
             stats['evaluated_pairs']+=1
             if C1:stats['target_roots']+=len(C1)
             Z=list(set(C1)|set(C2)|{Q(1),Q(-1)})
             for u in sorted(Z,key=lambda x:(-(x in C1),-len(C2.get(x,())),max(abs(x.numerator),x.denominator)))[:12]:
                W=[X for q,X in enumerate(S)if q not in (i,j)]+list(flip(S[i],S[j],k,u))
                W=[X for X in W if all(X)];push=[*J,[k,i,j,str(u)]]
                key=factor_key(canon(W));fresh=key not in seen;z=track(W,f,push)
                if z:hit=z;break
                if fresh:tmp.append((-sum(w[0]==h for w in groups(W)),len(W),-len(C2.get(u,())),W,f,push))
             if hit:break
          if hit:break
       tmp.sort(key=lambda t:t[:3]);front=[(W,f,J)for _,__,___,W,f,J in tmp[:4]]
    print('chart',g['j'],'second contact',hit,'stats',dict(stats),flush=True)
    D.append(dict(chart=g['j'],hit=hit,stats=stats))
    if time.monotonic()-t0>106:break
 with Path('FMM-A1761-second-shared-contact-rational-lift-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
