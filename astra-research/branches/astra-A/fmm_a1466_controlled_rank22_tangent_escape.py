"""Directed rank22 local escape: favor pulse directions outside the reversible flip tangents."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1371_realize_connected_contact_cascade import plus,flip
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1465_width21_nonnative_tangent_atlas import tangents

def pilot(U,P):
 S=[[{j:F[h][i]for j,i in enumerate(P[h])if i in F[h]}for h in range(3)]for F in U]
 n=len(S);dim=13;pr=1009;J=[];name={}
 for i,F in enumerate(S):
  for h in range(3):
   a,b=(h+1)%3,(h+2)%3
   Q0=[(13**(2-a)*j+13**(2-b)*k,(m.pm(u,pr)*m.pm(v,pr))%pr)for j,u in F[a].items()for k,v in F[b].items()]
   for j in range(13):
    if h<2 and j==min(F[h]):continue
    q=13**(2-h)*j;name[i,h,j]=len(J)
    J.append({q+t:v for t,v in Q0 if v})
 flips=[]
 for h in range(3):
  C=co.defaultdict(list)
  for i,F in enumerate(S):C[m.ray(F[h])].append(i)
  for G in C.values():
   for i,j in it.permutations(G,2):
    X0,Y0=flip(S[i],S[j],h,Q(0));X1,Y1=flip(S[i],S[j],h,Q(1));D={}
    for k,U,V in [(i,X0,X1),(j,Y0,Y1)]:
     a=[S[k][g][min(U[g])]/U[g][min(U[g])]for g in range(3)]
     RS=[]
     for g in range(3):
      W=V[g].copy();m.add(W,U[g],-1);RS.append({b:c*a[g]for b,c in W.items()})
     for g in (0,1):
      j0=min(S[k][g]);c=RS[g].get(j0,0)/S[k][g][j0]
      if c:m.add(RS[g],S[k][g],-c);m.add(RS[2],S[k][2],c)
     for g,V in enumerate(RS):
      for t,v in V.items():
       if v:D[name[k,g,t]]=v
    flips.append(D)
 F=len(dependencies(flips,pr)[0]);A,K=dependencies(J,pr)
 return len(K),F
def main():
 H,S0=read('FMM-A1457-full-r153-core-variant-0.json');T=S0[-21:];Y=tensor(T);P=marginal_pivots(Y)
 # Initial directions favor the seven-term gluing tail, but include internal/external bridges.
 G=[(h,i,j)for h in range(3)for i,j in it.permutations(range(21),2)if i<7 or j<7]
 r=random.Random(1466);r.shuffle(G);C=co.Counter();saved=[];tt=time.monotonic();seen=set()
 for h,i,j in G[:240]:
    if time.monotonic()-tt>85:break
    for a,b in [(Q(1),Q(1)),(Q(1),Q(-1))]:
        if time.monotonic()-tt>85:break
        try:V=plus(T[i],T[j],h,a,b)
        except AssertionError:continue
        S=[*(T[k]for k in range(21)if k not in (i,j)),*V]
        if len(set(factor_key(S)))!=len(S):continue
        key=factor_key(S)
        if key in seen:continue
        seen.add(key);assert tensor(S)==Y
        nul,f=pilot(S,P);C[nul,f]+=1
        if nul<=f:continue
        t=tangents(S)
        if not t['exact']['nonstructural']:continue
        L=dict(plus=[h,i,j,str(a),str(b)],tangent=t,formula=[[[[i,str(v)]for i,v in W.items()]for W in A]for A in S])
        saved.append(L)
        print('new nonstructural',L['plus'],t['exact'],flush=True)
        with Path(f'FMM-A1466-rank22-exact-tangent-seed-{len(saved)}.json').open('x')as file:json.dump(L,file,indent=2)
        if len(saved)>=4:break
    if len(saved)>=4:break
 print('tallies',C,'elapsed',round(time.monotonic()-tt,1),flush=True)
 with Path('FMM-A1466-controlled-rank22-tangent-escape-result.json').open('x')as file:json.dump(dict(tally=list(C.items()),saved=len(saved)),file,indent=2)
if __name__=='__main__':main()
