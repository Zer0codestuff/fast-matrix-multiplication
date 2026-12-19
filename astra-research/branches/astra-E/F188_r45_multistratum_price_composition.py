"""Price independent exact transfer charts in distinct C strata that share their A."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,time
from F123_r45_exact_singleton_atlas import spaces
from F120_exact_singleton_kill_cover import matrix
from F40_cross_group_rank_substitution import cols,rows,sha,replay
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F175_r45_independent_receiver_atlas import p
from F98_exceptional_receiver_cancel import E
from F149_shared_half_independent_receivers import kron

def run():
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source']
 S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T)
 G=X['group_tags'];sz=tuple(map(len,G));d=Q[2];W=[next(w for w in A[0].entries()if w)for A in T];UA=C([[T[g[0]][0].entries()[i]/W[g[0]]for g in G]for i in range(Q[0]*Q[1])])
 H0=json.loads((p/'F175-R45-INDEPENDENT-RECEIVER-ATLAS-r564.json').read_text());literal={}
 for z in H0['records']:literal[tuple(z['cut'])]=[('F175:'+str(i),tuple(q['after']))for i,q in enumerate(z['moves'])]
 S=[tuple(combinations(range(d),j))for j in range(1,d)];P=table();D=[];allcounts=Counter();t=time.perf_counter()
 sources=[('F145','12x96x82_m44753_Q_F145-multiple-nongauge-transfers'),('F163','12x96x82_m44890_Q_F163-r6-shared-half-transfer')]
 controls={}
 for name,stem in sources:
   z=json.loads((p/(stem+'-certificate.json')).read_text());B=C(z['outer_gauge'])if 'outer_gauge' in z else E(d);C0=B.inv();w0=z['outer_widths'][2];key=tuple(j for j,k in enumerate(w0)if k==max(w0))
   L={q:matrix(T,cols(B,q),rows(C0,q),G,W)for V in S for q in V};J={q:[('plain',tuple(x.rank()for x in V))]for q,V in L.items()};K=[C(g['new_high'])for g in z['group_instructions']];replay(UA,L[key],K);J[key].append((name,tuple(v.rank()for v in K)))
   if name=='F145':
      for q,U in literal.items():J[q].extend(U)
   print(name,'stencil',w0,'pinned cut',key,'width choices',sum(map(len,J.values())),flush=True)
   for a,b in [(6,24),(6,21),(6,18),(6,22),(6,23),(5,24),(5,22),(5,20),(4,24),(6,20)]:
    Pr=[0]+[P[tuple(sorted((a,b,c)))]for c in range(1,97)]+[10**9]*160
    for target in (67,72,74,78,79,80,81,82,83,84,86,88,89,92,94,96):
     best={'none':(10**9,None),'any':(10**9,None),'both':(10**9,None)}
     hc=[]
     for r in range(1,6):
      for s in range(r+1,7):
       A=[(q,h,k)for q in range(target//7+1)for h in range(1,(target-7*q)//r+1)for k in [(target-7*q-r*h)//s]if k>0 and 7*q+r*h+s*k==target]
       if A:hc.append((r,s,A))
     for r,s,A in hc:
      for u in S[r-1]:
       us=set(u)
       for v in S[s-1]:
        if not us.issubset(v):continue
        for n0,R in J[u]:
         for n1,S0 in J[v]:
          cat='none' if n0==n1=='plain' else ('any' if 'plain' in (n0,n1)else 'both')
          K=list(Counter(zip(sz,R,S0,strict=True)).items())
          for q,h,k in A:
             val=sum(m*Pr[q*x+h*y+k*z]for (x,y,z),m in K)
             if val<best[cat][0]:best[cat]=(val,dict(C_base=q,C_steps=[h,k],cuts=[u,v],profiles=[R,S0],labels=[n0,n1],leafs=[q*x+h*y+k*z for x,y,z in zip(sz,R,S0,strict=True)]))
          allcounts[cat]+=len(A)
     D.append(dict(shape=[2*a,4*b,target],A_width=a,B_width=b,physical_family=name,stored_gauge=sha(B),best_exact_pricing=best))
     if a==6 and b==24 and target in (78,82):print(name,a,b,target,[(s,z[0],z[1]['labels']if z[1] else None)for s,z in best.items()],flush=True)
   (p/'F188-R45-MULTISTRATUM-THREE-LEVEL-COMPOSITION.json').write_text(json.dumps(dict(records=D,combos=allcounts,seconds=time.perf_counter()-t,scope='Two distinct nested proper cuts with independent exact common-A transfers, positive steps and nonnegative low width, arbitrary three-level widths on two specified C charts. Rank catalogue pricing, where every transfer does conserve exact high tensor (F145/F163 or F175). No complete other-gauge comparator.'),indent=2)+chr(10))
if __name__=='__main__':run()
