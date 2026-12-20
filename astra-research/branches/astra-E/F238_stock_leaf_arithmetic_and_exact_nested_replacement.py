"""Matched real signed circuit replay and product-leaf replacement for the (2,8,5)/63 stock scheme."""
from itertools import product
from pathlib import Path
import json,time,sys,subprocess
from F208_local_GL2_arithmetic_deformations import get
from F206_rational_pencil_arithmetic_optimizer import arith
from F211_verify_stochastic_signed_cse import run as compiler
from F219_replay_entire_rank63_arithmetic_circuit import apply
from F04_materialize_grouped_outer import from_file,put
from compose_E20_exact_rectangular import kron
from F169_r45_nested_arithmetic_ledger import base_cost
from F175_r45_independent_receiver_atlas import p

def run(cap):
   F=['2x8x5_m63_Q_F135-KauersWood63.txt.gz','2x8x5_m63_Q_F234-global-arith-268-1.txt.gz']
   Z=[];tt=time.perf_counter()
   for f in F:
      q,T=get(f);A,B,C=zip(*T,strict=True);ad,s,O=arith(A,B,C);tape=[];S=(q[0]*q[1],q[1]*q[2],len(T))
      for U,n in zip(O,S,strict=True):
         assert all(abs(w)in (1,2)for Q in U for j,w in Q)
         W=sorted({j for Q in U for j,w in Q if abs(w)==2});D={j:n+i for i,j in enumerate(W)}
         V=[[(i if abs(w)==1 else D[i],int(w>0)-int(w<0))for i,w in Q]for Q in U]
         H=compiler(V,n+len(W),cap);H.update(transposed=False,direction_verified_adds=H['verified_adds'],doubled_inputs=W,physical_inputs=n)
         tape.append(H)
      def call(t,v):
         return apply(t,v+[v[j]+v[j]for j in t['doubled_inputs']])
      K=0
      for i,j in product(range(S[0]),range(S[1])):
         x=call(tape[0],[int(k==i)for k in range(S[0])]);y=call(tape[1],[int(k==j)for k in range(S[1])])
         o=call(tape[2],[a*b for a,b in zip(x,y,strict=True)]);want=[0]*(q[0]*q[2])
         a,b=divmod(i,q[1]);c,d=divmod(j,q[2])
         if b==c:want[d*q[0]+a]=1
         assert o==want
         K+=len(o)
      v=[x['verified_adds']+len(x['doubled_inputs'])for x in tape]
      Z.append(dict(source=f,shape=q,products=len(T),signed_adds=sum(v),per_leg=v,scalings=0,all_integer_brent=K,tape=tape))
      print(f,v,sum(v),'coefficients',K,flush=True)
   X=from_file(p/'3x3x6_m40_Q_F135-Smirnov40.txt.gz',(3,3,6));Y=from_file(p/F[1],(2,8,5));u,R=kron(X,Y);assert u==(6,24,30)and len(R)==2520
   file=p/'6x24x30_m2520_Q_F238-recompiled-r40x63.txt.gz';h=put(file,u,2520,iter(R))
   q=json.loads(subprocess.check_output([p/'verify_original',file],text=True));assert q['rank']==2520 and q['violations']==0
   old_nested=base_cost(F[0],(2,8,5),{})
   ledger=json.loads((p/'F169-R45-NESTED-ARITHMETIC-LEDGER.json').read_text())
   # Old aggregate count used independent basic maps in the single (6,24,30) stage
   # (40 copies). Reprice both witnesses at the stricter, matched tape counts.
   old=985206
   nested=[old-40*old_nested['adds']+40*z['signed_adds'] for z in Z]
   S0=dict(operations=Z,nested_replacement=dict(shape=u,rank=2520,leaf_archive=file.name,raw_sha=h,full_verifier=q,
         stock_elementary_basic_ledger=old_nested,total_top_rank=44890,nonunit_scaling_at_larger_unchanged_interfaces=331166,
         before_matched_total_adds=nested[0],after_matched_total_adds=nested[1],copies=40,matched_delta=nested[0]-nested[1],
         note='Exact compositional replacement of the one 2520-product leaf; original full flattened F163 archive unchanged. All other nested boundary ledgers are identical.'),
         scope='Identical finite signed-CSE seeds per child map, explicit doublings are one addition each. Runs on all 6400 scalar coefficients of each stock leaf and full exact Brent check of enlarged 6×24×30 leaf; operation budgets not optimality claims.',seconds=time.perf_counter()-tt)
   (p/'F238-STOCK-LEAF-EXACT-ARITHMETIC-AND-NESTED-REPLACEMENT.json').write_text(json.dumps(S0,indent=2)+chr(10));print(S0['nested_replacement'],flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 3000)
