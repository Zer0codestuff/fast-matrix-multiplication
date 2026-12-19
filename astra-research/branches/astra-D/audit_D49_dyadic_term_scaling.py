"""Dyadic product scaling: preserve every full outer product; reduce matched explicit scalar map cost."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter,defaultdict
from audit_D48_stratum_outer_dag import compile
import json,time,sys

def run(goal):
 s='x'.join(map(str,goal));J=json.loads(Path(f'audit_D48_{s}_stratum_outer_dag_result.json').read_text())
 T=next(u for u in J['cases']if u['name']=='transvections');Z=T['strata'];k=len(next(x for x in Z if x['mode']==0)['rows'])
 rows0=[{j:{int(a):F(b)for a,b in u.items()}for j,u in enumerate(U['rows'])}for U in Z]
 P=[[[ ]for t in range(k)]for j in range(3)];C0=[]
 R=lambda e:F(2**e)if e>=0 else F(1,2**(-e))
 for u,(U,V) in enumerate(zip(Z,rows0,strict=True)):
    j=U['mode'];A=U['area'];C=[]
    if j<2:
       for t,S in V.items():
          for a,c in S.items():P[j][t].append((u,a,abs(c),A))
       C=defaultdict(Counter)
       for t,S in V.items():
          for i,c in S.items():C[i][abs(c)]+=1
    else:
       C=[set()for _ in range(k)]
       for a,S in V.items():
          for t,c in S.items():C[t].add(abs(c))
       for t,Ct in enumerate(C):
          if Ct:P[j][t].append((A,Ct))
    C0.append(C)
 def scalar_delta(t,j,old,new,apply=False):
    f=R(old);g=R(new)
    if f==g:return 0
    q=0
    if j<2:
       for u,a,c,A in P[j][t]:
          Q=C0[u][a];b=c*f;h=c*g
          assert Q[b]>0
          if b!=1 and Q[b]==1:q-=A
          if h!=1 and not Q[h]:q+=A
          if apply:Q[b]-=1;Q[h]+=1
    else:
       for A,S in P[j][t]:
         q+=A*((1/f in S)-(1/g in S))
    return q
 def test(exponents):
   A=[];s0=[]
   for u,(U,V)in enumerate(zip(Z,rows0,strict=True)):
      j=U['mode'];J0=[]
      for t,X in V.items():
         if j==2:Y={i:z*R(-sum(exponents[i]))for i,z in X.items()}
         else:Y={i:z*R(exponents[t][j])for i,z in X.items()}
         J0.append(Y)
      gg=compile(J0,U['inputs']);A.append((U['area']*gg['adds'],U['area']*gg['scalars']))
      s0.append(dict(mode=j,rectangle=U['rectangle'],area=U['area'],inputs=U['inputs'],rows=[{k:str(v)for k,v in x.items()}for x in J0],compiler=gg))
   return tuple(map(sum,zip(*A,strict=True))),s0
 E=[[0,0]for t in range(k)]
 X,_=test(E);assert X==(T['additions'],T['scalar_multiplies'])
 s0=X[1];t0=time.perf_counter();O=[]
 best=(sum(X),X,E.copy(),None)
 for l in range(30):
    changed=0
    for t,(a,b)in enumerate(E):
      A0={q:scalar_delta(t,0,a,q)for q in range(-6,7)};B0={q:scalar_delta(t,1,b,q)for q in range(-6,7)};C1={q:scalar_delta(t,2,-a-b,q)for q in range(-12,13)}
      u,v,w=min((A0[x]+B0[y]+C1[-x-y],x,y)for x in A0 for y in B0)
      if u>=0:continue
      assert u==scalar_delta(t,0,a,v,True)+scalar_delta(t,1,b,w,True)+scalar_delta(t,2,-a-b,-v-w)
      E[t]=[v,w];s0+=u;changed+=1
    if not changed:break
    S,Z1=test(E);assert S[1]==s0
    O.append(dict(round=l+1,changed_terms=changed,additions=S[0],scalars=S[1],exponents=[x[:]for x in E]))
    print(O[-1],time.perf_counter()-t0,flush=True)
    if sum(S)<best[0]:best=(sum(S),S,[x[:]for x in E],Z1)
 # Product scales +eA,+eB,−eA−eB multiply to one for every term.
 assert all(R(a)*R(b)*R(-a-b)==1 for a,b in best[2])
 P0=dict(shape=goal,post_D47_declared_counts=X,best=best[1],term_exponents_AB=best[2],rounds=O,strata=best[3],preserves_outer_identity_and_per_term_inner_shapes=True,scope='Matched outer-only exact compiler; scalar multiplications counted explicitly. Dyadic exponents each restricted [-6,6] on A/B.')
 Path(f'audit_D49_{s}_dyadic_term_scaling_result.json').write_text(json.dumps(P0,indent=2)+'\n')
 print('baseline',X,'best',best[1],flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))))
