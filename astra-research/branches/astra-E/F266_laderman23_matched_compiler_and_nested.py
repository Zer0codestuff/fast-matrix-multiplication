"""Full integer circuit replay of original/deformed 23-product cube and local nested replacement."""
from itertools import product,permutations
from collections import Counter
import json,time,sys,subprocess
from fractions import Fraction
from F258_stock_arithmetic_exact_beam import get
from F211_verify_stochastic_signed_cse import run as compiler,trans
from F219_replay_entire_rank63_arithmetic_circuit import apply
from F206_rational_pencil_arithmetic_optimizer import arith
from F135_materialize_r45_fixture_leaves import grouped,db,stockflat
from compose_E20_exact_rectangular import pack,permute
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p

def adjoint(T,values):
  f=[None]*(T['source_inputs']+len(T['helpers']));G=[None]*len(T['final']);ops=0
  def add(A,i,a):
     nonlocal ops
     if A[i]is not None:A[i]+=a;ops+=1
     else:A[i]=a
  for x,(i,w) in zip(values,T['aliases'],strict=True):add(G,i,x*w)
  for v,R in zip(G,T['final'],strict=True):
     for i,w in R:add(f,i,v*w)
  for i,(a,b,w) in reversed(list(enumerate(T['helpers'],T['source_inputs']))):
     assert f[i]is not None
     add(f,a,f[i]);add(f,b,w*f[i])
  assert all(x is not None for x in f)and ops==T['direction_verified_adds']
  return f[:T['source_inputs']]
def run(cap):
   tt=time.perf_counter();source='3x3x3_m23_Q_F135-Laderman23.txt.gz';files=[source]
   Q=json.loads((p/(sys.argv[2]if len(sys.argv)>2 else 'F258-3x3x3_m23_Q_F135-Laderman23-BEAM.json')).read_text())
   files +=list(dict.fromkeys(r['archive']for U in Q['records']for r in U['best'] if r['cost'][0]<=(63 if len(sys.argv)>2 else 65)))
   for j,id in enumerate(z['file']for z in db.values()if z['rank']==23 and z['format']==[3,3,3]and z.get('multiplications') and 'laderman'in z['file']):
      a=stockflat(id,f'F266-comparator-{j}');files.append(a['leaf'])
   R=[];seen=set();V0={}
   for fn in files:
      q,T=get(fn);assert q==(3,3,3)and len(T)==23
      q,P=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in S))for S in T])
      for perm in permutations(range(3)):
         q,Z=permute((q,P),perm);assert q==(3,3,3)
         W=[[ [Fraction(0)]*9 for j in range(3)] for i in Z]
         for G,(w,S)in zip(W,Z,strict=True):
            for j,L in enumerate(S):
               for k,v in L:G[j][k]=v*w if j==0 else v
         A,B,C=zip(*W,strict=True);ad,s,O=arith(A,B,C)
         if any(s):continue
         ref=tuple(tuple(tuple((i,int(w))for i,w in L)for L in M)for M in O)
         if ref in V0:
            D=V0[ref];rec=dict(D,source=fn,orient=perm);R.append(rec);continue
         tape=[]
         for U,n in zip(O,[9,9,23],strict=True):
            X=compiler(U,n,cap);Z=compiler(trans(U,n),len(U),cap)
            X.update(transposed=False,direction_verified_adds=X['verified_adds'])
            Z.update(transposed=True,direction_verified_adds=Z['verified_adds']+n-len(U))
            tape.append(min([X,Z],key=lambda t:t['direction_verified_adds']))
         vals=[x['direction_verified_adds']for x in tape]
         def do(t,v):return adjoint(t,v)if t['transposed']else apply(t,v)
         K=0
         for i,j in product(range(9),repeat=2):
            x=do(tape[0],[int(k==i)for k in range(9)])
            y=do(tape[1],[int(k==j)for k in range(9)])
            o=do(tape[2],[a*b for a,b in zip(x,y,strict=True)])
            a,b=divmod(i,3);c,d=divmod(j,3);want=[0]*9
            if b==c:want[d*3+a]=1
            assert o==want
            K+=len(o)
         D=dict(signed_adds=sum(vals),per_leg=vals,nonunit_scales=0,all_integer_brent=K,tape=tape);V0[ref]=D
         R.append(dict(D,source=fn,orient=perm))
      U0=[r for r in R if r['source']==fn]
      print(fn,'best',(min(u['signed_adds']for u in U0)if U0 else None),time.perf_counter()-tt,flush=True)
   orig=min((r for r in R if r['source']==source),key=lambda x:x['signed_adds'])
   best=min((r for r in R if '_F258' in r['source']),key=lambda x:x['signed_adds'])
   public=min((r for r in R if 'comparator' in r['source'] or r['source']==source),key=lambda x:x['signed_adds'])
   data=dict(original=orig,deformed=best,public_baseline=public,explicit_ledger_pending=True,source_data=[{a:b for a,b in U.items()if a!='tape'}for U in R],scope='Identical seeds and direct/transpose choices on same original Laderman and every exact considered shear, six orientations each. Public reference limited to catalogued readable Laderman families; no global arithmetic optimality.')
   (p/('F271-LADERMAN23-EXACT-ADJOINT.json' if len(sys.argv)>2 else 'F266-LADERMAN23-EXACT-ADJOINT-AND-NESTED.json')).write_text(json.dumps(data,indent=2)+'\n')
   print('FINAL',[(a['source'],a['orient'],a['signed_adds'])for a in [orig,public,best]],time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 3000)
