"""Exact weighted linear CSE and adjoint on the same stock scalar scheme."""
from itertools import product
from fractions import Fraction
import json,time,sys,os
from F258_stock_arithmetic_exact_beam import get
from F211_verify_stochastic_signed_cse import run as compiler,trans
from F266_laderman23_matched_compiler_and_nested import adjoint
from F219_replay_entire_rank63_arithmetic_circuit import apply
from F206_rational_pencil_arithmetic_optimizer import arith
from F175_r45_independent_receiver_atlas import p

def compile_row(V,n,cap):
  atoms=sorted({(j,Fraction(str(abs(w))))for Q in V for j,w in Q})
  has={a:i for i,a in enumerate(atoms)}
  X=[[(has[(j,Fraction(str(abs(w))))],1 if w>0 else -1)for j,w in Q]for Q in V]
  Q=compiler(X,len(atoms),cap);adds=sum(w==2 for j,w in atoms);scale=sum(w not in (1,2)for j,w in atoms)
  assert len({j for j,w in atoms})==n
  return dict(tape=Q,atoms=[(i,str(w))for i,w in atoms],input=n,outputs=len(V),adds=Q['verified_adds']+adds,
     scales=scale,doublings=adds,transposed=False)
def run_row(T,v):
  A=[(j,Fraction(w))for j,w in T['atoms']];Q=T['tape'].copy()
  if not T['transposed']:
     Q.update(transposed=False,direction_verified_adds=Q['verified_adds'])
     return apply(Q,[v[j]*w for j,w in A])
  Q.update(transposed=True,direction_verified_adds=Q['verified_adds']+T['input']-len(A))
  W=adjoint(Q,v);Z=[None]*T['outputs']
  for (j,w),u in zip(A,W,strict=True):
     if Z[j] is None:Z[j]=u*w
     else:Z[j]+=u*w
  assert all(r is not None for r in Z)
  assert Q['direction_verified_adds']+len(A)-len(Z)+T['doublings']==T['adds']
  return Z

def run(cap,files):
  tt=time.perf_counter();R=[]
  for fn in files:
    d,T=get(fn);A,B,C=zip(*T,strict=True);ad,s,O=arith(A,B,C)
    M=[]
    for U,n in zip(O,[d[0]*d[1],d[1]*d[2],len(T)],strict=True):
        C0=compile_row(U,n,cap);C1=compile_row(trans(U,n),len(U),cap)
        C1.update(input=n,outputs=len(U),transposed=True,adds=C1['adds']+n-len(U))
        X=min([C0,C1],key=lambda t:(t['adds']+t['scales'],t['scales'],t['adds']))
        print(fn,[[(G['adds'],G['scales'])for G in [C0,C1]],X['transposed']],flush=True);M.append(X)
    u,v,w=d
    X=[run_row(M[0],[int(i==j)for i in range(u*v)])for j in range(u*v)]
    Y=[run_row(M[1],[int(i==j)for i in range(v*w)])for j in range(v*w)]
    checked=0
    for i,j in product(range(u*v),range(v*w)):
       G=run_row(M[2],[a*b for a,b in zip(X[i],Y[j],strict=True)]);goal=[0]*(u*w);a,b=divmod(i,v);c,k=divmod(j,w)
       if b==c:goal[k*u+a]=1
       assert G==goal
       checked+=len(G)
    a=dict(file=fn,shape=d,rank=len(T),signed_adds=sum(t['adds']for t in M),scales=sum(t['scales']for t in M),checked=checked,tapes=M)
    R.append(a);print({k:v for k,v in a.items()if k!='tapes'},time.perf_counter()-tt,flush=True)
  (p/os.environ.get('F272_OUTPUT','F272-STOCK-WEIGHTED-MATCHED-ADJOINT-EXACT.json')).write_text(json.dumps(dict(records=R,scope='Same stochastic seeds for direct/transpose weighted tape; products and expanded all Q bilinear scalar entries verified. Doubling counted as one add; other nonunit constant scaling separate.'),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2:])
