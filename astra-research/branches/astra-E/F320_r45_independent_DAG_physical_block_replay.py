"""Exact sparse audit of each shared global gate output against independently composed local factors."""
from collections import defaultdict,Counter
from itertools import product,permutations
from fractions import Fraction as F
from flint import fmpq
import json,time,sys,gzip,hashlib,subprocess,os
from F272_weighted_stock_best_adjoint import run_row
from F312_F145_compiled_full_leaf_portfolio import dual,tx
from F169_r45_nested_arithmetic_ledger import grouped_stage
from F219_replay_entire_rank63_arithmetic_circuit import apply
from F266_laderman23_matched_compiler_and_nested import adjoint
from F319_r45_executable_shared_signed_DAG import outer,forward,tape_parts
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p

class Linear(dict):
 def __mul__(self,w):
    if w==1:return self
    w=fmpq(str(w));return Linear({i:w*x for i,x in self.items()if w*x})
 __rmul__=__mul__
 def __add__(self,Y):
    if Y==0:return self
    P=self.copy()
    for i,w in Y.items():
        w+=P.get(i,0)
        if w:P[i]=w
        else:P.pop(i)
    return Linear(P)
 __radd__=__add__

def roots(n):return [Linear({i:fmpq(1)})for i in range(n)]
def sub(t,X):return adjoint(t,X)if t['transposed']else apply(t,X)
def trans_plain(t):
    if t['transposed']:return dict(t,transposed=False,direction_verified_adds=t['verified_adds'])
    return dict(t,transposed=True,direction_verified_adds=t['verified_adds']+t['source_outputs']-t['source_inputs'])
def expand(S,X):
    R=defaultdict(fmpq)
    for i,w in S:
       w=fmpq(str(w))
       for j,v in X[i].items():R[j]+=w*v
    return Linear({i:w for i,w in R.items()if w})
def core_node(stock):
   rt=lambda f:tape_parts(f)['records']
   sm=forward(rt('F305-SMIRNOV40-WEIGHTED-COMPILED-3000.json')[0]['tapes'])
   on=rt('F300-ORLY74-MATCHED-COMPILED-3000.json')
   if stock>=2:on+=rt('F317-ORLY74-NATIVE-EXACT-TAPES-3000.json')
   orly=forward(on[stock]['tapes']);L=tape_parts('F266-LADERMAN23-EXACT-ADJOINT-AND-NESTED.json')['original']['tape']
   L=[*L[:2],trans_plain(L[2])]
   C=tape_parts('F309-R950-BLOCK-FACTOR-TWO-STAGE-CSE-cap0-layouts4.json')['directions']
   old,E=grouped_stage('known/section8/2x4x8-r51-perminov_ZT-4f864e0.json',{(3,3,6):'Smirnov40',(3,3,3):'Laderman23'})
   W={}
   for t,q in [(950,(6,24,11)),(1029,(6,24,12)),(2960,(6,24,36))]:
      R=[]
      for j in range(3):
         k=(j+1)%3;I=roots(q[j]*q[k]);Z=[]
         if t==950:
            Z=I
            for T in C[j]['chosen']['tapes']:Z=run_row(T,Z)
         elif t==1029:
            a,b=(0,2,1)[j],(0,2,1)[k];flip=b!=(a+1)%3;o=b if flip else a
            if flip:I=tx(I,q[j],q[k])
            for shape,f,M in E:
                V=[expand(U,I)for U in M[o]]
                Z.extend(run_row(sm[o],V)if f=='Smirnov40'else sub(L[o],V))
         elif t==2960:
            s0,s1=(3,3,6),(2,8,6)
            # Obtain both elementary coefficient matrices first, then an exact
            # termwise Kronecker dictionary, independent of stage-order gates.
            a=run_row(sm[j],roots(s0[j]*s0[k]));b=run_row(orly[j],roots(s1[j]*s1[k]))
            for U,V in product(a,b):
              F0={}
              for (u,x),(v,y)in product(U.items(),V.items()):
                i,l=divmod(u,s0[k]);h,e=divmod(v,s1[k]);F0[(i*s1[j]+h)*q[k]+l*s1[k]+e]=x*y
              Z.append(Linear(F0))
         assert len(Z)==t and all(Z);R.append(Z)
      W[t]=(q,R)
   return W
def run(stock):
    t0=time.perf_counter();W=core_node(stock);O=[]
    for n,(q,T)in W.items():
       f=p/('x'.join(map(str,q))+f'_m{n}_Q_F320-exact-arithmetic-core-stock{stock}.txt.gz')
       q,Z=pack(q,[(F(1),[dict((i,F(str(w)))for i,w in V.items())for V in U])for U in zip(*T,strict=True)])
       assert len(Z)==n
       h=put(f,q,n,iter(Z))
       E=json.loads(subprocess.check_output([p/'verify_original',f],text=True));assert E['violations']==0
       O.append(dict(rank=n,shape=q,raw_sha=h,exact_verify=E,archive=f.name));print('verified core',O[-1],time.perf_counter()-t0,flush=True)
    prefix=os.environ.get('FMM_DAG_PREFIX','F319');path=p/f'{prefix}-F145-GLOBAL-SIGNED-DAG-stock{stock}.json.gz'
    raw=gzip.open(path,'rb').read();ledger=tape_parts(f'{prefix}-F145-GLOBAL-SIGNED-DAG-stock{stock}.json');assert hashlib.sha256(raw).hexdigest()==ledger['raw_sha'];D=json.loads(raw);H=list(outer('F145-12x96x82-inputs.txt'));S=[];scalings=[];post=ledger.get('post_scale')
    for leg,Z in enumerate(D):
       m=Z['n'];V=[Linear()]+roots(m)
       def get(i):return V[i]if i>=0 else -1*V[-i]
       for ty,a,b in Z['gates']:
          V.append(get(a)+get(b)if ty=='a'else fmpq(b)*get(a))
       n0=0;rows=0;tt=0;gg=[]
       for _,q,n,M in H:
          q0,T=W[n];assert q==q0
          L=[Linear({i:fmpq(w)for i,w in U})for U in M[leg]]
          for U in T[leg]:
             R=expand(U.items(),L);A=get(Z['terms'][n0]);
             if post is not None:
                h=next(iter(R));v=A[h]/R[h];assert v and R*v==A,(leg,n0,len(R),len(A),v);gg.append(v)
             else:assert R==A,(leg,n0,len(R),len(A))
             n0+=1;rows+=len(A);tt+=len(U)
          del L
       scalings.append(gg);assert n0==44753;S.append(dict(leg=leg,forms=n0,nonzero_physical_entries=rows,preceding_local_entries=tt));print('verified global direction',S[-1],time.perf_counter()-t0,flush=True)
    if post is not None:assert all(a*b*c*fmpq(post)==1 for a,b,c in zip(*scalings,strict=True))
    out=dict(directions=S,checked_simultaneous_product_gauge=(44753 if post is not None else 0),independent_arithmetic_core_verification=O,global_DAG=ledger,seconds=time.perf_counter()-t0,
      scope='Every core complete Brent; every row of the global circuit evaluated in the rational sparse linear-form algebra and matched to separately composed leaf/stencil coefficients. F145 exact outer transfer/stratum identities remain fixed.')
    (p/f'F320-{prefix}-F145-GLOBAL-SIGNED-DAG-INDEPENDENT-EXACT-stock{stock}.json').write_text(json.dumps(out,indent=2)+'\n')
    print('complete exact global DAG',stock,time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
