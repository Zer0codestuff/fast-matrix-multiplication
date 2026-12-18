"""Find the smallest exact binary trade bridging the native rank 314 and D13 rank 313."""
from fmm_a175_native_parity_matroid import *

def xor(xs):
    z=0
    for x in xs:z^=x
    return z

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('d13',type=Path);p.add_argument('catalog',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 sh,T=srcdata(a.native);h,Z=srcdata(a.d13);assert h==sh
 def make(T):
     D={};X=[]
     for i,w in enumerate(T):
         t,c=primitive_triple(w);assert int(c.numerator)%2==int(c.denominator)%2==1
         g=bcol((t,1),sh);assert g and g not in D;D[g]=i;X.append(g)
     return D,X
 N,O=make(T);D,L=make(Z);assert xor(O)==xor(L)
 C=sorted((set(O)^set(L)));r,P=kernel(C);F=[]
 for I,V in P:
     assert not xor(C[j] for j in I)
     n0=[N[C[i]] for i in I if C[i] in N];d0=[D[C[i]] for i in I if C[i] in D]
     g=dict(native_slots=sorted(n0),d13_slots=sorted(d0),count_native=len(n0),count_d13=len(d0),binary_gain=len(n0)-len(d0),kernel_dim=len(V),
            minimal_binary_trade=len(V)==1)
     if len(n0)>len(d0):
         R=[O[i] for i in range(len(T)) if i not in n0]+[L[i] for i in d0];assert xor(R)==xor(O) and len(R)==len(set(R))
         g['rank_after_verified_binary_trade']=len(R)
     F.append(g)
 Q=json.loads(a.catalog.read_bytes());E=[bcol((t,1),sh) for t in Q['column_directions']];assert len(E)==len(set(E))
 H=B2();
 for w in E:H.add(w)
 N0={t:i for i,t in enumerate(E)};X=[(i,x,exact_rem(H,x)) for i,x in enumerate(L) if x not in N0];r0,S=kernel([s for i,x,s in X]);R=[]
 for I,K in S:
    assert xor(X[i][2] for i in I)==0
    u=dict(d13_new_slots=[X[i][0] for i in I],count=len(I),nullity=len(K),relative_minimal_trade=len(K)==1)
    R.append(u)
 out=dict(direct=dict(native_rank=len(T),D13_rank=len(Z),shared_binary_products=len(set(N)&set(D)),exclusive_difference_size=len(C),exclusive_matroid_rank=r,components=F),
      native_catalog_quotient=dict(catalog_binary_columns=len(E),catalog_rank=len(H.R),D13_binary_directions_outside_catalog=len(X),
          D13_relative_rank=r0,zero_syndrome_list=[i for i,x,s in X if not s],relative_components=R),
      scope='Only exact over F2; no integer lifts or rank changes over characteristic zero are asserted.')
 with a.out.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
 print({k:v if not isinstance(v,list) else [x['count_native']-x['count_d13'] for x in v] for k,v in out['direct'].items()},[(u['count'],u['nullity']) for u in R],flush=True)
if __name__=='__main__':main()
