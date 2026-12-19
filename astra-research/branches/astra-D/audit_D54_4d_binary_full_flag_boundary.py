"""Exact p=2 full-flag support separation on an actual 4D public integral outer axis."""
from pathlib import Path
from functools import lru_cache as memo
from itertools import permutations
import json
from audit_D44_finite_field_gauge_boundary import exceptional
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def run():
 J=json.loads(Path('audit_D38_multilevel_outer_flags_source12_result.json').read_text())[0]
 Q=J['source']['shape'];D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 T=read_atom(Q,D[J['source']['file']]);j=0;assert Q[j]==4 and all(v.q==1 for U in T for M in U for v in M)
 rank=J['source']['rank'];old={tuple(u)for u,v in J['complete_flags'][j]};
 def rows(M):return tuple(sum((int(v)%2)<<k for k,v in enumerate(r))for r in M.tolist()if any(int(v)%2 for v in r))
 X=[rows(U[j].T)for U in T];Y=[rows(U[(j-1)%3])for U in T]
 @memo(None)
 def span(B):
    K={0}
    for b in B:K|={k^b for k in K}
    return frozenset(K)
 @memo(None)
 def incoming(B):
    K=span(B);return sum(1<<t for t,V in enumerate(Y)if set(V)<=K)
 def dot(a,b):return (a&b).bit_count()%2
 O={m:sum(1<<t for t,V in enumerate(X)if not any(dot(m,v)for v in V))for m in range(1,16)}
 C={};bases=0
 for B in permutations(range(1,16),4):
    if len(span(tuple(sorted(B))))!=16:continue
    M=[];k=(1<<rank)-1
    for j in range(1,4):
       k&=O[B[j-1]];M.append(k|incoming(tuple(sorted(B[j:]))))
    C.setdefault(tuple(M),B);bases+=1
 def dom(x,y):return all(a|b==b for a,b in zip(x,y,strict=True))
 P=[]
 for m in sorted(C,key=lambda k:-sum(x.bit_count()for x in k)):
   if not any(dom(m,z)for z in P):P.append(m)
 new=[dict(masks=m,row_gauge=[[int(q>>j&1)for j in range(4)]for q in C[m]])for m in P if not any(dom(m,z)for z in old)]
 lost=[z for z in old if not any(dom(z,m)for m in P)]
 E0,C0=exceptional(T,0)
 R=dict(source=J['source'],axis=0,Q_maximal=len(old),GF2_ordered_bases=bases,GF2_raw_profiles=len(C),GF2_maximal=len(P),GF2_only_profiles=new,lost_Q=lost,join_exception_primes=E0)
 assert bases==20160
 Path('audit_D54_4d_binary_full_flag_boundary_result.json').write_text(json.dumps(R,indent=2)+'\n')
 print({k:v if k not in ('GF2_only_profiles','lost_Q')else len(v)for k,v in R.items()},flush=True)
if __name__=='__main__':run()
