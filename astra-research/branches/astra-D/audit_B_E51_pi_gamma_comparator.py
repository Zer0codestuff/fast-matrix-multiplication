"""Rebuild both matched E45-balanced bounds from independent stage cardinality arithmetic."""
from pathlib import Path
from copy import deepcopy
from math import comb
import json,sys,time
D0=Path(__file__).resolve().parent
B0=D0.parent/'astra-B';sys.path.insert(0,str(B0))
from compare_B_selected_bulk_adaptive import D,base,register_e43,closure,calls

def run(N):
 base(N);register_e43(N);seed={}
 for d in range(5,(N+3)//2+1):
  n=2*d+1
  for k in range(1,d-3):
    K=(n-1-k,n,n)
    r0=D.ro(d)-2*d*(d+1)-4*d-1
    C=k*(4*d+2)+2*k*(k-1)
    free_A=k*n
    paired_A=k*(d-k-1)-1+k*(d-1)+k
    selected_cubics=2*comb(k,3)
    v=r0-C-free_A-paired_A-selected_cubics
    D.A.put('E51-reverse-gap',K,v);seed[K]=v-1
 P=list(calls(N,False));F=deepcopy(D.A.tables)
 A,_=closure(N,D.run(),P,'audit matched baseline')
 D.A.tables=deepcopy(F)
 for k,v in seed.items():D.A.put('E51-pi-Gamma',k,v)
 B,_=closure(N,D.run(),P,'audit plus gamma')
 assert all(B[k]<=A[k]for k in A)
 V=sorted([[a-B[k],list(k),a,B[k]]for k,a in A.items()if B[k]<a],reverse=True)
 J=json.loads((B0/f'B-E51-PI-GAMMA-CLOSURE-cap{N}.json').read_text())
 assert V==J['results']
 R=dict(cells=len(A),improved=len(V),direct=sum(v==seed.get(tuple(k))for p,k,a,v in V),maximum=V[:3],sum_savings=sum(x[0]for x in V),same_entire_ordered_results=V==J['results'])
 Path('audit_B_E51_pi_gamma_comparator_result.json').write_text(json.dumps(R,indent=2)+'\n');print(R,flush=True)
if __name__=='__main__':run(64)
