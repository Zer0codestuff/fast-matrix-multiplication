"""Explicit signed linear operation ledger, caching identical primitive factors from exact archives."""
from pathlib import Path
from collections import Counter
import gzip,json,hashlib,time
p=Path(__file__).parent

def run(name):
 t=time.perf_counter();K=(p/name);sha=hashlib.sha256();V=[{} for _ in range(3)];weights=Counter();N0=0;out=set()
 with gzip.open(K,'rb') as f:
   h=f.readline();sha.update(h);tag,a,b,c,n=h.split();a,b,c,n=map(int,(a,b,c,n));assert tag==b'FMMQ1'
   for row in f:
      sha.update(row);x=row.split();w,z=int(x[0]),int(x[1]);weights[abs(w),z]+=1;j=2
      for ax in range(3):
         k=int(x[j]);j+=1;chunk=b' '.join(x[j:j+2*k])
         if chunk not in V[ax]:
            coeff=x[j+1:j+2*k:2];unit=sum(t in (b'1',b'-1')for t in coeff)
            V[ax][chunk]=(k,k-unit)
            if ax==2:out.update(map(int,x[j:j+2*k:2]))
         j+=2*k
      assert j==len(x);N0+=1
 assert N0==n and len(out)==a*c
 prep=[dict(unique=len(W),nonzeros=sum(k for k,l in W.values()),adds=sum(k-1 for k,l in W.values()),scalings=sum(l for k,l in W.values()))for W in V]
 # Equal C factors are coalesced by summing their weighted products. The final output scatter has
 # one nonzero entry per used primitive support coefficient into existing outputs; signs fold into sums.
 ab_add=prep[0]['adds']+prep[1]['adds'];out_sum=n-len(V[2]);out_scatter=prep[2]['nonzeros']-a*c
 mul_w=sum(k for (w,z),k in weights.items() if w!=z)
 ledger=dict(matrix_shape=[a,b,c],rank=n,archive=name,raw_sha=sha.hexdigest(),factor_stats=prep,ab_adds=ab_add,output_product_merge=out_sum,output_scatter_adds=out_scatter,total_adds=ab_add+out_sum+out_scatter,weight_scalings=mul_w,total_nonunit_scalings=mul_w+sum(j['scalings']for j in prep),seconds=time.perf_counter()-t)
 return ledger
if __name__=='__main__':
 R=[run(N)for N in ('12x96x82_m44753_Q_F145-multiple-nongauge-transfers.txt.gz','12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer.txt.gz','12x96x82_m45069_Q_F139-exact-no-transfer.txt.gz')]
 print(R,flush=True)
 O=dict(scope='Arithmetic upper bounds from literal cache of repeated normalized factor vectors and primitive output scattering only. Signs counted free when folded into gates; every other scalar coefficient counted as one scaling, repeated copies not optimized. No optimized CSE, hierarchy, wall-time recommendation, lower bound or global rank claim.',results=R)
 (p/'F160-R45-SIGNED-LINEAR-LEDGER.json').write_text(json.dumps(O,indent=2)+chr(10))
