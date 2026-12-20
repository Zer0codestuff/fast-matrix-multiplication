"""Combine independently checked arithmetic stage tapes across the exact F145 hierarchy."""
from itertools import product
from pathlib import Path
import json,time,sys
from F272_weighted_stock_best_adjoint import run_row
from F175_r45_independent_receiver_atlas import p

def dual(T):
   return dict(T,transposed=not T['transposed'],input=T['outputs'],outputs=T['input'],adds=T['adds']+T['outputs']-T['input'])
def tx(u,a,b):
   return [u[i*b+j]for j,i in product(range(b),range(a))]
def rotate_check(O):
   A,B,C=O['tapes'];L=(dual(C),B,dual(A))
   assert [(x['input'],x['outputs'])for x in L]==[(18,40),(18,40),(40,9)]
   def one(n,j):return [int(i==j)for i in range(n)]
   A0=[run_row(L[0],tx(one(18,i),3,6))for i in range(18)]
   B0=[run_row(L[1],tx(one(18,j),6,3))for j in range(18)]
   N=0
   for i,j in product(range(18),repeat=2):
      C0=tx(run_row(L[2],[a*b for a,b in zip(A0[i],B0[j],strict=True)]),3,3);W=[0]*9
      x,y=divmod(i,6);z,v=divmod(j,3)
      if y==z:W[v*3+x]=1
      assert C0==W
      N+=len(C0)
   return dict(shape=[3,6,3],products=40,adds=sum(a['adds']for a in L),scales=sum(a['scales']for a in L),complete_entries=N,direction_tapes=L)

def run(files):
 tt=time.perf_counter();O=json.loads((p/'F305-SMIRNOV40-WEIGHTED-COMPILED-3000.json').read_text())['records'][0]
 W=rotate_check(O);L=json.loads((p/'F266-LADERMAN23-EXACT-ADJOINT-AND-NESTED.json').read_text())['original']
 assert L['signed_adds']==62 and L['nonunit_scales']==0
 H=json.loads((p/'F305-F145-TENSOR-PRODUCT-STAGE-ORDER-3000.json').read_text())
 D=json.loads((p/'F169-R45-NESTED-ARITHMETIC-LEDGER.json').read_text())
 R=next(r for r in D['results']if r['rank']==44753);stage=next(a for a in R['children']if a['rank']==1029)
 assert all(a['interface_adds']==stage['interface_adds']for a in R['children']if a['rank']==1029)
 leaf=dict(shape=[6,24,12],products=1029,add=stage['interface_adds']+24*W['adds']+3*L['signed_adds'],
    scales=stage['interface_scale']+24*W['scales']+3*L['nonunit_scales'],smirnov40_copies=24,laderman23_copies=3)
 caps=[]
 for r in files:
    d=json.loads(Path(r).read_text());assert len(d['directions'])==3 and d['products']==950 and d['shape']==[6,24,11]
    caps.append(d)
 if caps:
    # Each candidate compiles exactly the same coefficient maps; it is safe to
    # select one tape per leg across runs of the matched weighted compiler.
    B0=[min([d['directions'][j]['chosen']for d in caps],key=lambda t:(t['adds']+t['scales'],t['scales'],t['adds']))for j in range(3)]
    fill=dict(shape=[6,24,11],products=950,add=sum(S['adds']for S in B0),scales=sum(S['scales']for S in B0),
              directions=[{a:b for a,b in S.items()if a!='tapes'}for S in B0],sources=files)
 else:fill=None
 counts=[sum(a['rank']==j for a in R['children'])for j in (1029,950,2960)];assert counts==[17,10,6]
 P=[dict(v)for v in H['comparison']]
 for v in P:
    v['full_signed_adds']+=counts[0]*(leaf['add']-stage['adds'])
    v['full_nonunit_scales']+=counts[0]*(leaf['scales']-stage['scale'])
    if fill:
       st=next(a for a in R['children']if a['rank']==950)
       v['full_signed_adds']+=counts[1]*(fill['add']-st['adds'])
       v['full_nonunit_scales']+=counts[1]*(fill['scales']-st['scale'])
 D=dict(shape=[12,96,82],rank=44753,counts=counts,exact_smirnov_reorientation=W,leaf_1029=leaf,leaf_950=fill,
        leaf_2960=H['child_tapes'],previously_compiled=H['comparison'],result=P,seconds=time.perf_counter()-tt,
        scope='No change in physical rank-44753 tensor. Exact local linear tapes and established grouped stage, includes per-leaf exact scalar basis replay and direct/adjoint orientation counts. No exponent or runtime claim.')
 (p/('F312-F145-EXACT-NESTED-ARITHMETIC-'+('FULL'if fill else 'PARTIAL')+'.json')).write_text(json.dumps(D,indent=2)+'\n')
 print('leaf 1029',leaf,'leaf 950',fill,'RESULT',P,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1:])
