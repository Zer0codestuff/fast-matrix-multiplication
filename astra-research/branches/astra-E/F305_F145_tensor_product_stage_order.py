"""Recompile the rank-2960 repeated child by tensor product of exact linear tape stages."""
from collections import Counter
from itertools import product
from fractions import Fraction
from pathlib import Path
import json,time,sys,os
from F272_weighted_stock_best_adjoint import run as compiler,run_row
from F258_stock_arithmetic_exact_beam import get
from F206_rational_pencil_arithmetic_optimizer import arith
from F175_r45_independent_receiver_atlas import p

def run(cap):
 tt=time.perf_counter();name=f'F305-SMIRNOV40-WEIGHTED-COMPILED-{cap}.json';f=p/name
 if not f.exists():
    os.environ['F272_OUTPUT']=name
    compiler(cap,['3x3x6_m40_Q_F135-Smirnov40.txt.gz'])
 O=json.loads(f.read_text())['records'][0]
 F=json.loads((p/'F300-ORLY74-MATCHED-COMPILED-3000.json').read_text())['records'];L=json.loads((p/'F300-ORLY74-ARITHMETIC-CHAIN-3000.json').read_text())
 assert len(F)>=2
 def outer_first(T,U,X):
    n_o,n_i=len(X),len(X[0]);Z=[run_row(T,[X[i][j]for i in range(n_o)])for j in range(n_i)]
    return [run_row(U,list(R))for R in zip(*Z,strict=True)]
 def inner_first(T,U,X):
    W=[run_row(U,R)for R in X]
    return [list(Z)for Z in zip(*(run_row(T,list(R))for R in zip(*W,strict=True)),strict=True)]
 N=[]
 for R in F:
    H=[]
    for i,(T,U)in enumerate(zip(O['tapes'],R['tapes'],strict=True)):
       nx,mx=T['input'],T['outputs'];ny,my=U['input'],U['outputs'];stats=[]
       for d in range(2):
          a,b=(ny,mx)if not d else (my,nx)
          S=dict(order='outer-first'if not d else 'inner-first',outer_copies=a,inner_copies=b,
            add=T['adds']*a+U['adds']*b,scale=T['scales']*a+U['scales']*b)
          stats.append(S)
       # Independently validate the streamed factor array order on exact data;
       # individual linear coefficients of both tapes were validated by the compiler.
       X=[[Fraction((j+3*i+4)%19-9,1+(i*j%7))for j in range(ny)]for i in range(nx)]
       A=outer_first(T,U,X);B=inner_first(T,U,X)
       assert len(A)==mx and len(A[0])==my and A==B
       o=min(stats,key=lambda r:(r['add']+r['scale'],r['scale'],r['add']))
       H.append(dict(leg=i,shape_in=[nx,ny],shape_out=[mx,my],two_orders=stats,best=o))
    ans=dict(stock=R['file'],rank=2960,adds=sum(x['best']['add']for x in H),scales=sum(x['best']['scale']for x in H),legs=H);N.append(ans)
 J=json.loads((p/'F169-R45-NESTED-ARITHMETIC-LEDGER.json').read_text())
 P=next(a for a in J['results']if a['rank']==44753);old=[a for a in P['children']if a['rank']==2960]
 assert len(old)==6 and len({(a['adds'],a['scale'])for a in old})==1
 baseline_add=P['signed_adds']-sum(a['adds']for a in old);baseline_scale=P['nonunit_scaling']-sum(a['scale']for a in old)
 OUT=dict(child_tapes=N,exact_current_child_sha=L['leaf_sha'],f145_rank=44753,children=6,
   comparison=[dict(stock=x['stock'],full_signed_adds=baseline_add+6*x['adds'],full_nonunit_scales=baseline_scale+6*x['scales'])for x in N],
   seconds=time.perf_counter()-tt,scope='Matched outer/inner weighted tape compilation and exact Kronecker linear maps (two separable orders per leg). Existing exact full 2960 child verification and F145 rank unchanged. No flattened file rewrite or runtime claim.')
 (p/f'F305-F145-TENSOR-PRODUCT-STAGE-ORDER-{cap}.json').write_text(json.dumps(OUT,indent=2)+'\n')
 print(OUT,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
