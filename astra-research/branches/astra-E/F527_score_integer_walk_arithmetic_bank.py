from pathlib import Path
from flint import fmpq as Q
import json,sys,time
from F318_double_axis_crop_full_B_border_completion import put_exact
from F317_orly74_native_oriented_weighted_compiler import oriented
from F176_full_tensor_nine_columns_cross_group import unpack
from F298_stock_orly74_matched_weighted_adjoint_beam import score
from F04_materialize_grouped_outer import put
from F258_stock_arithmetic_exact_beam import get
limit=int(sys.argv[1]) if len(sys.argv)>1 else 32
with open('F524-ORLY-ARITHMETIC-candidate-bank.txt') as f:
 n=int(next(f));U=[]
 for i in range(min(n,limit)):
  proxy=list(map(int,next(f).split()));T=[]
  for j in range(74):
   Z=list(map(Q,next(f).split()));assert len(Z)==76
   T.append([Z[:12],Z[12:60],Z[60:]])
  U.append((i,proxy,T))
src='2x6x8_m74_Q_F135-Orly.txt.gz'
q,R=get(src);U=[(-1,None,R)]+U
ans=[];t=time.perf_counter()
for i,proxy,T in U:
 fn=f'2x6x8_m74_Q_F527-bank-{i}.txt.gz'
 sh=put_exact((2,6,8),T,fn);q,Z=oriented(fn)
 L=[[V.entries()for V in U]for U in unpack(q,Z)]
 co=score(L)[0]
 ans.append(dict(i=i,proxy=proxy,archive=fn,raw_sha=sh,cheap_matched_cost=list(co)))
 ans.sort(key=lambda t:(sum(t['cheap_matched_cost']),t['cheap_matched_cost'][1],t['i']))
 print(i,co,'best',[(k['i'],k['cheap_matched_cost'])for k in ans[:3]],time.perf_counter()-t,flush=True)
 Path('F527-ORLY-ARITHMETIC-BANK-MATCHED-SCORES.json').write_text(json.dumps(ans,indent=2)+'\n')
