"""Rescore all rank-74 charts in the actual F145 leaf orientation, then exact tapes."""
from pathlib import Path
from fractions import Fraction
from itertools import permutations
import sys
from F258_stock_arithmetic_exact_beam import get
from F298_stock_orly74_matched_weighted_adjoint_beam import score
from compose_E20_exact_rectangular import pack,permute
from F176_full_tensor_nine_columns_cross_group import unpack
from F04_materialize_grouped_outer import put
from F272_weighted_stock_best_adjoint import run as compiler
from F175_r45_independent_receiver_atlas import p
import os,json,subprocess
B=(2,8,6)
def oriented(f):
 q,T=get(f);W=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in R))for R in T]
 q,W=pack(q,W);q,W=permute((q,W),next(I for I in permutations(range(3))if tuple(q[j]for j in I)==B));return q,W
def run(cap):
 data=[]
 for f in p.glob('2x6x8_m74_Q_F135-Orly_F258-*.txt.gz'):
    q,W=oriented(f.name);S=score([tuple(U.entries()for U in V)for V in unpack(q,W)])[0];data.append((sum(S),S[1],S[0],f.name))
 data.sort();print('SCREEN',data,flush=True)
 M=[]
 for j,(_,_,_,f)in enumerate(data[:5]):
    q,W=oriented(f);P=f'2x8x6_m74_Q_F317-best-{j}.txt.gz';h=put(p/P,q,74,iter(W));M.append([f,P,h])
 os.environ['F272_OUTPUT']=f'F317-ORLY74-NATIVE-EXACT-TAPES-{cap}.json';compiler(cap,[P for f,P,h in M])
 A=json.loads((p/os.environ['F272_OUTPUT']).read_text())['records']
 Q=json.loads((p/'F300-ORLY74-MATCHED-COMPILED-3000.json').read_text())['records']
 assert cap==3000
 A=Q+A
 name=f'F317-ORLY74-NATIVE-COMPILATION-{cap}.json'
 (p/name).write_text(json.dumps(dict(screen=data,materialized=M,compilers=[dict(file=R['file'],signed_adds=R['signed_adds'],scales=R['scales'],checked=R['checked'])for R in A],verified_tapes=os.environ['F272_OUTPUT'],baseline_tapes='F300-ORLY74-MATCHED-COMPILED-3000.json'),indent=2)+'\n')
 print('RESULT',[(R['file'],R['signed_adds'],R['scales'])for R in A],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
