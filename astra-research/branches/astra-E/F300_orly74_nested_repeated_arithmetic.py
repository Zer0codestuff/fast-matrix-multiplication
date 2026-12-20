"""Reorient matched stock and validate its 40-fold child inside the F145 nested witness."""
from pathlib import Path
from fractions import Fraction
from itertools import permutations
import subprocess,json,time,sys,os
from F258_stock_arithmetic_exact_beam import get
from F272_weighted_stock_best_adjoint import run as compiler
from F04_materialize_grouped_outer import put,from_file
from F176_full_tensor_nine_columns_cross_group import unpack
from E48_outer_flag_gauges import read as outer_read
from F68_block_channel_transfer_scout import check_q
from compose_E20_exact_rectangular import pack,permute,kron
from F169_r45_nested_arithmetic_ledger import base_cost
from F175_r45_independent_receiver_atlas import p

def run(cap,fs):
 tt=time.perf_counter();A=[];f0=fs[0]
 for i,f in enumerate(fs):
     q,T=get(f);W=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in R))for R in T]
     q,W=pack(q,W);q,W=permute((q,W),next(I for I in permutations(range(3))if tuple(q[j]for j in I)==(2,8,6)));assert q==(2,8,6)and len(W)==74
     assert check_q(q,unpack(q,W));name=f'2x8x6_m74_Q_F300-{cap}-orly-leaf-{i}.txt.gz';h=put(p/name,q,74,iter(W));A.append((name,h))
 os.environ['F272_OUTPUT']=f'F300-ORLY74-MATCHED-COMPILED-{cap}.json';compiler(cap,[f for f,h in A])
 R=json.loads((p/os.environ['F272_OUTPUT']).read_text())['records'];old=R[0];b=min(range(len(R)),key=lambda i:(R[i]['signed_adds']+R[i]['scales'],R[i]['scales'],R[i]['signed_adds']));new=R[b]
 B=from_file(p/'3x3x6_m40_Q_F135-Smirnov40.txt.gz',(3,3,6));C=from_file(p/A[b][0],(2,8,6));q,V=kron(B,C);assert q==(6,24,36)and len(V)==2960
 fn=p/f'6x24x36_m2960_Q_F300-Orly74-tape-{cap}.txt.gz';h=put(fn,q,2960,iter(V));r=json.loads(subprocess.check_output([p/'verify_original',fn],text=True));assert r['violations']==0
 J=json.loads((p/'F169-R45-NESTED-ARITHMETIC-LEDGER.json').read_text());Z=next(a for a in J['results']if a['rank']==44753)
 old0=base_cost(f0,(2,8,6),{});copies=40*sum(v['rank']==2960 for v in Z['children']);assert copies==240
 def recount(R):return dict(rank44753=44753,adds=Z['signed_adds']+(R['signed_adds']-old0['adds'])*copies,scales=Z['nonunit_scaling']+(R['scales']-old0['scale'])*copies)
 out=dict(sources=fs,oriented=A,leaf_archive=fn.name,leaf_sha=h,full_leaf_coefficients=r,best_stock_idx=b,
      original={a:b for a,b in old.items()if a!='tapes'},new={a:b for a,b in new.items()if a!='tapes'},copies=copies,
      original_stock_previous=old0,nested_control=recount(old),nested_candidate=recount(new),seconds=time.perf_counter()-tt,
      scope='Exact local tape and child Kronecker replacement in a previously verified F145 hierarchy. Same direct/adjoint and stochastic compilation budget oriented identically; no hardware claim or rank change.')
 (p/f'F300-ORLY74-ARITHMETIC-CHAIN-{cap}.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2:])
