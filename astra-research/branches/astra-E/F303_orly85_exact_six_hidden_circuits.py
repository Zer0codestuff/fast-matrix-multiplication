"""Finite six-term compatibility check for Orly85's uniquely best A-only zero direction."""
from fractions import Fraction
from itertools import product
from random import Random
from flint import fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,boards,merge,apply
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F68_block_channel_transfer_scout import check_q
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,subprocess,sys
def run(source):
 tt=time.perf_counter();q,W=get(source);q,Z=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in R))for R in W]);T=unpack(q,Z)
 G=boards(T,q,1,1);rows0=[(a,b,c,u,v)for (a,b,c,u,v) in G if b[0][0] and not any(b[0][1:])]
 assert rows0
 hit=[];best=74;pr=251
 for x,U,V,b,c in rows0[:1]:
    Q,W,h,G0=pull(T,q,1,1,U,V);assert Q==(2,6,8);H=fmpq_mat(h[1])
    live=[i for i,R in enumerate(W)if all(any(R[h])for h in (0,2))];eligible=[i for i in live if any(h[1][i])]
    assert len(eligible)==63
    X=[W[i][1]+h[1][i]for i in eligible];D=[h[1][i]for i in eligible]
    assert rows(H,eligible).rank()==5
    lines=[f'6 63 0 {len(X[0])} {len(D[0])}',' '.join(str(rational_mod(w,pr))for U in X for w in U),' '.join(str(rational_mod(w,pr))for U in D for w in U)]
    R=json.loads(subprocess.check_output([p/'F303_hidden_circuit_packets.run','0','1'],input='\n'.join(lines)+'\n',text=True))
    print('filtration compatible mod251',R['all_defective'],R['counts'],time.perf_counter()-tt,flush=True)
    for I in R['simultaneous_defects']:
       J=[eligible[k]for k in I];U0=fmpq_mat([W[i][1]+h[1][i]for i in J]);r0=U0.rank();P=rows(H,J);r1=P.rank()
       if r0!=r1:continue
       assert r0<6
       # Extend a consistent circuit to a basis of the hidden projections.
       D0=J+[i for i in eligible if i not in J];Q0=[D0[i]for i in ys(rows(H,D0).transpose())];P=rows(H,Q0);I0=ys(P)
       C=-cols(P,I0).inv()*fmpq_mat([W[i][1]for i in Q0]);V=apply(W,h[1],1,((Q0,I0),C));L,n=merge(V)
       assert len(L)<=73
       Q1,ZZ=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in X))for X in L]);assert len(ZZ)==len(L) and check_q(Q1,unpack(Q1,ZZ))
       fn=p/f'2x6x8_m{len(L)}_Q_F303-exact-six-circuit.txt.gz';h0=put(fn,Q1,len(L),iter(ZZ));best=min(best,len(L));hit.append(dict(circuit=J,rank=len(L),archive=fn.name,raw_sha=h0,fill=[[str(w)for w in row]for row in C.tolist()],source=source))
       print('FOUND',hit[-1],time.perf_counter()-tt,flush=True)
       break
 (p/'F303-ORLY85-EXACT-ALL-SIX-HIDDEN-CIRCUITS.json').write_text(json.dumps(dict(records=hit,best=best,source=source,filter_count=R['all_defective'],scope='Every six-term candidate passing mod251 equality of ranks. This is safe positive search; modulo matched-rank filters may discard exact cases whose hidden rank drops more than the full rank mod251. No formal impossibility from zero hits.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
