"""Specialize the rank-48 × LITA fused trace on its zero vertex diagonal."""
from collections import Counter
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import gc,json,sys
from lita_square_circuit import build
from specialize_fmm_crop import projection,sparse_zeros
from e12_circuit import Tape,weighted_adjoint
from e20_lane_adjoint import synth
from evaluate_mod_fmm import live
from slp_tools import parse,transpose,calc,tensor_ok
from compile_E33_bulk_arithmetic import rebate,verify

def stage(S,mask):
    U=Tape(sum(mask));v=[];j=0;assert len(mask)==S['nin']
    for p in mask:
        v.append(U.atom(j) if p else U.zero);j+=bool(p)
    for k,a,b in S['nodes'][S['nin']:]:
        v.append(v[a]*b if k=='sca' else v[a[0]]*a[1]+v[b[0]]*b[1])
    return U,[(v[i]*a).x for i,a in S['outputs']]

def model(d=24,layout='colour-outer',square='base'):
    n,T,O,W,M,R=build(d,square);m=2*n;N=m*2
    assert n==2*d and N==4*n
    r=len(W)
    if layout=='colour-outer':
        mask=[i!=j for i,j in product(range(n),repeat=2)]
        nond=[i//2!=j//2 for i,j in product(range(4),repeat=2)]
    elif layout in ('colour-inner-native','colour-inner-mixed'):
        group=(lambda i:i%d) if layout=='colour-inner-native' else (lambda i:i//2)
        mask=[group(i)!=group(j) for i,j in product(range(n),repeat=2)]
        nond=[i!=j for i,j in product(range(4),repeat=2)]
    else:raise ValueError(layout)
    loc=16-sum(nond)
    U,V,H=zip(*(projection(t,o,mask) for t,o in zip(T,O)))
    exact=[sparse_zeros(t,o)[0] for t,o in zip(U,V)]
    bad=[set(i for i,v in enumerate(o) if not v or abs(v) in z) for o,z in zip(V,exact)]
    pstage=[]
    for p in (0,1):
        orig=sum(T[p].live(O[p])[1].values());orig0=sum(live(U[p],[o if i not in bad[p] else 0 for i,o in enumerate(V[p])])[1].values())
        pstage.append((orig,orig0))
    menus=[]
    for t,o,g,l in ((T[2],O[2],R,None),(U[2],V[2],{H[2][i] for i in R if H[2][i]},bad[2])):
        I=[i for i in range(r) if l is None or i not in l]
        V0=[o[i] for i in I];W0=[W[i] for i in I];S0=[M[i] for i in I]
        K,kk,_=weighted_adjoint(t,V0,W0,S0,g,Fraction(d-2))
        modes={'local':sum(live(K,kk)[1].values())}
        for mode in ('one','small','target'):
            Z,zz=synth(t,V0,W0,mode);modes[mode]=sum(live(Z,zz)[1].values())
        # All physically retained coordinates are live for the corresponding
        # classical restricted tensor (A,B full, diagonal outputs removed).
        menus.append((min(modes.values())-len(I)+t.n,modes))
    pstage.append((menus[0][0],menus[1][0]))
    S0=parse('sources/201_L.slp',16,48);S1=parse('sources/201_R.slp',16,48);S2=parse('sources/201_P.slp',48,16)
    A=[S0,S1,transpose(S2)]
    assert tensor_ok(calc(S0)[1],calc(S1)[1],calc(S2)[1])==[0,0,0]
    pat=Counter(sum((1<<p) for p in range(3) if i in bad[p]) for i in range(r));out={}
    total=[(16-loc)*a+loc*b for a,b in pstage];rank=0
    for q,w in sorted(pat.items()):
        Y,Z=zip(*(stage(S,nond if q>>k&1 else [True]*16) for k,S in enumerate(A)))
        ok=[i for i in range(48) if all(o[i] for o in Z)]
        score=[sum(live(t,[o[i] for i in ok])[1].values()) for t,o in zip(Y,Z)]
        total=[a+w*b for a,b in zip(total,score)];rank+=w*len(ok)
        out[q]=dict(inner_terms=w,outer_products=len(ok),outer_direct=score)
    phase=total;reb,T0,C=rebate(m);dr=[sum(t.live(o)[1].values()) for t,o in zip(reb,T0)]
    Rr=len(T0[0]);L=rank+Rr+sum(total)+sum(dr)-4*m*(m-1)
    D=dict(d=d,layout=layout,inner_square_steiner=square,inner_side=n,bulk_m=m,trace_side=N,inner_products=r,
           inner_stage_full_and_zero_diagonal_by_leg=pstage,inner_diagonal_only_forms=list(map(len,bad)),
           mask_patterns=out,trace_products=rank,trace_products_seed=48*r,trace_direct=phase,rebate_products=Rr,rebate_direct=dr,
           bulk_products=rank+Rr,bulk_linear=L,output_phase_weight_options=[x[1] for x in menus],
           scope='Inner-first Kronecker stage in stated vertex/colour order; exact syntactic and rational-zero specialization')
    Path(f'E33-FUSED-TRACE-SPECIALIZED-m{m}-{layout}'+('' if square=='base' else '-'+square)+'.json').write_text(json.dumps(D,indent=2)+'\n')
    print(D,flush=True)
Fraction=F
if __name__=='__main__':model(int(sys.argv[1]) if len(sys.argv)>1 else 24,sys.argv[2] if len(sys.argv)>2 else 'colour-outer',sys.argv[3] if len(sys.argv)>3 else 'base')
