"""Combine the complete edge rebate of the pure-bulk trace with E20's two edge packets."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from sympy import Matrix
import json,sys
from instantiate_symbolic_sparse import setup,coordinates,form
from five_cut_symbolic_relations import as_tuple
import five_cut_symbolic as z
from rankone_slice_locus_packets import exact_rows
from merge_weighted_pairs_exact import norm,normalize
from scout_E28_with_B_oblique_crop import apply,reduce
from certify_bulk_trace_decomposition import expand_summands,color,correction7,colspace_same
from obstruction_collision_packet_ranks import basis
from audit_E20_four_parameter_pair_kernels import ev
HERE=Path(__file__).resolve().parent


def run(d):
    start=perf_counter();f,_,S,_=setup(d,'a2-final2');R=coordinates(d,S);Ix=[{k:i for i,k in enumerate(r)} for r in R];a=6;b=7
    P=as_tuple(next(x['pivot'] for x in json.load(open(HERE/'five-cut-symbolic-relations.json')) if x.get('factor')==0))
    def y(j,k,a,b,u,v):
        x=z.co(6,j,('bulk_y',(a,b),k),u,v)
        if j==0:x+=(1 if k in (0,3) else -1)*z.co(6,0,P,u,v)/3
        return x
    def grow(j,T,u,v):
        k,ab,ix=T;a,b=ab
        if k=='y':return y(j,ix,a,b,u,v)
        if k=='out':return z.ord_sum((*ab,u[1],v[1]),lambda s:y(j,ix,b,s,u,v) if s not in ab else F(0))
        if k=='in':return z.ord_sum((*ab,u[1],v[1]),lambda s:y(j,ix,s,a,u,v) if s not in ab else F(0))
        if k=='edge' and a>b:
            def sw(u):return u[0],13-u[1] if u[1] in (6,7) else u[1]
            return f(j,(k,(b,a),ix),sw(u),sw(v))
        return f(j,T,u,v)
    @memo(None)
    def L(j,T):
        k=(j+1)%3;w,U=form(grow,T,j,R,S);return {Ix[j][u]*len(R[k])+Ix[k][v]:w*q for u,v,q in U}
    G=[];V=[]
    for x,h in ((a,b),(b,a)):
        for s in range(12):G.append((F(1),[[('edge',(x,h),s),] for _ in range(3)]))
    T=expand_summands(3);Q=[color(T,w) for w in ((0,0,1),(0,0,2),(0,0,0))];U,chosen,H=correction7(Q);ref=colspace_same(U,Q[2]);del Q,T
    same0=defaultdict(list)
    for (j,h,c),w in ref['coefficients']:same0[j,h].append((c,F(w)*(d-8)))
    for x,h in ((a,b),(b,a)):
        for j in range(3):
            for i,(l,r) in enumerate(U):
                k0=chosen[i];left=[('y',(x,h),v) for v in sorted({p for p,q in (l,r)})];right=[('y',(x,h),v) for v in sorted({q for p,q in (l,r)})]
                F0=[None]*3;F0[j]=[(p,F(1)) for p in left];F0[(j+1)%3]=[(p,F(1)) for p in right];F0[(j+2)%3]=[(('out',(x,h),k),F(c)) for k,c in enumerate(H[0][i]) if c]+[(('in',(x,h),k),F(c)) for k,c in enumerate(H[1][i]) if c]+[(('y',(x,h),k),v) for k,v in same0[j,i]]
                V.append(F0)
        if ref['extra_rank1_pairs']:
            j,a0,b0=ref['extra'];F0=[None]*3;F0[j]=[(('y',(x,h),a0),F(1))];F0[(j+1)%3]=[(('y',(x,h),b0),F(1))];F0[(j+2)%3]=[(('y',(x,h),k),v) for k,v in same0[j,len(U)]];V.append(F0)
    A0=[[L(j,gg[0]) for j,gg in enumerate(E)] for w,E in G];A1=[]
    for E in V:
        F0=[]
        for j,Q in enumerate(E):
            v={}
            for t,q in Q:apply(L(j,t),q,v)
            F0.append(v)
        A1.append(F0)
    ledger=json.load(open(HERE.parent/'astra-B/E33-REBATE-EDGE-PAIR-ABSORPTION.json'))['records']
    B=[[u.copy()for u in T]for T in A0+A1];old0=[tuple(t)for t in A0+A1]
    h1=len(A0);delete=set();TA=set()
    def exact_pair(i,j,T,c=F(1),Z=None):
        Z=defaultdict(F)if Z is None else Z
        for (u,x),(v,y)in product(T[i].items(),T[j].items()):Z[u,v]+=c*x*y
        return Z
    for p,X in enumerate(ledger):
        q,s=(p+1)%3,(p+2)%3
        assert X['mode_repeated_pair']==[p,q]
        def index(k):return h1+18*(k//6)+6*p+k%6
        for R in X['explicit_updates']:
            a=index(R['removed_rebate']);delete.add(a)
            D=exact_pair(p,q,old0[a],F(-1))
            for k,c0 in R['edge_updates']:
                assert k not in TA
                TA.add(k);exact_pair(p,q,old0[k],F(c0),D)
                apply(old0[a][s],F(c0),B[k][s])
            for t,c0 in R['remaining_rebate_updates']:
                k=index(t);exact_pair(p,q,old0[k],F(c0),D)
                apply(old0[a][s],F(c0),B[k][s])
            assert not any(D.values()),(d,p,a)
    assert len(TA)==len(delete)==12
    Z=[B[i]for i in range(len(B))if i not in delete]
    print('physical ledger exact',len(Z),'seconds',perf_counter()-start,flush=True)
    from flint import fmpq,fmpq_mat,nmod_mat
    from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
    from F40_cross_group_rank_substitution import cols as ns_cols,rows as ns_rows,ys
    from F299_stock_268_oblique_crop_completion import merge as merge1
    D=[]
    for j in range(3):
        W=sorted({u for R in Z for u in R[j]});K=[[R[j].get(u,F(0)) for R in Z]for u in W]
        IX=pv(nmod_mat([[rational_mod(fmpq(str(x)),65521)for x in r]for r in K],65521).transpose())
        M=fmpq_mat([[str(x) for x in K[i]]for i in IX]).transpose()
        assert M.ncols()==fmpq_mat([[str(x)for x in T]for T in K]).rank()
        D.append(M.tolist())
    X=[list(u)for u in zip(*D,strict=True)];A,merge_log=merge1(X);P=[len(L[0])for L in D]
    n=len(Z)
    print('normalized 48 packet',P,'merge to',len(A),merge_log,flush=True)
    E=[]
    for j in range(3):
       k=(j+1)%3
       K=nmod_mat([[rational_mod(a*b,65521)for a,b in product(R[j],R[k])]for R in X],65521)
       H=pv(K.transpose())
       D0=fmpq_mat([[a*b for a,b in product(R[j],R[k])]for R in X])
       E.append(dict(modes=[j,k],modular_pair_rank=len(H),exact_pair_rank=D0.rank(),kernel=[i for i in range(n)if i not in H]))
    out=dict(d=d,active=len(X),factors=[[[str(x)for x in u]for u in Q]for Q in X],dims=P,after_projective_merges=len(A),merge_log=merge_log,
      pair_ranks=E,old_ledger=sorted(TA),exact_uniform_arbitrary_coefficient_identity_checks=len(delete),seconds=perf_counter()-start,scope='Physical E33 rebate + both E20 ordinary edge packets, exact preexisting 12 absorptions applied. Nonuniform sample certificate; only a new reduction after these absorptions can improve the existing E33+E20 benchmark.')
    (HERE/f'F376-E33-EDGE-REBATE-CUMULATIVE-d{d}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print({k:v for k,v in out.items()if k!='factors'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
