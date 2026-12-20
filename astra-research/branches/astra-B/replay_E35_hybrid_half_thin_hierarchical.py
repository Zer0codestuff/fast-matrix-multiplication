"""Low-memory exact composition: hybrid A half colour and C triangular colour."""
import argparse,gzip,json,sys,hashlib,time
from pathlib import Path
from itertools import product,permutations,combinations
from random import Random
from fractions import Fraction as F
from sympy import Matrix
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace,drops
from E35_even_gauge_control_materialize import basis
from compile_E35_punctured_band_cost import substitute
from evaluate_mod_fmm import clone
from install_E51_column_aggregate import load,read
from compare_Cstar_hybrid_macro_splits import plan,L,r1
from certify_E35_Cstar_hybrid_colour import valid_formulas

def sparse(U):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in U.tolist()]
def compile0(d,m):
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));S=tuple(S);V=tuple(range(1,m+1));assert m<=d-2
    def a0(Q,k,x):return Matrix([[dict(Q[x]).get(i,0)for i in range(S[k])]])
    RA=Matrix.vstack(*(a0(P,0,i)+a0(P,0,d+1+i)for i in V))
    RC=Matrix.vstack(*(a0(P,2,i)+a0(P,2,d+1+i)for i in V))
    TC=Matrix.vstack(*(a0(Q,0,i)-a0(Q,0,d+1+i)for i in V))
    WA=Matrix.vstack(*(a0(Q,1,(d+1)*c+i)for i in V for c in (0,1)))
    assert not any(RA*TC.T)
    K=set(range(m));J=set(range(m,2*m))
    GG=[basis(RA,TC,K,J),basis(Matrix.zeros(0,S[1]),WA,set(),set(range(2*m))),basis(RC,Matrix.zeros(0,S[2]),K,set())]
    H0=[T.inv().T for T in GG];G,H=list(map(sparse,GG)),list(map(sparse,H0))
    M=[{a*S[1]+b for a in K for b in range(2*m)},set(),{a*S[0]+b for a in K for b in J}]
    tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A)
    old=drops(d,(0,),True);assert set(old)<=set(tags) and len(tags)-len(old)==r1(d)
    cut=set()
    for Z in combinations(V,3):
      for W in (Z,Z[::-1]):
        cut.update(('cube',W,b)for b in (0,1))
        cut.update(('tri',W[k:]+W[:k],b)for k,b in product(range(3),(0,1)))
    assert not cut&old and len(cut)==16*m*(m-1)*(m-2)//6
    extra={('edge',(i,j),k)for i,j in permutations(V,2)for k in (1,5,6,9)}|{('vert',(i,),k)for i in V for k in (0,1,3,4)}
    assert len(extra-old)==4*m*m-2 and not (extra&cut)
    rawold=set(old);old|=extra
    E=tuple(('edge',(i,j),k)for i,j in permutations(V,2)for k in (8,0,7,2))
    assert len(set(E))==4*m*(m-1)and not any(g in old|cut for g in E)
    keep=[g for g in tags if g not in old|cut]
    return S,V,M,GG,G,H,Fill,tags,old,cut,keep,E

_TAPES={}

def modular(d,m,compiled,p,seed):
    S,V,M,GG,G,H,Fill,tags,old,cut,keep,E=compiled;n=2*d+1;P,Q=rebase(n)
    rng=Random(seed);Z=(0,0,0,0)
    def add(A,B):return tuple((a+b)%p for a,b in zip(A,B))
    def neg(A):return tuple(-a%p for a in A)
    def sub(A,B):return add(A,neg(B))
    def mul(A,B):return tuple((A[i]*B[j]+A[i+1]*B[j+2])%p for i in (0,2)for j in (0,1))
    def accum(U):return __import__('functools').reduce(add,U,Z)
    def tr3(A,B,C):
        T=mul(mul(A,B),C);return (T[0]+T[3])%p
    def sc(A,c):return tuple(v*c%p for v in A)
    raw=[tuple(Z if i in M[k]else tuple(rng.randrange(p)for _ in range(4))for i in range(S[k]*S[(k+1)%3]))for k in range(3)]
    base=0;met=[];outs=[];tape=[];k0=len(tags)
    for k in range(3):
        j=(k+1)%3
        key=(d,m,k)
        if key not in _TAPES:
            X=[tuple((a*S[j]+b,x*y)for a,x in G[k][i]for b,y in H[j][r]if a*S[j]+b not in M[k])for i,r in product(range(S[k]),range(S[j]))]
            T,O,Y=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V)
            T,O=substitute(T,[*O,*Y.values()],S[k]*S[j],X)
            _TAPES[key]=T,O,tuple(Y)
        T,O,Y=_TAPES[key];T,O=clone(T,O,p);tape.append(len(T.code))
        z=list(zip(*(T.evaluate(v,O)for v in zip(*raw[k]))))
        outs.append(dict(zip(tags,z[:k0])));met.append(dict(zip(Y,z[k0:])))
    for g in old:assert any(A[g]==Z for A in outs),g
    for g in tags:
        base=(base+tr3(*(A[g]for A in outs)))%p
    target=sum(tr3(raw[0][i*S[1]+j],raw[1][j*S[2]+k],raw[2][k*S[0]+i])for i,j,k in product(*map(range,S)))%p
    assert target==base,(d,m,p,'stock')
    def y(a,k,i,j):return met[a][k,i,j]
    for i,j in permutations(V,2):
        for q in (0,1):assert add(y(0,q,i,j),y(0,2+q,i,j))==Z
        assert accum(y(2,k,i,j)for k in range(4))==Z
    E0,R0,W0,_=valid_formulas();Z0=[*E0,*R0];same={(q,k):F(w)for q,k,w in W0}
    path,=Path.cwd().glob(f'{m}x{m}x{m}_m*_Q_B-CSTAR-CANONICAL-DIAGONAL-INNER-PROJECTION.txt.gz')
    with gzip.open(path,'rt')as f:S0,n0=load(f);U=list(map(read,f));assert S0==(m,m,m) and n0==len(U)
    value=0
    for b in (0,1):
        AA=[y(0,b,i,j)if i!=j else Z for i,j in product(V,repeat=2)]
        BB=[add(y(1,2*b,i,j),y(1,2*b+1,i,j))if i!=j else Z for i,j in product(V,repeat=2)]
        CC=[add(y(2,0,i,j),y(2,1,i,j))if i!=j else Z for i,j in product(V,repeat=2)]
        for w,Y in U:
            z=tuple(accum(sc(W[i],c)for i,c in Y0)for W,Y0 in zip((AA,BB,CC),Y))
            value=(value+tr3(*z)*w.numerator*pow(w.denominator,-1,p)*(-1)**b)%p
    Ed=set(E)
    for g in keep:
        if g not in Ed:value=(value+tr3(*(A[g]for A in outs)))%p
    def terms(a,U,i,j):return accum(sc(y(a,b,i,j),v)for b,v in U.items())
    count_edges=0
    for i,j in permutations(V,2):
      N=tuple(k for k in V if k!=i and k!=j)
      for t,(a,u,x,g,h)in enumerate(Z0):
        b,c=(a+1)%3,(a+2)%3
        U0=terms(a,u,i,j);V0=terms(b,x,i,j)
        W=accum(terms(c,g,j,z)for z in N)
        W=add(W,accum(terms(c,h,z,i)for z in N))
        W=add(W,accum(sc(y(c,k,i,j),len(N)*w.numerator*pow(w.denominator,-1,p))for (q,k),w in same.items()if q==t))
        if t<4:
            tag=('edge',(i,j),(8,0,7,2)[t]);sign=(-1)**t
            assert outs[a][tag]==sc(U0,sign)and outs[b][tag]==V0,(t,i,j)
            U0=outs[a][tag];W=add(outs[c][tag],sc(W,sign));count_edges+=1
        Y=[Z,Z,Z];Y[a],Y[b],Y[c]=U0,V0,W
        value=(value+tr3(*Y))%p
    assert value==target,(d,m,p,'nonlocal',value,target)
    return dict(field=p,seed=seed,block_size=2,scalar_reference=target,tape_nodes=tape,inner_rank=n0,processed_edge_sink_pairs=count_edges)

def run(d,m=12):
    t0=time.monotonic();D=compile0(d,m);S,V,M,GG,*_=D;t=[]
    for p,s in ((65521,41791),(65519,50981),(65497,50987)):
        A=modular(d,m,D,p,s);t.append(A);print(A,flush=True)
    split,W=plan(d,m);base=L[S];inner=t[0]['inner_rank'];assert all(w['inner_rank']==inner for w in t)
    _,_,_,_,_,_,_,tags,old,cut,K,E=D
    r=len(K)+2*inner+5*m*(m-1)
    J=dict(shape=S,d=d,m=m,rank=r,raw_unprojected=r1(d),baseline_macro_partition=split,ordinary=base,scoped_masked_gain=min(split,base)-r,ordinary_split=W,base_tag_count=len(tags),zero_prototype_omissions=len(old),angular_removed=len(cut),updated_existing_edges=len(E),core_rank=2*inner,new_rebates=5*m*(m-1),physical_holes=[sorted(a)for a in M],greedy_dual_basis=[[[str(t)for t in row]for row in T.tolist()]for T in GG],three_integrated_noncommuting_traces=t,scope='hierarchical exact proof and executable recipe, plus three noncommuting integrated traces, not full flattened physical Brent; matched optimum only across 23 macro sub-box partitions and given ordinary palette',seconds=time.monotonic()-t0)
    out=f'{S[0]}x{S[1]}x{S[2]}_m{r}_Q_B-E35-HYBRID-HALF-THIN-NONLOCAL-m{m}-HIERARCHICAL.json'
    Path(out).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('greedy_dual_basis','physical_holes','ordinary_split')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 11)
