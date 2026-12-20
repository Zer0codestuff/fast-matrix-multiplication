"""Half-colour E33 reduction specific to the C-only odd star chart."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product, permutations
from random import Random
from sympy import Matrix
import json
from E33_bulk_trace_evaluator import pinned
from regroup_E35_band_matched import leaves

HERE=Path(__file__).resolve().parent
Q=json.loads((HERE.parent/'astra-E/E33-bulk-trace-expansion.json').read_bytes())
K=tuple(product(range(4),range(4),range(2)))
def colour(i,k):
    return ({k%2:1 if k<2 else -1}if i==2 else {k:1})
def vals(i,U):
    A=defaultdict(int)
    for k in U:
        for j,c in colour(i,k).items():A[j]+=c
    return {j:c for j,c in A.items()if c}
def sides(j,k):
    aa,bb,mode,u=Q['repeated_pair_templates'][k]
    return vals(j,(u,) if mode=='row' else aa),vals((j+1)%3,bb if mode=='row' else (u,))
def vec(j,k,d):
    L=[{}, {}, {}];L[j],L[(j+1)%3],L[(j+2)%3]=*sides(j,k),colour((j+2)%3,d)
    return Matrix([L[0].get(i,0)*L[1].get(h,0)*L[2].get(c,0)for i,h,c in K])
def solve():
    want=Matrix.zeros(32,1)
    for (j,k,c),v in Q['same_edge_representation']['coefficients']:
        want+=int(v)*vec(j,k,c)
    tags=[];V=[]
    for j,k in product(range(3),range(6)):
        if (j==0 and k%3==2) or (j==1 and k%3!=2):continue
        for c in range(2 if (j+2)%3==2 else 4):tags.append((j,k,c));V.append(vec(j,k,c))
    A=Matrix.hstack(*V);x,Z=A.gauss_jordan_solve(want);x=x.subs(dict.fromkeys(Z,0));assert A*x==want
    return [(J,str(v))for J,v in zip(tags,x)if v],A.rank()

def evaluate(X,D):
    # Matrix M_(2m,2m,m): A is 2m x 2m, masked diagonal vertex
    # blocks; summing the duplicate C rows folds B to 2m x m; C is m x 2m.
    m=len(X[0][0]);V=range(m);q=F(0)
    for i,j,k in product(V,repeat=3):
      if len({i,j,k})<3:continue
      for a,b in product(range(2),repeat=2):
        q+=(-1)**(a+b)*X[0][2*a+b][i][j]*(X[1][2*b][j][k]+X[1][2*b+1][j][k])*X[2][a][k][i]
    E={tuple(k):F(v)for k,v in D}
    row=[[[sum(r)for r in W]for W in F0]for F0 in X]
    col=[[[sum(W[i][j]for i in V)for j in V]for W in F0]for F0 in X]
    for j,k in product(range(3),range(6)):
      if (j==0 and k%3==2) or (j==1 and k%3!=2):continue
      a,b=sides(j,k);h,t=(j+1)%3,(j+2)%3
      for x,y in permutations(V,2):
        A=sum(v*X[j][c][x][y]for c,v in a.items());B=sum(v*X[h][c][x][y]for c,v in b.items())
        e,f=(Z[k]for Z in Q['two_rebate_output_matrices'])
        C=sum(e[c]*(row[t][c][y]-X[t][c][y][x])+f[c]*(col[t][c][x]-X[t][c][y][x])for c in range(4))
        C+=(m-2)*sum(E.get((j,k,c),0)*X[t][c][x][y]for c in range(2 if t==2 else 4))
        q+=A*B*C
    return q

def check_sinks(d):
    from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
    from complete_fmm_crop import rows
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,))
    tags=[t for _,V in trace(raw_module(n,False),d) for t in V];idx={g:k for k,g in enumerate(tags)}
    T,O=build_map(n,2,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),free_gamma=True)
    U=rows(T);v={}
    for i,j in permutations(range(1,d-1),2):
      k=next(a for a in range(1,d-1)if a!=i and a!=j);j0=d+j
      for slot,b in ((0,d),(8,0)):
        f=U(O[idx['edge',(i,j),slot]])
        assert not f.get(T.n-1,0) # free Gamma cancels identically
        z=f.get(j0*(2*d)+i+b,0)-f.get(j0*(2*d)+k+b,0)
        assert z,(d,i,j,k,b,slot);v[slot]=str(z)
    return dict(d=d,tested=2*(d-2)*(d-3),last=v)

def edge_ledger():
    from E35_triangle_star_weaker_symbolic_pairs import val
    # r3 pairs: E33 row components are independent but their sum on
    # each color half is the existing projected native edge pair.
    E=[]
    for j,k,h,native,legs in ((0,0,1,8,(0,1)),(0,3,4,0,(0,1)),(2,0,1,6,(2,0)),(2,3,4,1,(2,0))):
        def pair(a,b):return {(x,y):u*v for x,u in a.items()for y,v in b.items() if u*v}
        X=defaultdict(int)
        for t in (k,h):
            for key,v in pair(*sides(j,t)).items():X[key]+=v
        # The four fixed dyads follow by literal substitution in the
        # same raw edge recipes; record their color signatures.
        t=('edge',(0,1),native)
        V=[]
        for phase in legs:
            Z=val('00' if phase==2 else 'free',t,phase)
            assert all(len(q)==3 and q[1:]==(0,1)for q in Z),(t,phase,Z)
            V.append({q[0]:v for q,v in Z.items()})
        W=pair(*V);assert X==W or dict(X)=={q:-v for q,v in W.items()},(t,X,W)
        E.append(dict(repeated_phase=j,slots=[k,h],native_recipient=native,recipient_legs=legs,unscaled_pair=[(a,b,v) for (a,b),v in sorted(X.items())if v]))
    assert len({r['native_recipient']for r in E})==4
    return E


def run():
    D,r=solve();ledger=edge_ledger();guards=[check_sinks(d)for d in (5,8,12,16)];print('repeat12 exact 32 coefficients rank',r,D,guards,flush=True)
    rr=Random(31121);tests=[]
    for m in range(3,10):
        for j in range(3):
            X=[[[[F(rr.randrange(-7,8),rr.randrange(1,7))if i!=k else F(0) for k in range(m)]for i in range(m)]for c in range(4 if a!=2 else 2)]for a in range(3)]
            X[2].extend(-Matrix(W)for W in X[2][:2]);X[2][2:]=[W.tolist()for W in X[2][2:]]
            A=evaluate(X,D);B=pinned(X);assert A==B,(m,j,A,B)
        tests.append(dict(m=m,test_exact_rational=3))
    L=leaves();R=[];R8=[]
    for m in range(4,49):
        a,b=L[m,m,m],L[m,2*m,2*m];old=14*m*(m-1)*(m-2)//6;raw=min(4*a,b);z=raw+12*m*(m-1)
        z8=raw+8*m*(m-1)
        if z8<old:R8.append(dict(m=m,rank=z8,old=old,gain=old-z8,core=raw,square=a,rectangular=b))
        if z<old:R.append(dict(m=m,rank=z,old=old,gain=old-z,core=raw,square=a,rectangular=b))
    J=dict(repeat_per_directed_arc=12,repeat_phases=(4,2,6),same_edge_coefficients=D,same_edge_linear_rank=r,exact_independent_rational_tests=tests,first_scoped_wins=R,merged_existing_edge_cost=8,edge_ledger=ledger,sink_guards=guards,first_edge_merged_scoped_wins=R8,scope='independent half-color C projection alone; compares face aggregate against 14 per unordered triple after exact C-only face pivots, before generic global recompression; no unmasked frontier claim')
    Path('B-E35-CSTAR-HALF-COLOUR-NONLOCAL-BULK-EXACT.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('first_scoped_wins','first_edge_merged_scoped_wins')else v[:8]for k,v in J.items()},flush=True)
if __name__=='__main__':run()
