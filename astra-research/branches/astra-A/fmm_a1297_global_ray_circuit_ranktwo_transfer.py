"""Global fixed-ray transfers of one rank-two packet; exact finite local pencil palettes."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,math,sys
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1296_global_ray_circuit_rankone_transfer import groups
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def rows(M):
    D=co.defaultdict(dict)
    for k,v in M.items():D[k//36][k%36]=v
    return dict(D)
def cols(M):
    D=co.defaultdict(dict)
    for k,v in M.items():D[k%36][k//36]=v
    return dict(D)
def rank(M):return len(pivots(rows(M).values()))
def matrix(Z):
    A={}
    for U,V in zip(Z['u'],Z['v']):m.add(A,outer(U,V),1)
    return A
def palette(M,K,r):
    for t in (1,2,3):
        A=M.copy();m.add(A,K,t)
        Ri=list(pivots(cols(A).values()))
        if len(Ri)<=r:continue
        Ri=Ri[:r+1]
        Ci=list(pivots(rows({j:v for j,v in A.items()if j//36 in Ri}).values()))
        assert len(Ci)==r+1
        z=sp.Symbol('z');P=sp.Poly(sp.Matrix([[sp.Rational(M.get(36*i+j,0))+z*sp.Rational(K.get(36*i+j,0))for j in Ci]for i in Ri]).det(),z,domain=sp.QQ)
        assert not P.is_zero and P.degree()<=2 and P.nth(0)==0
        out=[Q(0)]
        for t in sp.ground_roots(P,z):
            if t:
                B=M.copy();m.add(B,K,Q(t))
                if rank(B)<=r:out.append(Q(t))
        return out
    return None
def sums(G,K,L,omit=False):
    for X in it.product(*(V for i,V,D in L)):
        R={};A={}
        for (i,V,D),t in zip(L,X):
            if t:m.add(R,D,-t if omit else t);A[i]=t
        if not omit:z=tuple(sorted(R.items()))
        else:z=R
        yield z,A
def solve(G,P,s,j,limit=20000):
    F=[i for i,V in enumerate(P)if i!=s and V is None];Q0=pivots(G[i]['ray']for i in F)
    D=residue(G[s]['ray'],Q0)
    L=[(i,V,residue(G[i]['ray'],Q0))for i,V in enumerate(P)if i!=s and V is not None and len(V)>1]
    if not D:
        w=coordinate_target([G[i]['ray']for i in F],G[s]['ray']);assert w is not None
        return {s:Q(-1),**{F[i]:v for i,v in w.items()}},len(F),len(L)
    x=len(L)//2
    if max(math.prod(len(V)for _,V,_ in L[:x]),math.prod(len(V)for _,V,_ in L[x:]))>limit:
        return None,len(F),len(L)
    A={}
    for z,a in sums(G,K=None,L=L[:x]):A.setdefault(z,a)
    for X,b in sums(G,K=None,L=L[x:],omit=True):
        m.add(X,D,1);z=tuple(sorted(X.items()))
        if z in A:
            c={**A[z],**b};Y=G[s]['ray'].copy()
            for i,t in c.items():m.add(Y,G[i]['ray'],-t)
            w=coordinate_target([G[i]['ray']for i in F],Y)
            assert w is not None
            return {s:Q(-1),**c,**{F[i]:v for i,v in w.items()}},len(F),len(L)
    return None,len(F),len(L)
def materialize(S,G,w,K,h):
    a,b=(h+1)%3,(h+2)%3;R=[]
    for i,E in enumerate(G):
        if i not in w:R.extend(S[j]for j in E['i']);continue
        M=matrix(E);m.add(M,K,w[i])
        for U,V in matrix_decomp(rows(M)):
            F=[{}, {}, {}];F[h]=E['ray'];F[a]=U;F[b]=V;R.append(F)
    m.brent(R)
    return R
def trial(S,h,label):
    G=groups(S,h);Mat=list(map(matrix,G));Hs=[]
    for s,Z in enumerate(G):
        for a,b in it.combinations(range(len(Z['i'])),2):
            K=outer(Z['u'][a],Z['v'][a]);m.add(K,outer(Z['u'][b],Z['v'][b]),1)
            assert rank(K)==2
            P0=[palette(M,K,len(Y['i']))if i!=s else [Q(-1)] for i,(M,Y)in enumerate(zip(Mat,G))]
            c,f,n=solve(G,P0,s,Z['i'])
            H=dict(source_group=Z['i'],selected=[Z['i'][a],Z['i'][b]],free=f,finite=n,win=bool(c))
            if c:
                R=materialize(S,G,c,K,h)
                H.update(length=len(R),update=[[i,str(v)]for i,v in c.items()])
                m.dump_tape(f'A1236/common-ranktwo-transfer-{label}-{h}-{s}-{a}-{b}-exact-{len(R)}.json',R,H.copy())
                print('exact',label,h,H,flush=True)
                if len(R)<=152:raise SystemExit('verified 152 or below')
            Hs.append(H)
    print(label,h,'source packets',len(Hs),'some free',sum(Z['free']>0 for Z in Hs),'max free',max((Z['free']for Z in Hs),default=0),'success',sum(Z['win']for Z in Hs),flush=True)
    return Hs
def main():
    H=[]
    for f in sorted(Path('A1236').glob('full-cleanup-boundary-*-exact-154.json')):
        if sys.argv[1:]and not any(f'-{j}-'in f.stem for j in sys.argv[1:]):continue
        S=load(f)
        for h in range(3):H.append(dict(source=str(f),h=h,cases=trial(S,h,f.stem)))
    if not sys.argv[1:]or'portal' in sys.argv[1:]:
        S=m.evaluation(m.A['base'])
        for h in range(3):H.append(dict(source='portal',h=h,cases=trial(S,h,'portal')))
    with Path('FMM-A1297-global-ray-circuit-ranktwo-transfer-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
