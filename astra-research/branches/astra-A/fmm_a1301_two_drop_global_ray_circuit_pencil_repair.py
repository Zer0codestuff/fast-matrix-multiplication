"""Two rank-two block drops along arbitrary short output circuits, not preset rank-two updates."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,sys
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1296_global_ray_circuit_rankone_transfer import groups
from fmm_a1297_global_ray_circuit_ranktwo_transfer import matrix,rows,cols,rank,materialize
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
def circuits(G,i,j):
    C=[F['ray']for F in G];A=[C[i],C[j]];P=pivots(A);assert len(P)==2
    R=co.defaultdict(list);L=[]
    for k,Y in enumerate(C):
        if k in (i,j):continue
        X=residue(Y,P)
        if not X:L.append((k,))
        else:R[m.ray(X)].append(k)
    for K in R.values():
        L.extend(it.combinations(K,2))
    E=[]
    for U in L:
        I=[i,j,*U];D=dependencies([C[k]for k in I])[1]
        for W in D:
            if len(W)==len(I):
                c=W[0];E.append({k:W[r]/c for r,k in enumerate(I)})
    return E
def lin_minor(N,H,r):
    # All minor constraints are affine linear in entries of a rank-1 R:
    # complementary cofactors compute the exact single-update term.
    cv=co.defaultdict(dict);cu=co.defaultdict(dict)
    for k,V in enumerate([N,*H]):
        for i,W in cols(V).items():cv[k,i]=W
        for i,W in rows(V).items():cu[k,i]=W
    I=list(pivots(cv.values()));J=list(pivots(cu.values()))
    q=r+1;R=set()
    for U,V in it.product(it.combinations(I,q),it.combinations(J,q)):
        M=[[N.get(36*i+j,0)for j in V]for i in U]
        def det(A):
            if not A:return Q(1)
            return sum((-1)**i*a*det([V[:i]+V[i+1:]for V in A[1:]])for i,a in enumerate(A[0])if a)
        a=det(M)
        C=[[(-1)**(u+v)*det([[N.get(36*i+j,0)for j in V if j!=V[v]]for i in U if i!=U[u]])for v in range(q)]for u in range(q)]
        Z=[sum(C[u][v]*W.get(36*i+j,0)for u,i in enumerate(U)for v,j in enumerate(V))for W in H]
        E=[*Z,-a]
        if any(E):
            c=next(t for t in E if t);R.add(tuple(t/c for t in E))
    return list(R)
def quick_roots(N):
    if not N:return []
    U=sp.Matrix([x[:4]for x in N]);V=sp.Matrix([x[4]for x in N])
    try:r,p=U.gauss_jordan_solve(V)
    except ValueError:return []
    if not len(p):
        return [tuple(map(Q,r))] if r[0]*r[3]==r[1]*r[2] else []
    t=p[0];P0=[Q(-2),Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1),Q(2)]
    out=[]
    for Y in it.product(P0,repeat=len(p)-1):
        H=r.subs(dict(zip(p[1:],Y)))
        T=sp.Poly(H[0]*H[3]-H[1]*H[2],t,domain=sp.QQ)
        if T.is_zero:z=[0]
        else:z=list(sp.ground_roots(T,t))
        for a in z:
            W=tuple(map(Q,H.subs(t,a)))
            out.append(W)
    return list(set(out))
def test(S,G,M,h,label):
    C=co.Counter();found=[]
    I=[i for i,F in enumerate(G)if len(F['i'])==2]
    for i,j in it.combinations(I,2):
        for W in circuits(G,i,j):
            C['circuits']+=1
            q=W[j];A=M[j].copy();m.add(A,M[i],-q)
            r=rank(A);C[f'pencil_rank_{r}']+=1
            if r>2:continue
            if r<2:
                C['degenerate_rank_lt2_unsearched']+=1;continue
            U=matrix_decomp(rows(A));assert len(U)==2
            E=[outer(U[i][0],U[j][1])for i,j in it.product(range(2),repeat=2)]
            L=[(Q(1),Q(0),Q(0),Q(1),-1/q)]
            for k,v in W.items():
                if k in (i,j):continue
                N=M[k].copy();m.add(N,M[i],-v)
                L.extend(lin_minor(N,[{q:t*v for q,t in B.items()}for B in E],len(G[k]['i'])))
            for X in quick_roots(L):
                B={}
                for c,Z in zip(X,E):
                    if c:m.add(B,Z,c)
                assert rank(B)==1
                K=B.copy();m.add(K,M[i],-1)
                R=materialize(S,G,W,K,h)
                assert len(R)<=len(S)-2
                d=dict(source=label,bank=h,targets=[G[i]['i'],G[j]['i']],ray_circuit=[[l,str(v)]for l,v in W.items()],
                       replacement_rankone=[[i,str(v)]for i,v in B.items()],terms=len(R))
                found.append(d);print('exact',d,flush=True)
                m.dump_tape(f'A1236/two-drop-ray-circuit-{label}-{h}-{i}-{j}-{len(found)}-exact-{len(R)}.json',R,d.copy())
                if len(R)<=152:raise SystemExit('verified 152 or below')
    print(label,h,dict(C),'found',len(found),flush=True)
    return dict(label=label,h=h,counts=dict(C),found=found)
def main():
    H=[]
    for f in sorted(Path('A1236').glob('full-cleanup-boundary-*-exact-154.json')):
        if sys.argv[1:]and not any(f'-{j}-'in f.stem for j in sys.argv[1:]):continue
        S=load(f)
        for h in range(3):
            G=groups(S,h);H.append(test(S,G,list(map(matrix,G)),h,f.stem))
    with Path('FMM-A1301-two-drop-global-ray-circuit-pencil-repair-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
