"""Integrate straight escape tangents exactly and check every finite rational contact/pair singularity."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten
from fmm_a1454_cyclic_seven_surgery import lift_basis
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import quotient,square,rankf,contact_parameters
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1239_portal_laurent_pole_packets import addatom
def lift(H,S,W):
    C=tensor(S);P=H['tangent']['basis_P'];Z={}
    for i,v in W:
        j,g,q=H['tangent']['variables'][i];Z.setdefault(j,[{}, {}, {}])[g][q]=Q(v)
    X={}
    for h in range(3):
        F=lift_basis(C,h);D=[{j:W[k]for j,k in enumerate(P[h])if k in W}for W in F]
        for j,V in Z.items():
            W=V[h]
            if not W:continue
            u=coordinate_target(D,W);assert u is not None
            B={}
            for i,z in u.items():m.add(B,F[i],z)
            X.setdefault(j,[{}, {}, {}])[h]=B
    return X
def coefs(S,D):
    R=[{}for _ in range(4)]
    for j,F in enumerate(S):
        O=D.get(j,[{}, {}, {}])
        for h in it.product(range(2),repeat=3):
            addatom(R[sum(h)],[O[g]if h[g]else F[g]for g in range(3)])
    assert not R[1]
    return R
def eval_curve(S,D,t):
    T=[[F.copy()for F in A]for A in S]
    for j,U in D.items():
        for h,V in enumerate(U):m.add(T[j][h],V,t)
    return [A for A in T if all(A)]
def main():
 H0,S0=__import__('fmm_a1445_exact_finite_flip_breakpoints',fromlist=['read']).read('FMM-A1457-full-r153-core-variant-0.json');other=S0[:-21]
 rec=[];seen=set();best=21
 for n in range(1,5):
    H=json.loads(Path(f'FMM-A1466-rank22-exact-tangent-seed-{n}.json').read_text())
    S=[[{i:Q(v)for i,v in W}for W in F]for F in H['formula']]
    D=[lift(H,S,W)for W in H['tangent']['kernel']]
    for j,A in enumerate(D):
        R=coefs(S,A)
        if any(R[2:]):
            print(n,j,'nonlinear',len(R[2]),len(R[3]),flush=True)
            rec.append(dict(seed=n,direction=j,quadratic=len(R[2]),cubic=len(R[3])));continue
        X=set();C=[]
        for h in range(3):
            A0,I=quotient(S,A,h)
            if I:
                f=square(A0,len(I));assert f.nth(0)
                V=[]
                for G,e in f.factor_list()[1]:
                    r=rankf(A0,G);V.append((str(G.as_expr()),e,r,len(I)))
                    if G.degree()==1:X.add(Q(-G.nth(0)/G.nth(1)))
            else:V=[]
            D0=contact_parameters(S,A,h);X.update(D0)
            C.append(dict(mode=h,ell=I,det_factors=V,contacts={str(t):U for t,U in D0.items()}))
        Y=[]
        for t in sorted(X|{Q(1),Q(-1)}):
            if not t:continue
            F=eval_curve(S,A,t);assert tensor(F)==R[0]
            V=shorten(F)
            assert tensor(V)==R[0]
            Y.append([str(t),len(V)])
            q=factor_key(V)
            if len(V)>21 or q in seen:continue
            seen.add(q);assert m.brent([*other,*V])==36**3
            if len(V)<best:
                best=len(V);print('RANK IMPROVEMENT',best,n,j,t,flush=True)
            m.dump_tape(f'FMM-A1467-exact-seed-{n}-line-{j}-endpoint-{len(seen)}-rank-{len(other)+len(V)}.json',[*other,*V],dict(source=n,direction=j,param=str(t),local_rank=len(V)))
        print(n,j,'straight exact line',C,'endpoints',Y,flush=True)
        rec.append(dict(seed=n,direction=j,curve=C,rank=Y,
                        coordinates={i:[{j:str(v)for j,v in W.items()}for W in U]for i,U in A.items()}))
 with Path('FMM-A1467-rank22-exact-curves-endpoints-result.json').open('x')as file:json.dump(dict(seeds=rec,best=best),file,indent=2)
if __name__=='__main__':main()
