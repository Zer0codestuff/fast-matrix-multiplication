"""Exact side-robust rank >=10 under the two-line bridge perturbation envelope."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots,commutator,koszul
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text())
 K=json.loads(Path('FMM-A1480-protected-rankone-slices-result.json').read_text())
 W={15:Q(1),20:Q(1)};Z=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];X=tensor(A);U,d=compact(X);P=marginal_pivots(X);C=[];bounds=[]
    V=[{int(k):Q(q)for k,q in E[i]['part'][h].items()}for h in range(3)]
    H=[sp.Matrix([[W.get(j,0)for j in P[h]],[V[h].get(j,0)for j in P[h]]])for h in range(3)]
    Q0=[F.nullspace()for F in H]
    R=[]
    for p0 in K[i]['clean']:
        h=p0['h'];F={int(g):sp.Matrix([sp.Rational(u.get(str(j),0))for j in range(7)])for g,u in p0['vectors'].items()}
        assert not any(H[h]*F[h])
        a,b=(h+1)%3,(h+2)%3;A=sp.zeros(7)
        for t,z in U.items():A[t[a],t[b]]+=z*F[h][t[h]]
        assert A==F[a]*F[b].T and A.rank()==1
        killed=[g for g in (a,b)if all(not w.dot(F[g])for w in Q0[g])]
        print(i,h,killed,flush=True)
        R.append(dict(h=h,killed=killed))
        C.append((h,F))
    assert len(C)==3 and len({h for h,F in C})==3
    for (h,A),(g,B)in it.permutations(C,2):assert not A[h].dot(B[h])
    Y={t:sp.Rational(v)for t,v in U.items()}
    for h in range(3):Y=project(Y,h,Q0[h])
    Y,d=compact({t:Q(v)for t,v in Y.items()});r,c=commutator(Y,d,10)
    r=max([r,*(koszul(Y,d,g,p)[0]for g in range(3)for p in range(1,d[g]))])
    assert r>=7
    print(i,'three clean simultaneous',R,'protected shape',d,'protected rank lower',r,flush=True)
    Z.append(dict(side=i,arbitrary_pure_two_line_perturbation_preserves_rank_at_least=(3+r if all(a["killed"]for a in R)else None),clean=R,shape=d,protected_rank=r))
 with Path('FMM-A1481-double-bridge-protected-rank10-result.json').open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
