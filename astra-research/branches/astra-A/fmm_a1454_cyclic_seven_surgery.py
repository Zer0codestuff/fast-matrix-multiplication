"""Lift the three dense scalar terms and isolate seven physical rank-one terms of the width21 core."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import addatom
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul,marginal_pivots
from fmm_a1245_portal_jet_rank_cleanup import tensor
def expand(S):
    X={}
    for F in S:addatom(X,F)
    return X
def lift_basis(X,h):
    L=co.defaultdict(dict)
    for t,v in X.items():L[t[(h+1)%3],t[(h+2)%3]][t[h]]=v
    return list(pivots(L.values()).values())
def compact_atoms(S,I):
    return [[[[k,str(A[h][i])]for k,i in enumerate(P)if i in A[h]]for h,P in enumerate(I)]for A in S]
def main():
 H=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
 D=next(a for a in json.loads(Path('FMM-A1426-dense-rankone-scalar-block-peeling-result.json').read_text())if a['idx']==1)
 S=m.evaluation(m.A['base']);X=expand(S[i]for i in H['small']);P=marginal_pivots(X);Z=[];X0=X.copy()
 for R in D['pins']:
    A=[]
    for h,W in enumerate(R['terms']):
        E=lift_basis(X,h)
        B=[{j:V[k]for j,k in enumerate(P[h])if k in V}for V in E]
        y=coordinate_target(B,{i:Q(v)for i,v in enumerate(W)if Q(v)});assert y is not None
        a={}; 
        for i,v in y.items():m.add(a,E[i],v)
        A.append(a)
    for h,w in R['duals']:
        u={j:Q(v)for j,v in zip(P[h],w)if Q(v)};C=co.defaultdict(Q)
        for t,v in X.items():C[t[(h+1)%3],t[(h+2)%3]]+=v*u.get(t[h],0)
        E={t:v for t,v in C.items()if v}
        c=sum(v*u.get(j,0)for j,v in A[h].items());assert c
        assert E=={(i,j):c*a*b for i,a in A[(h+1)%3].items()for j,b in A[(h+2)%3].items()}
    addatom(X,A,-1);Z.append(A)
    P=[[P[h][i]for i in J]for h,J in enumerate(R['projection'])]
 assert expand(Z)=={t:z for t in (X.keys()|X0.keys())if (z:=X0.get(t,0)-X.get(t,0))}
 W=[*Z,*(S[i]for i in H['extra'])];V=expand(W)
 I=marginal_pivots(V);F,d=compact(V)
 assert all(len(q)==len(set(q))for q in I)
 lb,prop=commutator(F,d,8);K=[]
 for h in range(3):
    for p in range(1,d[h]):
        r,z=koszul(F,d,h,p);K.append([h,p,r,z]);lb=max(lb,r)
 print('tail shape',d,'lb',lb,'comm',prop,'stock scalars lifted',Z,'margin',I,flush=True)
 V0,D0=compact(X)
 for h in range(3):
    A=lift_basis(X,h);B=lift_basis(V,h);C=list(pivots([*A,*B]).values())
    print('margin',h,'core',len(A),'tail',len(B),'union',len(C),'intersection',len(A)+len(B)-len(C),flush=True)
 m.dump_tape('FMM-A1454-cyclic-seven-surgery-result.json',W,dict(d=d,lb=lb,comm=prop,koszul=K,shape_core=D0,compact=compact_atoms(W,I),tail_tensor=[[t,str(z)]for t,z in F.items()],core_physical=[[t,str(z)]for t,z in X.items()]))
if __name__=='__main__':main()
