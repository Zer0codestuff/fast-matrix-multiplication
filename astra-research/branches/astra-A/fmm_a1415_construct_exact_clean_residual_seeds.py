"""Rebase the original exact CP through every clean slice; export compact residual seeds."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import addatom
from fmm_a1240_pole_packet_ranks import marginal_pivots,compact
from fmm_a1404_projected_physical_core_exact_seeds import project
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand

def mk(W):return {int(i):Q(z)for i,z in W.items()}
def normalize_tensor(S,d):
 return [[{r[i]:z for i,z in v.items()if i in r}for r,v in zip(d,U)]for U in S]
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())
 D=json.loads(Path('FMM-A1413-clean-slice-catalogue-new-cores-result.json').read_text())
 Z=json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text())
 S=m.evaluation(m.A['base']);F=[]
 for A in D:
    ci=A['idx'];H0=next(x for x in H if x['idx']==ci);V=next(x for x in Z if x['idx']==ci);I=H0['indices']
    X={};
    for j in I:addatom(X,S[j])
    N=marginal_pivots(X);N0=[{i:j for j,i in enumerate(r)}for r in N]
    L=normalize_tensor([S[j]for j in I],N0)
    for row in H0['pins']:
        L=project(L,row,0)
    assert expand(L)=={tuple(t):Q(z)for t,z in H0['residual']}
    R=[];st=set()
    for B in A['clean']:
        h=B['contraction'];a,b=(h+1)%3,(h+2)%3
        g=mk(B['vectors'][str(h)]);P=[mk(B['vectors'][str(j)])for j in range(3)]
        P[h]={};z=[sum(g.get(i,0)*v for i,v in W[h].items())for W in L]
        j=next(i for i,v in enumerate(z)if i not in st and v)
        v=L[j]
        P[h]={i:c/z[j]for i,c in v[h].items()};L[j]=P;st.add(j)
        for i,k in enumerate(z):
            if i!=j and k:m.add(L[i][h],P[h],-k)
    assert expand(L)=={tuple(t):Q(z)for t,z in H0['residual']}
    for h in range(3):
        F0=[mk(A0['vectors'][str(h)])for A0 in A['clean']if A0['contraction']==h]
        for j,W in enumerate(L):
            if j not in st:assert all(not sum(f.get(i,0)*v for i,v in W[h].items())for f in F0)
    Y=normalize_tensor([L[j]for j in sorted(set(range(len(L)))-st)],[{i:j for j,i in enumerate(r)}for r in V['projections']])
    Y=shorten(Y)
    print(ci,'residual seed width',len(Y),'allowance',V['allowance'],flush=True)
    F.append(dict(idx=ci,remaining=V['shape'],allowance=V['allowance'],
                  terms=[[[[i,str(z)]for i,z in W.items()]for W in U]for U in Y]))
 with Path('FMM-A1416-exact-clean-residual-seeds-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
