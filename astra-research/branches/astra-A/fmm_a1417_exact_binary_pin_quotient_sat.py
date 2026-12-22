"""Finite witness search for clean-pin quotient small ranks, with direct F2 validation."""
from pathlib import Path
import itertools as it,json,collections as co
import numpy as np
from fractions import Fraction as Q
import z3
from fmm_a1416_quotient_rank_two_constructive_als import make
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import residue

def xor(xs):
    L=list(xs)
    if not L:return z3.BoolVal(False)
    while len(L)>1:
        L=[z3.Xor(*L[i:i+2])if len(L[i:i+2])==2 else L[i]for i in range(0,len(L),2)]
    return L[0]

def lex(A,B):
    P=z3.BoolVal(True);S=[]
    for a,b in zip(A,B):
        S.append(z3.And(P,z3.Not(a),b));P=z3.And(P,a==b)
    return z3.Or(P,*S)

def run(R,tm=45000):
    Q0,t,T,P,flat,d=make(R);n=R['allowance']
    S=z3.Solver();S.set(timeout=tm)
    Z=[[[z3.Bool(f'v{h}_{j}_{i}')for i in range(k)]for j in range(n)]for h,k in enumerate(d)]
    A={}
    for t0 in it.product(*(range(v)for v in d)):
        A[flat(t0)]=xor(z3.And(*(Z[h][j][t0[h]]for h in range(3)))for j in range(n))
    ix=[i for i in range(int(np.prod(d)))if i not in P]
    D=co.defaultdict(list)
    for i in range(int(np.prod(d))):
        for k,v in residue({i:Q(1)},P).items():
            if v.denominator%2==0:return 'skip: denominators',[]
            if v.numerator%2:D[k].append(i)
    for k in ix:
        v=T.get(k,Q(0))
        if v.denominator%2==0:return 'skip: denominators',[]
        S.add(xor(A[i]for i in D[k])==bool(v.numerator%2))
    for j in range(n-1):
        S.add(lex([v for h in range(3)for v in Z[h][j]],[v for h in range(3)for v in Z[h][j+1]]))
    r=S.check()
    if r!=z3.sat:return str(r),[]
    M=S.model();K=[]
    for j in range(n):
        U=[[i for i,w in enumerate(Z[h][j])if z3.is_true(M.eval(w,model_completion=True))]for h in range(3)]
        K.append(U)
    X=set()
    for U in K:
        for t in it.product(*U):
            i=flat(t)
            if i in X:X.remove(i)
            else:X.add(i)
    W=residue(dict.fromkeys(X,Q(1)),P)
    assert all(v.denominator%2 for v in W.values())
    assert {i for i,v in W.items()if v.numerator%2}=={i for i,v in T.items()if v.numerator%2}
    return 'sat',K
def main():
 H=json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text());R=[]
 for idx in (3,2):
    A=next(a for a in H if a['idx']==idx)
    r,K=run(A)
    print(idx,r,K,flush=True)
    R.append(dict(idx=idx,status=r,witness=K))
 with Path('FMM-A1417-exact-binary-pin-quotient-sat-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
