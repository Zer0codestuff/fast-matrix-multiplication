"""Reconstruct rational equations behind the sparse finite-field rank-one obstruction."""
from pathlib import Path
from fractions import Fraction as Q
import functools,itertools as it,collections as co,json,sys
import z3
import fmm_a1237_portal_native_shears as m
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1282_rankone_for_joint_pole_exit import endpoint,bits,coordinates
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import residue
def get_core(K,X):
    PP={i:bits(R)for i,R in K.items()}
    w=bits(X)
    for k,r in PP.items():
        if w>>k&1:w^=r
    assert w
    C=coordinates(PP);F=co.defaultdict(list)
    for k,r in C.items():
        while r:j=r.bit_length()-1;r^=1<<j;F[j].append(k)
    a=[z3.Bool(f'a_{i}')for i in range(36)]
    b=[z3.Bool(f'b_{i}')for i in range(36)]
    T=[z3.And(a[i],b[j])for i,j in it.product(range(36),repeat=2)]
    S=z3.Solver();S.set(timeout=3000);S.set(unsat_core=True)
    tag={}
    for i,L in F.items():
        p=functools.reduce(lambda a,b:z3.Xor(a,b),[T[j]for j in L])
        h=z3.Bool(f'c{i}');tag[h]=i;S.add(z3.Implies(h,p if w>>i&1 else z3.Not(p)))
    V=list(tag)
    x=S.check(*V);print('full solver',x,flush=True)
    if x!=z3.unsat:return []
    A=list(S.unsat_core())
    print('start core',len(A),flush=True)
    while True:
        n=len(A)
        for i,k in enumerate(A.copy()):
            if k not in A:continue
            R=[x for x in A if not x.eq(k)]
            if S.check(*R)==z3.unsat:A=list(S.unsat_core())
        if len(A)==n:break
    print('end core',len(A),flush=True)
    H=[]
    for a0 in A:
        j=tag[a0];v={j:Q(1)}
        for i,U in list(K.items())[::-1]:
            c=sum(a*U.get(k,0)for k,a in v.items())
            if c:m.add(v,{i:Q(1)},-c)
        y=sum(a*X.get(k,0)for k,a in v.items())
        assert bits(v)==sum(1<<k for k in F[j]) and int(y.numerator%2)==(w>>j&1)
        H.append(dict(coeff=[[i//6//6,i%36,str(a)]for i,a in sorted(v.items())],rhs=str(y)))
        print(j,len(v),len(F[j]),y,flush=True)
    return H
def parity_piv(D):
    K={}
    for v in D:
        X=residue(v,K);z=bits(X)
        if z:
            p=z.bit_length()-1;a=X[p]
            K[p]={j:v/a for j,v in X.items()}
    assert all(not residue(w,K)for w in D)
    return K
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1280-joint-singular-endpoint-target-rank-result.json').read_text())
    G=next(z for z in R if z['candidates']);h,g=G['h'],G['g'];U=dirs(S,K,h,g)
    C,X,T,_=endpoint(S,U,G['candidates'][0])
    P=parity_piv(C);assert len(P)==152
    H=get_core(P,X)
    with Path('FMM-A1283-joint-pole-exact-equations-core.json').open('x')as file:json.dump(H,file,indent=2);file.write('\n')
if __name__=='__main__':main()
