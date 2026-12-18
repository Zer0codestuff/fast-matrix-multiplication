#!/usr/bin/env python3
"""Orbit-paired SAT and fixed-term quotient for each ambient involution class."""
from pathlib import Path
import itertools,json,time,sys,argparse
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D.parent),str(D.parent/'sat-local/vendor')]
from lift_core import *
from find_rank3_completion import system,solve
from mod8_family_obstruction import kernel
from residual_f2_equivalence import change
from residual_sat import CNF
from pysat.solvers import Cadical195
from residual_structure import rank

def perm_basis(G):
    N=[v^(1<<i) for i,v in enumerate(G)]
    J=[]
    for i,n in enumerate(N):
        if len(system([N[j] for j in J]+[n]))>len(J):J.append(i)
    p=len(J)
    B=[v for i in J for v in (1<<i,G[i])]
    K=kernel(N)
    for t in K:
        if len(system(B+[t]))>len(B):B.append(t)
    S=system(B);assert len(S)==8
    L=[solve(S,1<<i) for i in range(8)]
    sigma=[i^1 if i<2*p else i for i in range(8)]
    assert all(xor_words(G[j] for j in bits(B[i]))==B[sigma[i]] for i in range(8))
    return B,L,sigma,p

def quotient_lower(T,p):
    a,b,c=[range(2*j,8) for j in p]
    Q=[ranges for ranges in (a,b,c)]
    W=[T[64*i+8*j+k] for i,j,k in itertools.product(*Q)]
    dims=list(map(len,Q));ranklow=[]
    for m in range(3):
        others=[j for j in range(3) if j!=m]
        U=[0]*dims[m]
        for x in itertools.product(*(range(v) for v in dims)):
            a,b,c=x
            if W[(a*dims[1]+b)*dims[2]+c]:
                U[x[m]]|=1<<(x[others[0]]*dims[others[1]]+x[others[1]])
        ranklow.append(rank(U))
    return dims,W,ranklow
def add_lex(B,a,b):
    eq=True
    for v,w in zip(reversed(a),reversed(b)):
        B.add(B.NEG(eq),B.NEG(v),w)
        eq=B.AND(eq,B.NEG(B.XOR(v,w)))
def encode(T,sigma,f,n,quotient_fixed=None):
    C=CNF();X=[];pairs=(n-f)//2;assert n==2*pairs+f
    planned=0
    for t in range(pairs):
        q=[[C.new() for _ in range(8)] for m in range(3)]
        mate=[[r[sigma[m][j]] for j in range(8)] for m,r in enumerate(q)]
        add_lex(C,q[0],mate[0])
        if t:add_lex(C,X[-2][0],q[0])
        X.extend([q,mate])
    for t in range(f):
        row=[]
        for m in range(3):
            r=[0]*8
            for j in range(8):
                if not r[j]:x=C.new();r[j]=r[sigma[m][j]]=x
            row.append(r)
        if quotient_fixed is not None:
            for m,(v,g) in enumerate(quotient_fixed[t]):
                if v is not None:
                    for j in range(g,8):C.add(row[m][j] if v>>(j-g)&1 else C.NEG(row[m][j]))
        elif t:add_lex(C,X[-1][0],row[0])
        X.append(row)
    for t in X:
        for r in t:C.add(*r)
    seq=[]
    cache=[[ [C.AND(a,b) for b in B] for a in A] for A,B,W in X]
    for i,j,k in itertools.product(range(8),repeat=3):
        v=64*i+8*j+k;w=64*sigma[0][i]+8*sigma[1][j]+sigma[2][k]
        assert T[v]==T[w]
        if v>w:continue
        L=[C.AND(AB[i][j],last[k]) for AB,(_,_,last) in zip(cache,X)]
        C.assert_parity(L,T[v]);seq.append(v)
    return C,X,len(seq)
def solve_case(nm,idx,n,f,budget,T0,G,quotient_fixed=None):
    z=[perm_basis(u) for u in G];T=T0
    for i,b in enumerate(z):T=change(T,b[1],i)
    p=[v[3] for v in z];dims,W,ranklow=quotient_lower(T,p)
    ans={'source':nm,'involution_class_test_id':idx,'rank_budget':n,'fixed_count':f,'quotient_dims':dims,'fixed_quotient_rank_lower':max(ranklow),'min_factors_estimated':p}
    if f<max(ranklow):
        ans['result']='excluded_by_fixed_quotient';return ans
    solver,labels,rep=encode(T,[v[2] for v in z],f,n,quotient_fixed)
    now=time.monotonic()
    with Cadical195(bootstrap_with=solver.clauses) as S:
        S.conf_budget(budget);r=S.solve_limited();stats=S.accum_stats()
        ans.update({'result':r,'solver_stats':stats,'variables':solver.n,'clauses':len(solver.clauses),'coordinate_orbits':rep,'seconds':time.monotonic()-now})
        if r:
            P={j for j in S.get_model() if j>0}
            L=[tuple(sum((i in P)<<j for j,i in enumerate(a)) for a in t) for t in labels]
            assert xor_words(rank1(*v,(8,8,8)) for v in L)==sum(v<<j for j,v in enumerate(T))
            original=[tuple(xor_words(z[m][0][i] for i in bits(t[m])) for m in range(3)) for t in L]
            assert xor_words(rank1(*v,(8,8,8)) for v in original)==sum(v<<j for j,v in enumerate(T0))
            ans['exact_residual_binary_factors']=original
    return ans
if __name__=='__main__':
    Q=argparse.ArgumentParser()
    Q.add_argument('--scheme',default='4x4x4_48_201');Q.add_argument('--n',type=int,default=16);Q.add_argument('--all-fixed-counts',action='store_true');Q.add_argument('--budget',type=int,default=60000)
    p=Q.parse_args()
    X=json.loads((D/(p.scheme+'_residual_8cube.json')).read_text())['residual'];T=[x&1 for x in X]
    G=[tuple(map(tuple,r['induced'])) for r in json.loads((D/(p.scheme+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']]
    J=json.loads((D/(p.scheme+'_residual_orbit_trace_certificates.json')).read_text())['tests'];res=[]
    for i,q in enumerate(J):
        if q['subgroup_order']!=2:continue
        H=[G[h] for h in q['subgroup_ids']];g=next(k for k in H if any(v!=tuple(1<<j for j in range(8)) for v in k))
        for f in (range(p.n%2,p.n+1,2) if p.all_fixed_counts else [p.n%2]):
            M=solve_case(p.scheme,i,p.n,f,p.budget,T,g);res.append(M);print(M,flush=True)
            if M['result'] is True:
                print('exact verified residual rank',p.n,'binary witness found',flush=True)
                (D/(p.scheme+f'_involution_exact_residual_rank{p.n}.json')).write_text(json.dumps(M,indent=2)+'\n')
        (D/(p.scheme+f'_involution_rank{p.n}_all_fixed{int(p.all_fixed_counts)}_search.json')).write_text(json.dumps(res,indent=2)+'\n')
