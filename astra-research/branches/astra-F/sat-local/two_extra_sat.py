#!/usr/bin/env python3
"""Exact SAT model of anchored carry completion, with an independent model check."""
from pathlib import Path
import sys, json, os, time, itertools, argparse
base=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(base),str(base/'sat-local/vendor')]
from lift_core import *
from find_rank3_completion import system,solve

def problem(seed,k,restrictions=False,quotient=False,fixed=None,tagged=False):
    s,terms,T=canonical_library(seed);R=residual(terms,s,T);J=list(jacobian(terms,s))
    n=0
    def new():
        nonlocal n
        n+=1;return n
    cnf=[];constraints=[]
    def AND(a,b): # exact graph of multiplication of bits
        z=new();cnf.extend([[-z,a],[-z,b],[-a,-b,z]]);return z
    A=[[[new() for _ in range(16)] for j in range(3)] for term in range(k)]
    for triplet in A:cnf += triplet # nonzero factors; zero products separately impossible for known inputs.
    if fixed is not None:
        for i,T0 in enumerate(fixed):
            for m,mask in enumerate(T0):
                for j,v in enumerate(A[i][m]):cnf.append([v if mask>>j&1 else -v])
    if restrictions:
        assert k==2
        # The exact tagged-pair barrier allows a representative where extra 0 has no tagged direction.
        for m in range(3):
            tags={t[m] for t in terms}|{1<<j for j in range(16)}|{(1<<j)|(1<<h) for j in range(16) for h in range(j+1,16)}
            for mask in sorted(tags):
                cnf.append([-v if mask>>j&1 else v for j,v in enumerate(A[0][m])])
        # If both masks match in a mode, the sum is a single arbitrary slice,
        # already excluded by the independent published AT and KM certificates.
        for m in range(3):
            differs=[new() for _ in range(16)];cnf.append(differs)
            for a,b,z in zip(*[t[m] for t in A],differs):constraints.append(([a,b,z],False))
    if tagged:
        assert not restrictions
        selectors=[]
        for triplet in A:
            lits=[];q={}
            for m in range(3):
                tags={t[m] for t in terms}|{1<<j for j in range(16)}|{(1<<j)|(1<<h) for j in range(16) for h in range(j+1,16)}
                for bits0 in sorted(tags):
                    match=new();lits.append(match);q[m,bits0]=match
                    cnf.extend([[-match,v if bits0>>j&1 else -v] for j,v in enumerate(triplet[m])])
            cnf.append(lits);selectors.append(q)
        # One chosen tag per addend suffices; enforce a sorted optional selection.
        # With one match per addend, sorting adds no restriction to the tensor sum.
        for A0,B0 in zip(selectors,selectors[1:]):
            cnf.extend([-u,-v] for sig,u in A0.items() for tau,v in B0.items() if sig>tau)
    ZZ=[[] for i in range(4096)]
    for aa,bb,cc in A:
        AB=[[AND(a,b) for b in bb] for a in aa]
        for i,j,h in itertools.product(range(16),repeat=3):
            ZZ[256*i+16*j+h].append(AND(AB[i][j],cc[h]))
    if quotient:
        Q=BinaryQuotient.build(J,4096,R);Z=[[] for _ in Q.free]
        for j,q in enumerate(Q.q):
            for a in bits(q):Z[a].extend(ZZ[j])
        constraints.extend((vs,bool(Q.target>>i&1)) for i,vs in enumerate(Z))
    else:
        for col in J:
            v=new()
            for row in bits(col):ZZ[row].append(v)
        constraints.extend((vs,bool(R>>i&1)) for i,vs in enumerate(ZZ))
    return A,cnf,constraints,n,(s,terms,T,R,J)
def expand(cnf,xor,n):
    # Linear parity conversion with a fixed accumulator direction.
    def gate(a,b,c):return [[a,b,-c],[-a,-b,-c],[-a,b,c],[a,-b,c]]
    for vs,v in xor:
        if not vs:
            if v:cnf.append([])
            continue
        a=vs[0]
        for b in vs[1:]:
            n+=1;cnf+=gate(a,b,n);a=n
        cnf.append([a if v else -a])
    return cnf,n

def verify(data,ans,k):
    s,terms,T,R,J=data
    assert len(ans)==k and all(all(f) for f in ans)
    z=R^xor_words(rank1(*x,s) for x in ans);h=solve(system(J),z);assert h is not None
    from verify_fmm_f01_completion import unpack,full_tensors
    ans0=[[unpack(v) for v in x] for x in terms]
    for i in bits(h):ans0[i//48][i//16%3][i%16]+=2
    for a,b,c in ans:ans0.append([[2*v for v in unpack(a)],unpack(b),unpack(c)])
    x,y=full_tensors(ans0);assert len(x)==4096 and not any((a-b)%4 for a,b in zip(x,y))
    return {'extra':ans,'terms':ans0,'binary_factor_corrections':list(bits(h)),'exact_mod4_eq':len(x)}
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--seed',type=Path,default=base/'alphatensor_factorizations_f2.npz')
    a.add_argument('--k',type=int,default=2)
    a.add_argument('--seconds',type=int,default=40)
    a.add_argument('--conflicts',type=int,default=100000)
    a.add_argument('--solver',choices=['cms','cadical195'],default='cadical195')
    a.add_argument('--restricted',action='store_true',help='Only AT/KM with a separately verified tagged-pair barrier')
    a.add_argument('--quotient',action='store_true')
    a.add_argument('--tagged',action='store_true')
    a.add_argument('--known',action='store_true',help='Fix the published local 3-extra AlphaTensor witness for positive testing')
    a.add_argument('--label',default='at47')
    p=a.parse_args()
    fx=json.loads((base/'at47_rank3_completion_candidate.json').read_text())['extra'] if p.known else None
    A,C,X,n,data=problem(p.seed,p.k,p.restricted,p.quotient,fx,p.tagged)
    F={'seed':p.seed.name,'k':p.k,'variables':n,'cnf_gate_clauses':len(C),'xor_equations':len(X),'xor_total_length':sum(len(v) for v,_ in X),'checked_symmetry_reductions':p.restricted,'quotient':p.quotient,'known_regression':p.known,'tagged':p.tagged}
    print(F,flush=True)
    t=time.monotonic()
    if p.solver=='cms':
        from pycryptosat import Solver
        S=Solver(threads=1)
        for c in C:S.add_clause(c)
        for x,y in X:
            if x:S.add_xor_clause(x,y)
            elif y:S.add_clause([])
        r,M=S.solve(time_limit=p.seconds,confl_limit=p.conflicts)
        mask=None if not r else M
    else:
        from pysat.solvers import Cadical195
        C,n=expand(C,X,n);F['cnf_expanded_clauses']=len(C);F['cnf_expanded_variables']=n
        with Cadical195(bootstrap_with=C) as S:
            S.conf_budget(p.conflicts);r=S.solve_limited();M=S.get_model() if r else None
            if M is not None:
                V=set(j for j in M if j>0);mask=[j in V for j in range(n+1)]
            F['solver_stats']=S.accum_stats()
    F.update({'solver':p.solver,'result':r,'wall_seconds':time.monotonic()-t})
    if r:
        ans=[tuple(sum(bool(mask[v])<<i for i,v in enumerate(f)) for f in row) for row in A]
        F.update(verify(data,ans,p.k))
    dest=base/'sat-local'/f'{p.label}-k{p.k}-{p.solver}-q{int(p.quotient)}-r{int(p.restricted)}.json'
    dest.write_text(json.dumps(F,separators=(',',':'))+'\n')
    print({k:v for k,v in F.items() if k not in ('terms',)},flush=True)
