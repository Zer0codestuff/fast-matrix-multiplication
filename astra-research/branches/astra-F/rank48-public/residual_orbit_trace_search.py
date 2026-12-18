#!/usr/bin/env python3
"""Orbit-sum search and linear trace obstructions within the 192 verified residual automorphisms."""
from pathlib import Path
import itertools,json
from collections import Counter
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from lift_core import *
from find_rank3_completion import system,solve
from residual_structure import rank

def compose(A,B):
    return tuple(tuple(xor_words(x[i] for i in bits(y)) for y in b) for x,b in zip(A,B))
def norm_columns(H,automorphisms):
    S=(8,8,8)
    return [xor_words(rank1(*(automorphisms[h][m][v[m]] for m in range(3)),S) for h in H) for v in itertools.product(range(8),repeat=3)]
def closure(H,g,M):
    P=set(H);Q=list(H);gens=list(H)+[g]
    for x in Q:
        for y in gens:
            z=M[x][y]
            if z not in P:
                P.add(z);Q.append(z)
    return frozenset(P)

def order(g,one,M):
    x=g;k=1
    while x!=one:x=M[x][g];k+=1
    return k
def candidate_subgroups(M,one):
    allg=list(range(len(M)));sylow=frozenset({one})
    while len(sylow)<64:
        found=None
        for g in allg:
            if g in sylow:continue
            R=closure(sylow,g,M)
            if len(R) in (2,4,8,16,32,64):
                found=R;break
        assert found is not None;sylow=found
    sub={frozenset({one})};queue=list(sub)
    for H in queue:
        if len(H)==16:continue
        unseen=set(sylow-H)
        for g in sorted(unseen):
            if g not in unseen:continue
            unseen.difference_update(M[g][h] for h in H)
            S=closure(H,g,M)
            if len(S)<=16 and S not in sub:sub.add(S);queue.append(S)
    inverses=[M[g].index(one) for g in allg]
    hold=list(sub);cover=set();reps=[]
    for H in sorted(hold,key=lambda q:(len(q),sorted(q))):
        if H in cover:continue
        Gj={frozenset(M[g][M[t][inverses[g]]] for t in H) for g in allg}
        cover.update(Gj);reps.append(H)
    return sylow,sub,reps
def constructive(cols,target,stop=1):
    B=system(cols);x=solve(B,target)
    if x is None:return [],len(B),0
    q=BinaryQuotient.build(cols,512,0) # Only to validate expected image rank; use the leading pivots as injective sketch.
    positions=sorted(B)
    compress=lambda y:sum(((y>>j)&1)<<i for i,j in enumerate(positions))
    M=[compress(x) for x in cols];rhs=compress(target);width=len(positions)
    assert width==len(q.basis)
    checked=0;ans=[]
    for a,b in itertools.product(range(1,256),repeat=2):
        X=[xor_words(M[64*i+8*j+k] for i in bits(a) for j in bits(b)) for k in range(8)]
        r=solve(system(X),rhs);checked+=1
        if r is not None:
            v=xor_words(cols[64*i+8*j+k] for i in bits(a) for j in bits(b) for k in bits(r));assert v==target
            ans.append((a,b,r))
            if len(ans)>=stop:break
    return ans,width,checked
if __name__=='__main__':
    nm=sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201'
    D0=json.loads((D/(nm+'_residual_8cube.json')).read_text());rhs=sum((v&1)<<i for i,v in enumerate(D0['residual']))
    A=[tuple(map(tuple,g['induced'])) for g in json.loads((D/(nm+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']]
    assert len(A)==len(set(A))==192
    I={v:i for i,v in enumerate(A)};one=I[tuple(tuple(1<<j for j in range(8)) for _ in range(3))]
    M=[[I[compose(a,b)] for b in A] for a in A]
    sylow,sub,reps=candidate_subgroups(M,one)
    meta={'source':nm,'ambient_group_order':len(A),'element_orders':Counter(order(x,one,M) for x in range(len(A))),
          'sylow2_order':len(sylow),'subgroups_in_chosen_sylow2':Counter(map(len,sub)),
          'group_conjugacy_representatives':Counter(map(len,reps)),'tests':[]}
    print({k:v for k,v in meta.items() if k!='tests'},flush=True)
    for H in reps:
        h=len(H)
        if h not in (2,4,8,16):continue
        cols=norm_columns(H,A);Q=BinaryQuotient.build(cols,512,rhs)
        r={'subgroup_order':h,'subgroup_ids':sorted(H),'norm_image_rank':len(Q.basis),'target_in_trace_image':not Q.target}
        if Q.target:
            v=Q.lift_dual(1<<next(bits(Q.target)))
            assert (v&rhs).bit_count()%2==1 and all(not (v&x).bit_count()%2 for x in cols)
            r['trace_image_obstruction_dual']=hex(v)
        elif h==16:
            T,n,k=constructive(cols,rhs);r['nonzero_factor_pairs_checked']=k;r['seed_witness']=T
            if T:
                V=[tuple(xor_words(A[g][m][i] for i in bits(t)) for m,t in enumerate(T[0])) for g in H]
                assert len(set(V))==16 and xor_words(rank1(*x,(8,8,8)) for x in V)==rhs
                r['exact_rank16_binary_factors']=sorted(V)
        meta['tests'].append(r)
        print({k:v for k,v in r.items() if k not in ('subgroup_ids','trace_image_obstruction_dual','exact_rank16_binary_factors')},flush=True)
    (D/(nm+'_residual_orbit_trace_certificates.json')).write_text(json.dumps(meta,indent=2)+'\n')
