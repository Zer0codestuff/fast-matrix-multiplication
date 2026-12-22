#!/usr/bin/env python3
"""Actual block restriction/rank-lift/large projection control, all exact."""
from itertools import product
from pathlib import Path
import json

# Reuse only the audited elementary finite-field linear algebra helpers,
# not any checkpoint writes or earlier case analysis.
ns={}
helper=Path(__file__).with_name("replay_rr_affine_schur_rank_lower.py")
exec(helper.read_text().split("def block_fixture",1)[0],ns)
Field,unit,tile=ns["Field"],ns["unit"],ns["tile"]

def support_partition(f,S):
    comp=[]
    for v in f.rref(S).values():
        J={i for i,x in enumerate(v) if x}
        known=[I for I in comp if J&I]
        comp=[I for I in comp if not J&I]
        comp.append(J|set().union(*known))
    return sorted(tuple(sorted(I)) for I in comp)

def replay(pfield):
    f=Field(pfield);n=7;E=n*n
    pairs=list(product(range(n),repeat=2))
    terms=[(unit(2*n,2*a+s),unit(2*n,2*j+s),unit(E,e))
           for e,(a,j) in enumerate(pairs) for s in range(2)]
    # Nontrivial original terms becoming inactive on the restricted right.
    ab=unit(2*n,0)
    bb=f.lspace_sum((unit(2*n,2*j) for j in (0,1,2)),2*n)
    cb=unit(E,0)
    terms.extend(((ab,bb,cb),(ab,bb,f.scale(f.neg(1),cb))))
    R=len(terms)
    rights=[tuple(int(i in group) for i in range(n)) for group in ((0,1,2),(3,4,5))]
    P=f.null(rights,n)
    assert len(P)==5
    def A(a):return tuple(f.dot(x,a) for x,y,z in terms)
    def B(b):return tuple(f.dot(y,b) for x,y,z in terms)
    def Out(v):return f.lspace_sum((f.scale(c,z) for c,(x,y,z) in zip(v,terms)),E)
    fam=[]
    for t in (1,2,3):
        pp=(1,t);qq=(f.neg(t),1)
        AC=[A(tile(unit(n,i),pp,f)) for i in range(n)]
        BC=[B(tile(v,qq,f)) for v in P]
        S=[f.had(a,b) for a,b in product(AC,BC)]
        assert all(not any(Out(v)) for v in S)
        fam.append(support_partition(f,S))
    assert fam[0]==fam[1]==fam[2]
    blocks=fam[0];active=set().union(*map(set,blocks))
    missing=set(range(R))-active
    assert missing=={R-2,R-1}
    for v,s in product(P,range(2)):
        b=B(tile(v,unit(2,s),f))
        assert not any(b[i] for i in missing)
    original_Cprime=f.rref(Out(f.had(A(tile(unit(n,i),(1,0),f)),B(tile(v,(1,0),f))))
                            for v,i in product(P,range(n)))
    eprime=len(original_Cprime)
    assert eprime==35
    acc=dict(original_Cprime);piv=[]
    for i,(a,b,c) in enumerate(terms):
        if any(f.reduce(c,acc)):
            piv.append(i);acc=f.rref(list(acc.values())+[c])
    assert len(piv)==E-eprime and len(acc)==E
    quotient=f.rref(terms[i][2] for i in piv)
    Cbyblock=[];counts=[];large=[];small=[]
    for II in blocks:
        I=[i for i in II if i not in piv]
        r=len(I)
        def T_l(a,b):
            return f.reduce(f.lspace_sum((f.scale(f.mul(a[i],b[i]),terms[i][2]) for i in I),E),
                            quotient)
        V_l=[]  # evaluate both same-lane copies and both mixed pairs
        for i,v in product(range(n),P):
            a=[A(tile(unit(n,i),unit(2,s),f)) for s in range(2)]
            b=[B(tile(v,unit(2,s),f)) for s in range(2)]
            x=T_l(a[0],b[0]);y=T_l(a[1],b[1])
            assert x==y and not any(T_l(a[0],b[1])) and not any(T_l(a[1],b[0]))
            V_l.append(x)
        block_image=f.rref(V_l); e=len(block_image)
        assert e in (1,2) and (r-e)**2>=e and r>=e
        Cbyblock.append(block_image);counts.append((r,e))
        (large if e>1 else small).append(II)
    assert len(large)==14 and len(small)==7
    assert len(f.rref([v for X in Cbyblock for v in X.values()]))==eprime
    h=len(f.rref(v for (r,e),B_l in zip(counts,Cbyblock) if e==1 for v in B_l.values()))
    assert h==7
    ilarge=sorted(set().union(*map(set,large)))
    project=lambda z:tuple(z[i] for i in ilarge)
    Slarge=[project(v) for v in S]
    actual_partition=sorted(tuple(ilarge[i] for i in X) for X in support_partition(f,Slarge))
    assert actual_partition==sorted(large)
    a_rank=len(f.rref(project(v) for v in AC))
    b_rank=len(f.rref(project(v) for v in BC))
    D=n; s=n-len(P)
    assert a_rank==7 and a_rank>=n-s-h//D
    assert b_rank==4 and b_rank>=n-s-h//D
    # Delete one edge inside a primitive triple: the block splits.
    clip=large[0][:4]
    assert len(support_partition(f,[tuple(v[i] for i in clip) for v in S]))==2
    return {"field_order":pfield,"shape":[n,n],"eprime":eprime,"killed_pivots":len(piv),
            "large_blocks":len(large),"small_blocks":len(small),"inactive_terms":len(missing),
            "small_output_loss":h,"large_A_code_dimension":a_rank,"large_B_code_dimension":b_rank,
            "large_stabilizer_dimension":len(actual_partition),
            "inside_block_projection_mutant_stabilizer":2}
out={"regular_exact_controls":[replay(11),replay(8)]}
Path(__file__).with_name("RR-REGULAR-SCHUR-FULL-LANE-LOWER-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
