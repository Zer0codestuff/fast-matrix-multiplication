#!/usr/bin/env python3
"""Finite diagnostics for the asymmetric output row-liveness argument."""
from fractions import Fraction as F
from random import Random
import json
from verify import omega

rng=Random(1256)

def rank(mat):
    mat=[list(m) for m in mat]
    if not mat: return 0
    r=0
    for col in range(len(mat[0])):
        k=next((k for k in range(r,len(mat)) if mat[k][col]),None)
        if k is None: continue
        mat[r],mat[k]=mat[k],mat[r]
        for k in range(r+1,len(mat)):
            if mat[k][col]:
                t=mat[k][col]/mat[r][col]
                mat[k]=[x-t*y for x,y in zip(mat[k],mat[r])]
        r+=1
        if r==len(mat): break
    return r


def generic_rank_fixture():
    nchecked=0
    M=[[F(1,i+j+2) for j in range(13)] for i in range(8)]
    for _ in range(1000):
        rows=rng.sample(range(8),rng.randrange(1,9))
        cols=rng.sample(range(13),rng.randrange(1,14))
        assert rank([[M[i][j] for j in cols] for i in rows])==min(len(rows),len(cols))
        nchecked+=1
    return nchecked


def chronology_fixture():
    nchecked=0
    for trial in range(60):
        I,K,J,width=120+trial,5+trial%3,15+2*(trial%7),2+trial%4
        med=(J+1)//2
        max_active=0
        tape=[]
        # B is generic. All simulated A row reads take place before first output;
        # the known row order is arbitrary and emitted columns are interleaved.
        rows=list(range(I));rng.shuffle(rows)
        for start in range(0,I,width):
            wave=rows[start:start+width];pending={r:rng.sample(range(J),J) for r in wave}
            while pending:
                r=rng.choice(tuple(pending));j=pending[r].pop()
                tape.append((r,j))
                if not pending[r]:del pending[r]
        emitted=[0]*I
        cuts=[0];Q=K*width;L=4*width
        nmedian=0
        for idx,(i,j) in enumerate(tape,1):
            emitted[i]+=1
            before=sum(0<t<med for t in emitted)
            if before>max_active: max_active=before
            if emitted[i]==med:
                nmedian+=1
                if nmedian%L==0:cuts.append(idx)
        assert max_active<=Q//K
        for l,h in zip(cuts,cuts[1:]):
            pre=[0]*I
            for i,j in tape[:l]:pre[i]+=1
            active=pre[:];cohort=[]
            for i,j in tape[l:h]:
                active[i]+=1
                if active[i]==med:cohort.append(i)
            assert len(cohort)==L
            good={i for i in cohort if not pre[i]}
            assert len(good)>=L-Q//K
            take=[(i,j) for i,j in tape[l:h] if i in good]
            assert len(take)>=len(good)*med and all(not pre[i] for i,j in take)
            for p in range(0,len(take)-2*Q+1,2*Q):
                seg=take[p:p+2*Q]
                assert len(set(seg))==2*Q and len({i for i,j in seg})<=L
                assert len({j for i,j in seg})*L>=2*Q
                nchecked+=1
    return nchecked


def arithmetic_comparators():
    assert omega(0,1,1)==2
    assert F(11,3)+omega(F(2,3),1,F(2,3))==F(49,9)
    assert F(11,3)+F(11,6)==F(11,2)<F(17,3)
    assert F(16,3)+F(9025,64584)<F(11,2)
    assert omega(F(4,3),F(1,3),F(7,3))==F(11,3)
    assert F(11,3)+F(3,2)==F(31,6) and F(4,3)+F(11,3)==5
    # Endpoint formal all-field Strassen uses only log2(7)<3 to separate.
    assert 7<2**3
    assert F(1,2)/F(5,2)==F(1,5)<F(31389,100000)
    return 8

def finite_bound_constants():
    nchecked=0
    for Q in range(1,111):
        for d in range(1,Q+2):
            L=(32*Q+d-1)//d
            assert L*d<=34*Q and 2*L*d<=68*Q
            for J in [max(2,d), max(2,d)+7, 10*d+2]:
                assert F(L*J,6*Q)>=F(32,6)
                fresh=(L-F(2*Q,d))*F(J,2)
                epochs=fresh//(2*Q)
                assert fresh>=F(L*J,3) and epochs>=F(L*J,12*Q)
                assert F(Q,2*L)>=F(d,68)
                assert 2*1632<4000 and 2*68<4000
                nchecked+=1
    return nchecked

if __name__=='__main__':
    print(json.dumps({'arithmetic_comparators':arithmetic_comparators(),
                      'chronology_subepochs':chronology_fixture(),
                      'generic_rank_minors':generic_rank_fixture(),
                      'finite_count_checks':finite_bound_constants(),
                      'status':'finite-diagnostics-pass'},sort_keys=True))
