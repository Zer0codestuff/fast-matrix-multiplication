"""Exact loop-free paths, dyadic polynomials/differents and literal tape smoke tests."""
from fractions import Fraction as F
import json
from math import ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f286-replay'))
from check_exact_ramified_depth import add, mul, rem, valuation, check_indices, literal, opt


def path(n):
    left=[[0]*n for _ in range(n)]
    cur=[[int(i==j) for j in range(n)] for i in range(n)]
    for l in range(n):
        assert all(x in [0,1] for vec in cur for x in vec),(n,l)
        nex=[[sum(cur[k][j] for k in (i-1,i+1) if 0<=k<n)-left[i][j]
              for j in range(n)] for i in range(n)]
        left,cur=cur,nex
    return n**3


def P(n):
    a,b=[0],[1]
    for _ in range(n):
        a,b=b,add([0]+b,[-x for x in a])
    return b


def poly(j):
    q=[0,1]
    for i in range(2,j):q=add(mul(q,q),[-2])
    return q


def deriv(f):return [i*x for i,x in enumerate(f) if i]


def full_depth(k,h):
    scores=[]
    for j in range(2,k+2):
        e=2**(j-2)
        cutoff=h*(k+1)-j+1-F(2*h-1,e)
        lam=opt(2,e,1,e)[0] if e>1 else F(0)
        scores.append(ceil(cutoff+lam))
    return max(0,*scores)


def main():
    binary_entries=0
    checks=0
    for k in range(2,7):
        n=2**k-1
        binary_entries+=path(n)
        f=P(n)
        q=[1]
        for j in range(2,k+2):
            f0=poly(j)
            e=2**(j-2)
            assert len(f0)==e+1 and f0[-1]==1
            q=mul(q,f0)
            if j>2:
                assert f0[0]%4==2 and all(x%2==0 for x in f0[:-1])
            assert valuation(rem(deriv(f0),f0),2,e)==j-1-F(1,e)
            assert valuation(rem(deriv(f),f0),2,e)==k+1-F(2,e)
            checks+=2
        assert q==f and all(x%2==0 for x in f[:-1]) and f[-1]==1
        checks+=2
    exact_indices=0
    local=[]
    for j in range(3,8):
        f=poly(j)
        e=2**(j-2)
        exact_indices+=check_indices(2,1,e,f,[0,1]+[0]*(e-2),e*e//2+3)
        if j<=5:local.append(literal(2,e,1,e,f))
    assert all(full_depth(2,h)==2*h-1 for h in range(1,151))
    print(json.dumps({'status':'PASS','literal_01_entries':binary_entries,
                      'factor_derivative_checks':checks,'generator_indices':exact_indices,
                      'exact_local_tapes':local,
                      'd7_depth_examples':[full_depth(3,h) for h in range(1,6)]},indent=2))


if __name__=='__main__':main()
