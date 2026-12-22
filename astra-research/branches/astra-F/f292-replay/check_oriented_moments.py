"""Exact conditional-moment derandomization and D791 row exponent brackets."""
from fractions import Fraction as F
import itertools as it
import json
from math import comb
from pathlib import Path

BASE=Path(__file__).resolve().parents[2]

def row_at(rows,g,x):
    return rows[x^g] # D791 physical binary row/column swaps.

def convolve_moments(moments,weights,k):
    curr=[F(1)]+[F(0)]*k
    for v,a in zip(moments,weights):
        scaled=[o*a**i for i,o in enumerate(v)]
        curr=[sum(comb(j,i)*curr[j-i]*scaled[i] for i in range(j+1))
              for j in range(k+1)]
    return curr

def vscore(ctx,M):
    return sum(a*b for L,R in zip(ctx,M) for a,b in zip(L,R))

def tableau(rows,g,children,k):
    return [convolve_moments(v,row_at(rows,g,x),k)
            for x in range(len(rows)) for v in zip(*children)]

def averaged(rows,children,k):
    tables=[tableau(rows,g,children,k) for g in range(len(rows))]
    D=len(rows)
    return [[sum(z)/D for z in zip(*I)] for I in zip(*tables)]

def child_context(rows,g,children,k,ctx,i):
    d=len(rows)
    n=len(children[0])
    out=[[F(0)]*(k+1) for _ in range(n)]
    for x in range(d):
        w=row_at(rows,g,x)
        powers=[w[i]**j for j in range(k+1)]
        for q in range(n):
            other=convolve_moments([v[q] for j,v in enumerate(children) if j!=i],
                                  [a for j,a in enumerate(w) if j!=i],k)
            for j in range(k+1):
                out[q][j]+=powers[j]*sum(ctx[x*n+q][l]*comb(l,j)*other[l-j]
                                         for l in range(j,k+1))
    return out

def derandomize(rows,L,k):
    d,r=len(rows),len(rows[0])
    U=[[[F(1)]*(k+1)]]
    for h in range(1,L+1):
        U.append(averaged(rows,[U[-1]]*r,k))
    ctx=[[F(0)]*k+[F(1)] for _ in range(d**L)]
    tests=[0,0]
    def visit(h,ctx):
        if not h:return U[0],None
        children=[U[h-1]]*r
        options=[(vscore(ctx,tableau(rows,g,children,k)),g) for g in range(d)]
        initial,g=min(options)
        assert initial<=vscore(ctx,U[h])
        tree=[]
        for i in range(r):
            before=vscore(ctx,tableau(rows,g,children,k))
            cc=child_context(rows,g,children,k,ctx,i)
            own_before=vscore(cc,children[i])
            children[i],sub=visit(h-1,cc)
            own_after=vscore(cc,children[i])
            after=vscore(ctx,tableau(rows,g,children,k))
            assert before-after==own_before-own_after>=0
            tests[0]+=1
            if after<before:tests[1]+=1
            tree.append(sub)
        return tableau(rows,g,children,k),(g,tree)
    result,tree=visit(L,ctx)
    def direct(h,tree):
        if not h:return [F(1)]
        g,children=tree
        return [sum(a*b for a,b in zip(row_at(rows,g,i),vals))
                for i in range(d) for vals in zip(*(direct(h-1,c) for c in children))]
    direct_mass=direct(L,tree)
    assert all(v==[x**j for j in range(k+1)] for v,x in zip(result,direct_mass))
    old=vscore(ctx,U[L]);new=vscore(ctx,result)
    assert max(direct_mass)**k<=new<=old
    return {'level':L,'moment':k,'d/r':[d,r],'checks':tests[0],
            'strict_updates':tests[1],'unconditioned_potential':float(old),
            'final_potential':float(new),'max_normalized':float(max(direct_mass))}

def wob(q,num,den,scale=10**8):
    if not q:return F(0),F(0)
    upper=q.numerator**num*scale**den
    m=q.denominator**num
    lo,hi=0,scale+1
    while hi-lo>1:
        x=(hi+lo)//2
        if x**den*m<=upper:lo=x
        else:hi=x
    return F(lo,scale),F(hi,scale)

def main():
    dump=json.loads((BASE/'astra-D'/'verify-D791-transitive-orientation-pressure.json').read_text())
    m=F(dump['padded_weight_mean'])
    D791=[[F(x)/m for x in col] for col in zip(*dump['exact_rational_weight_upper_table'])]
    lo=max(sum(wob(x,1267,1000)[0] for x in row) for row in D791)
    hi=max(sum(wob(x,1268,1000)[1] for x in row) for row in D791)
    assert lo>1>hi
    suites=[(D791,2,2),(D791,3,3),(D791,3,5),
      ([[F(1),F(1),F(0)],[F(0)]*3],3,3),
      ([[F(1),F(1,2),F(0)],[F(0)]*3],3,3),
      ([[F(9,10)]*4,[F(2,5),F(0),F(0),F(0)],[F(0)]*4,[F(0)]*4],3,3)]
    result=[derandomize(x,n,k) for x,n,k in suites]
    print(json.dumps({'status':'PASS','alpha_bracket':['1.267','1.268'],
      'row_lower_at_left':str(lo),'row_upper_at_right':str(hi),
      'deterministic':result},indent=2))

if __name__=='__main__':main()
