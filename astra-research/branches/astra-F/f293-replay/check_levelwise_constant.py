"""Exact signed conditional moments of the newly oriented level."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f292-replay'))
from check_oriented_moments import row_at, vscore, tableau, child_context

BASE=Path(__file__).resolve().parents[2]

def mass(rows,tree):
    if tree is None:return [F(1)]
    g,children=tree
    tails=list(zip(*(mass(rows,t) for t in children)))
    return [sum(a*b for a,b in zip(row_at(rows,g,x),v)) for x in range(len(rows)) for v in tails]

def extend(rows,tree,L,k):
    r,d=len(rows[0]),len(rows)
    A=[[(sum(row_at(rows,g,x))-1)**j for j in range(k+1)] for x in range(d) for g in range(d)]
    options=[[A[x*d+g] for x in range(d)] for g in range(d)]
    fresh=[[sum(opts)/d for opts in zip(*opt)] for opt in zip(*options)]
    def pending(t):
        if t is None:return fresh
        g,ch=t
        return tableau(rows,g,[pending(z) for z in ch],k)
    degrees=[0,0]
    def visit(t,z):
        if t is None:
            v,g=min((vscore(z,table),g) for g,table in enumerate(options))
            assert v<=vscore(z,fresh)
            return options[g],(g,[None]*r)
        g,ch=t
        M=[pending(x) for x in ch]
        out=[]
        for i in range(r):
            ctx=child_context(rows,g,M,k,z,i)
            b=vscore(z,tableau(rows,g,M,k))
            s=vscore(ctx,M[i])
            M[i],ct=visit(ch[i],ctx)
            q=vscore(z,tableau(rows,g,M,k))
            tt=vscore(ctx,M[i])
            assert b-q==s-tt>=0
            degrees[0]+=1
            degrees[1]+=b>q
            out.append(ct)
        return tableau(rows,g,M,k),(g,out)
    ctx=[[F(0)]*k+[F(1)] for _ in range(d**(L+1))]
    old=mass(rows,tree)
    init=vscore(ctx,pending(tree))
    got,tr=visit(tree,ctx)
    new=mass(rows,tr)
    inc=[v-old[i//d] for i,v in enumerate(new)]
    assert got==[[x**j for j in range(k+1)] for x in inc]
    assert sum(x**k for x in inc)<=init
    return tr,{'L':L+1,'moment':k,'checked_contexts':degrees[0],
               'strict_updates':degrees[1],'max_mass':float(max(new)),
               'max_signed_increase':float(max(inc)),
               'largest_abs_increment':float(max(abs(x) for x in inc))}

def main():
    data=json.loads((BASE/'astra-D'/'verify-D791-transitive-orientation-pressure.json').read_text())
    m=F(data['padded_weight_mean'])
    rows=[[F(v)/m for v in R] for R in zip(*data['exact_rational_weight_upper_table'])]
    assert max(max(x) for x in rows)<F(453,1000)<F(674,1000)**2
    masses=list(map(sum,rows))
    assert max(masses)-min(masses)<F(838,1000)
    assert F(9,8)**12>4 and F(1835,1000)**12>1440 and F(1414,1000)**2<2
    eta=F(9,8)*F(674,1000)
    K=F(9,8)*F(1835,1000)*F(838,1000)/F(1414,1000)
    const=(1+K/(2*(1-eta)))**2
    assert const<13
    out=[]
    for rr,k,H in [(rows,12,3),(rows,4,4),
                    ([[F(9,10)]*4,[F(2,5),F(0),F(0),F(0)],[F(0)]*4,[F(0)]*4],16,3)]:
        t=None
        records=[]
        for L in range(H):
            t,z=extend(rr,t,L,k)
            records.append(z)
        out.append(records)
    print(json.dumps({'status':'PASS','C_strassen_rational_upper':str(const),
                      'C_strassen_approx':float(const),'cases':out},indent=2))

if __name__=='__main__':main()
