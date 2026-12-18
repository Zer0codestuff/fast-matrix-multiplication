"""Can E20's two ordinary edge packets carry E33 rebate terms via one factor?"""
from itertools import product
from pathlib import Path
import json
from sympy import Matrix

HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'
Z=tuple((1 if i==j else 0 for j in range(15)) for i in [])
I=[tuple(int(i==j) for j in range(15)) for i in range(15)]
sumv=lambda *x:tuple(map(sum,zip(*x)))
neg=lambda x:tuple(-u for u in x)
def blocks():
    # 8 raw Y colours; 4 table-driven t3/t0 values; common g_pi;
    # 2 diagonal u's. Treating these controls as independent makes any
    # positive inclusion an identity valid for the actual filled factors.
    a,b,c,d,A,B,C,D,w,q,W,Q,g,u,v=I
    def one(a,b,c,d,A,B,C,D,w,q,u,v):
        cd=sumv(c,d);bd=sumv(b,d);ac=sumv(a,c);ab=sumv(a,b)
        pi=sumv(b,C,neg(g))
        return [(neg(cd),bd,w),(cd,pi,sumv(B,D,ac,u)),(ac,q,ab),(neg(ac),sumv(A,B,cd,v),pi)]
    return one(a,b,c,d,A,B,C,D,w,q,u,v)+one(A,B,C,D,a,b,c,d,W,Q,v,u)

def mul(x,y):return [a*b for a,b in product(x,y)]
def main():
    B=blocks();A=[tuple(r[(k+j)%3] for j in range(3)) for r in B for k in range(3)]
    D=json.loads((E/'E33-bulk-trace-expansion.json').read_text())
    column=[]
    for base in (0,4):
        for rr,cc,orient,j in D['repeated_pair_templates']:
            S=[j] if orient=='row' else rr;T=cc if orient=='row' else [j]
            column.append(mul(sumv(*(I[base+s] for s in S)),sumv(*(I[base+t] for t in T))))
    Q=Matrix(column).T
    assert Q.rank()==12
    R=[]
    for p in range(3):
        q=(p+1)%3
        M=Matrix([mul(r[p],r[q]) for r in A]).T
        a=M.rank();r0=M.row_join(Q).rank();nr=r0-a
        record=dict(mode_repeated_pair=[p,q],edge_pair_rank=a,rebate_pair_rank=Q.rank(),combined_rank=r0,intersection=12-nr)
        if nr<12:
            piv=M.row_join(Q).rref()[1];K=[i-M.cols for i in piv if i>=M.cols]
            assert len(K)==nr
            record['retained_rebate_pivots']=K
            cols=M.row_join(Q[:,K]);J=cols.T.rref()[1];assert len(J)==cols.cols
            z0=cols[list(J),:].inv();solutions=[]
            for h in range(12):
                if h in K:continue
                q0=z0*Q[list(J),h]
                assert cols*q0==Q[:,h],(p,h)
                s=dict(removed_rebate=h,edge_updates=[(i,str(z0)) for i,z0 in enumerate(q0[:24]) if z0],
                       remaining_rebate_updates=[(k,str(s)) for k,s in zip(K,q0[24:]) if s])
                solutions.append(s)
            record['explicit_updates']=solutions
            record['edge_support']=sorted({i for s in solutions for i,q0 in s['edge_updates']})
            record['cumulative_warning']='One-factor substitution in this pair only; cross-mode brackets not checked.'
        R.append(record)
    P=dict(scope='Free 15-dimensional formal variables for the E20 two-orientation edge factors; includes regular prior E20 t3/t0 edits as free controls.',records=R)
    (HERE/'E33-REBATE-EDGE-PAIR-ABSORPTION.json').write_text(json.dumps(P,indent=2)+'\n')
    print(P,flush=True)
if __name__=='__main__':main()
