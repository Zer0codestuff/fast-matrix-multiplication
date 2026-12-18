"""Find rigorous integral-parameter restrictions from the eleven external products."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json,math
from sympy import Poly,QQ,symbols, Rational, resultant, factor
from audit_F_DPS201_reparam_local_diagonal import K,u,x,ff,zero,one

def run():
    data=json.load(open('audit_F_DPS201_reparam_exact_result.json'))
    V=[[[ff(t) for t in f] for f in q] for i,q in enumerate(data['recovered_factors']) if i not in data['local_inds']]
    D={}
    for j,U in enumerate(V):
        for v in product(range(8),repeat=3):
            z=K.one
            for i,k in enumerate(v):z*=U[i][k]
            if not z or (z.numer.degree()<=0 and z.denom.degree()<=0):continue
            if z not in D:D[z]=(j,v)
    S=sorted(D,key=lambda z:(z.numer.degree()+z.denom.degree(),max(z.numer.degree(),z.denom.degree()),len(str(z))))
    print('distinct nonconstant',len(S),Counter((a.numer.degree(),a.denom.degree()) for a in S),flush=True)
    for z in S[:8]:print(D[z],z,flush=True)
    rows=[]
    for a in S:
        if max(a.numer.degree(),a.denom.degree())>1:break
        n=symbols('n')
        p,q=a.numer.as_expr(),a.denom.as_expr()
        z=(p-n*q).expand()
        W=-z.subs(x,0)/z.coeff(x);assert W.has(n)
        cand=[]
        for b in S[:180]:
            g=factor(b.as_expr().subs(x,W)).cancel()
            r,t=g.as_numer_denom()
            P,Q=Poly(r,n,domain=QQ),Poly(t,n,domain=QQ)
            if Q.degree()<1:continue
            C=math.lcm(*(int(y.q) for y in P.all_coeffs()+Q.all_coeffs()))
            P=(P*C).set_domain('ZZ');Q=(Q*C).set_domain('ZZ')
            R=abs(int(resultant(P,Q,n)))
            if not R:continue
            # Integer n with Q(n) dividing P(n) requires |Q(n)| <= |resultant|.
            H=max(abs(int(v)) for v in Q.all_coeffs()[1:]+[R])
            cap=1+int(H/abs(int(Q.LC())))
            if cap>100000:continue
            vals=[j for j in range(-cap,cap+1) if Q.eval(j)!=0 and P.eval(j)%Q.eval(j)==0]
            cand.append((len(vals),cap,D[b],str(P.as_expr()),str(Q.as_expr()),R,vals))
        if not cand:continue
        row=min(cand)
        rows.append(dict(first=D[a],first_formula=str(a.as_expr()),normalized_parameter_inverse=str(W),finite_constraint=row))
        print(rows[-1],flush=True)
        if row[0]<=1:break
    R=dict(unique_nonconstant=len(S),degree_profile={str(k):v for k,v in Counter((a.numer.degree(),a.denom.degree()) for a in S).items()},
           smallest=[(D[z],str(z.as_expr())) for z in S[:40]],constraints=rows)
    Path('audit_F_DPS201_integer_curve_bound_result.json').write_text(json.dumps(R,indent=2,default=str)+'\n')
if __name__=='__main__':run()
