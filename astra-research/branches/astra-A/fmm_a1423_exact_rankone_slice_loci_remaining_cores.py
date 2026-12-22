"""Exact projective rank-one slice loci of the two remaining small static cores."""
from pathlib import Path
import itertools as it,json,time
import sympy as sp

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text());R=[]
 for idx in (1,4):
    H0=next(A for A in H if A['idx']==idx);d=H0['shape'];T={tuple(t):sp.Rational(v)for t,v in H0['residual']}
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;n=d[h];M=sp.zeros(d[a],d[b]);x=sp.symbols('x:'+str(n))
        for t,z in T.items():M[t[a],t[b]]+=x[t[h]]*z
        P={}
        for I,J in it.product(it.combinations(range(d[a]),2),it.combinations(range(d[b]),2)):
            q=sp.expand(M[I[0],J[0]]*M[I[1],J[1]]-M[I[0],J[1]]*M[I[1],J[0]])
            if q:
                p=sp.Poly(q,*x).monic().as_expr()
                P.setdefault(p,dict(rows=I,cols=J))
        G=sp.groebner(sorted(P,key=str),*x,order='grevlex',domain=sp.QQ)
        E=list(dict.fromkeys(sp.sqf_part(g)for g in G.exprs))
        support=set(x)
        changed=True
        while changed:
            changed=False
            lin={q for q in E if isinstance(q,sp.Symbol)}
            if lin:
                changed=True
                support-=lin
                E=list(dict.fromkeys(sp.sqf_part(v)for p in E if (v:=p.subs(dict.fromkeys(lin,0)))))
        print(idx,h,'minors',len(P),'remaining',sorted(map(str,support)),'reduced eq',list(map(str,E)),flush=True)
        R.append(dict(idx=idx,h=h,gd=list(map(str,G.exprs)),projected_equations=list(map(str,E)),support=sorted(map(str,support))))
 with Path('FMM-A1423-exact-rankone-slice-loci-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
