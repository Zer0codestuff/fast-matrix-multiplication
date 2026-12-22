"""Small exact certified minors on stabilizer-normalized remaining branches."""
from pathlib import Path
import itertools as it,json,random,sys,time
import sympy as sp
from sympy.polys.matrices import DomainMatrix

def subdet(R,I,J,domain):
 V=R.extract(I,J)
 z=DomainMatrix.from_Matrix(V).convert_to(domain).det()
 return sp.Poly(domain.to_sympy(z),*domain.symbols).monic()

def main():
 H=json.loads(Path('FMM-A1345-normalized-chart-stabilizer-elimination-result.json').read_text())
 h,a,b=map(int,sys.argv[1:])
 H=next(r for r in H if (r['h'],*r['ab'])==(h,a,b)); d=46-H['pivots']
 x=sp.symbols(' '.join(H['x']));D=sp.QQ.poly_ring(*x)
 M=sp.zeros(*H['size'])
 for i,j,z in H['residual']:M[i,j]=sp.sympify(z)
 rr=random.Random(1449+h+a+b);seen=set();polys=[];g=[];proof=[];T0=time.monotonic()
 for step in range(75):
    if time.monotonic()-T0>100:break
    z=[0]*len(x)if step%4==0 else [rr.randrange(-2,3)for _ in x]
    A=M.subs(dict(zip(x,z))); rows=list(range(M.rows));cols=list(range(M.cols))
    rw=[sum(bool(M[i,k]) for k in cols)for i in rows];cw=[sum(bool(M[i,k])for i in rows)for k in cols]
    t=step%7
    rows.sort(key=lambda i:rr.random()+(1/(t+1))*rw[i])
    cols.sort(key=lambda i:rr.random()+(1/(t+1))*cw[i])
    i0=list(A[rows,cols].T.rref()[1])[:d]
    if len(i0)!=d:
        print('FIXED SAMPLE FAIL',h,a,b,z,flush=True);continue
    I=sorted(rows[i]for i in i0)
    J=sorted(cols[j]for j in A[I,cols].rref()[1]);assert len(J)==d
    key=(tuple(I),tuple(J))
    if key in seen:continue
    seen.add(key)
    p=subdet(M,I,J,D)
    z=p.sqf_part()
    if g and g.reduce(z.as_expr())[1]==0:continue
    polys.append(z);proof.append(dict(rows=I,cols=J,poly=str(p.as_expr()),sqf=str(z.as_expr())))
    g=sp.groebner([*polys],*x,order='grevlex',domain=sp.QQ)
    print('case',h,a,b,'step',step,'minors',len(proof),'degrees',p.total_degree(),'ideal',len(g.exprs),'elapsed',round(time.monotonic()-T0,1),flush=True)
    if g.exprs==[1]:break
 F=dict(mode=h,ab=[a,b],need=d,selected=proof,ideal=list(map(str,g.exprs))if g else [])
 with Path(f'FMM-A1346-normalized-chart-selected-minor-ideal-{h}{a}{b}.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
