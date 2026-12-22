"""Two independent evaluations on span(L,d) exclude every finite shift on that line."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1604-exceptional-infinity-all-delta-proof-result.json').read_text())
 D=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 X=sp.symbols('p q r');R=[];rr=random.Random(741222)
 for rec in records:
    h=rec['axis'];ax=[h,(h+1)%3,(h+2)%3];d=rec['data']
    v=D[str(h)][0]['base_direction'];k0=next(i for i in range(8)if v[i]);assert abs(v[k0])==1
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(9)]
    L=sp.eye(9)[:,8]
    def mat(f):return sum((z*m for z,m in zip(f,M)),sp.zeros(9))
    G=mat(d['f']).inv();A,B=[mat(d[k])*G for k in ('u','v')];E=L*L.T*G
    witnesses=[]
    bank=sp.Matrix([d[k]for k in ('f','u','v')])
    assert bank.rank()==3
    for eta in range(60):
        if eta in (0,1):
            w=d['w'].copy();w[k0]-=2*eta*v[k0]
        else:
            w=[rr.randint(-2,2)for _ in range(8)]+[1]
        cand=bank.col_join(sp.Matrix([w]))
        if cand.rank()==bank.rows:continue
        C=mat(w)*G
        fix=[A*B-B*A,B*C-C*B,C*A-A*C];move=[sp.zeros(9),B*E-E*B,E*A-A*E]
        ii,jj=d['rows'],d['cols']
        K=sum((a*W for a,W in zip(X,fix)),sp.zeros(9)).extract(ii,jj)
        J=sum((a*W for a,W in zip(X,move)),sp.zeros(9)).extract(ii,jj)
        if K.det(method='domain-ge'):continue
        P=(K+J).det(method='domain-ge');Q=(K-J).det(method='domain-ge')
        if P+Q or not P:continue
        F=sp.Poly(P,*X,domain=sp.QQ)
        fs=sp.factor_list(F.as_expr(),*X)[1]
        A0=[sp.Poly(p,*X)for p,e in fs if e==1]
        if sorted(p.total_degree()for p in A0)!=[1,1,1,5]:continue
        F5=next(z for z in A0 if z.total_degree()==5)
        x,y,z=X;F0=sp.Poly(F5.as_expr(),x)
        if F0.degree()!=2:continue
        g=sp.Poly(sp.gcd_list([v.subs(z,1)for v in F0.all_coeffs()]),y,domain=sp.QQ)
        dis=sp.Poly(sp.discriminant(F0.as_expr().subs(z,1),x),y,domain=sp.QQ)
        if g.degree()!=0 or F0.LC().subs(z,0)==0 or dis.degree()!=8 or dis.gcd(dis.diff()).degree()!=0:continue
        bank=cand
        witnesses.append(dict(w=w,beta=sum(a*b for a,b in zip(w,v)),first_octic=str(F.as_expr()),quintic=str(F5.as_expr()),coefficient_gcd=str(g.as_expr()),discriminant=str(dis.as_expr())))
        print(h,eta,'verified',bank.rank(),flush=True)
        if bank.rank()==9:break
    assert len(witnesses)>=2
    R.append(dict(axis=h,rank=bank.rank(),f=d['f'],u=d['u'],v=d['v'],rows=d['rows'],cols=d['cols'],witnesses=witnesses))
 with Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
