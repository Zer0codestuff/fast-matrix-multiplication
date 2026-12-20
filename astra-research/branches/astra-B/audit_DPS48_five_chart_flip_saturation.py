"""Complete the 96 cross-projector exact flip cases by saturation."""
from pathlib import Path
from itertools import product,combinations
import json,time,sys
from flint import fmpq,fmpq_mpoly_ctx
from sympy import symbols,groebner,Rational,Poly
from scout_DPS48_five_chart_arithmetic import A,B,ctx,L,P,Q
from audit_DPS48_five_chart_exact_flip_units import projected

D=fmpq_mpoly_ctx.get(('s','t','v'));s,t,v=D.gens();BASE=[8*g+h for g,h in product((s,t),(-1,1))]+[v]
ZERO=D.constant(0)
def tr(f,a):
    return D.from_dict({(*g[2*a:2*a+2],0):x for g,x in f.to_dict().items()})
def divg(H,domain):
    E=H
    for f in domain:
        while E:
            h,r=divmod(E,f)
            if r:break
            E=h
    return E
def qpoly(f,X):
    return Poly.from_dict({(int(i),int(j),int(k),0):Rational(str(c))for (i,j,k),c in f.to_dict().items()},X,domain='QQ')
def p0(f):
    return [[*map(int,g),str(v0)]for g,v0 in f.to_dict().items()]
def main():
    H=json.loads(Path('DPS48-FIVE-CHART-EXACT-FLIP-UNITS.json').read_bytes());O=[];X=symbols('s t v z');tt=time.monotonic()
    for a,(M,J) in enumerate(zip((A,B),(P,Q),strict=True)):
        U0,U1=projected(M,J)
        U0=[[tr(f,a)for f in R]for R in U0];U1=[[tr(f,a)for f in R]for R in U1]
        U=[]
        for r,(X0,Y0)in enumerate(zip(U0,U1,strict=True)):
            U.append([x+y if r not in L else (v*x+y if a==0 else x+v*y)for x,y in zip(X0,Y0,strict=True)])
        E=[]
        for i,j in H[a]['unresolved']:
            X0,Y0=U[i],U[j];G=[]
            for l,m in combinations(range(16),2):
                W=X0[l]*Y0[m]-X0[m]*Y0[l]
                if not W:continue
                W=divg(W,BASE);W=W/W.leading_coefficient()
                if all(W!=G0 for G0 in G):G.append(W)
            f=next((x for x in G if x.total_degree()==0),None)
            if f:
                E.append(dict(pair=(i,j),closed=True,unit=True));continue
            R=groebner([qpoly(f,X).as_expr()for f in G]+[1-X[3]*X[2]*(64*X[0]**2-1)*(64*X[1]**2-1)],*X,order='grevlex',domain='QQ')
            Q0=dict(pair=(i,j),closed=bool(len(R.polys)==1 and R.polys[0].is_one),gens=[p0(g)for g in G],basis=list(map(str,R.polys)))
            E.append(Q0)
            if not Q0['closed']:print('open',a,Q0,flush=True)
        O.append(dict(phase=a,cases=E));Path('DPS48-FIVE-CHART-EXACT-FLIP-SATURATION.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
        print(a,'closed',sum(q['closed']for q in E),'total',len(E),'sec',time.monotonic()-tt,flush=True)
if __name__=='__main__':main()
