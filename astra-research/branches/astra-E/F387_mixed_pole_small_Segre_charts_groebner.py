"""Exact outside-old-span feasibility on every linearly reduced small pole chart."""
from collections import Counter
from itertools import product
from flint import fmpq,fmpq_poly,fmpq_mat
from sympy import symbols,groebner,Poly,Rational,solve_poly_system
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F40_cross_group_rank_substitution import cols,rows,ys
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path,cap):
 t0=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['source']).read_text())
 q,T=get(K['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U)for U in T[0]]
 goal=matdyad(A,C)*fmpq_mat(B)
 R=next(R for R in K['arcs']if R.get('exact'));t=fmpq(J['point']);P=[]
 for U in R['numerators']:
    z=fmpq_poly()
    for i,w in U:z[i]=fmpq(w)
    P.append(z)
 def aff(off,d):return [[u(t)for u in primitive(P[off+g*d:off+(g+1)*d])]for g in range(n)]
 U,V=aff(0,a),aff(n*(a+b),c);M=matdyad(U,V);I=ys(M);H=cols(M,I);Z=join(H,goal);S=cols(Z,ys(Z))
 assert H.ncols()==73 and S.ncols()==74
 I0=ys(S.transpose());SI=rows(S,I0).inv();vr=SI.tolist()[-1]
 count=Counter();out=[]
 for L in sorted(J['small_exact_charts'],key=lambda R:R['free']):
    d=L['free']
    if d>cap:continue
    Vt=symbols(f'x:{d}');w=symbols('w');X=(1,*Vt)
    La=[sum(Rational(v)*x for v,x in zip(A0,X,strict=True)if v!='0')for A0 in L['qcoords_A']]
    Lb=[sum(Rational(v)*x for v,x in zip(B0,X,strict=True)if v!='0')for B0 in L['qcoords_C']]
    T0=sum(Rational(str(coeff))*La[k//c]*Lb[k%c]for k,coeff in zip(I0,vr,strict=True)if coeff)
    out0=dict(chart=L['chart'],free=d)
    if not T0:
       out0['outcome']='linear ambient forbids nonold dyad';count[out0['outcome']]+=1;out.append(out0);continue
    mon=[X[i]*X[j]for i,j in L['monomials']]
    P0=[sum(Rational(v)*m for v,m in zip(H,mon,strict=True)if v!='0')for H in L['exact_normals']]
    Q=groebner([*P0,w*T0-1],*Vt,w,domain='QQ',order='grevlex',method='f5b')
    if list(Q)==[1]:out0['outcome']='exact saturated unit ideal'
    elif Q.is_zero_dimensional:
      out0['outcome']='finite outside-old-span points'
      L0=Q.fglm('lex')
      out0['equations']=list(map(str,L0));Ans=[]
      try:
        K0=solve_poly_system(list(L0),*Vt,w,strict=False)or []
      except (NotImplementedError,ValueError):
        K0=[]
      for xx in K0:
         if not all(v.is_Rational for v in xx):continue
         U0=[fmpq(str(g.subs(dict(zip(Vt,xx[:d],strict=True))))) if hasattr(g,'subs')else fmpq(g)for g in La]
         V0=[fmpq(str(g.subs(dict(zip(Vt,xx[:d],strict=True))))) if hasattr(g,'subs')else fmpq(g)for g in Lb]
         dy=matdyad([U0],[V0]);XP=SI*rows(dy,I0);assert S*XP==dy and XP[73,0]
         G0=join(H,dy);J0=ys(G0.transpose());XC=rows(G0,J0).inv()*rows(goal,J0)
         assert G0*XC==goal
         X0=[[U[g],Y,V[g]]for g,Y in zip(I,XC.tolist(),strict=False)]+[[U0,XC.tolist()[-1],V0]]
         X0,_=merge(X0);u0=[str(v)for v in xx];Ans.append(dict(parameters=u0,active=len(X0)))
         if len(X0)<74:
           fn=f'2x6x8_m{len(X0)}_Q_F387-mixed-pole-Segre-chart.txt.gz';sha=put_exact(q,X0,fn);Ans[-1].update(sha=sha,archive=fn)
      out0['rational_points']=Ans
    else:
      out0['outcome']='positive dimensional outside-old-span component'
      out0['equations']=list(map(str,Q))
    count[out0['outcome']]+=1;out.append(out0);print(out0,time.perf_counter()-t0,flush=True)
    (p/f'F387-ORLY74-MIXED-POLE-SMALL-SEGRE-CHARTS-cap{cap}.json').write_text(json.dumps(dict(source=path,records=out,counts=count,seconds=time.perf_counter()-t0),separators=(',',':'))+'\n')
 print('complete',count,time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
