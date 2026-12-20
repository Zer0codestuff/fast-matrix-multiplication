"""Find an exact fixed affine displacement family over a nonlinear A curve."""
from itertools import product
from flint import fmpq,fmpq_poly,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F205_multivariate_B_pencil_Krylov import closure
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run():
  tt=time.perf_counter();J=json.loads((p/'F352-ORLY74-FIXED-C-NONLINEAR-RATIONAL-ARCS-k30-p2305843009213693951.json').read_text())
  K=json.loads((p/'F407-ORLY74-FIXED-C-AFFINE-CARRIER-KRYLOV.json').read_text())
  q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
  P0=matdyad(A,C);pin=ys(P0.transpose());Y=P0*fmpq_mat(B)
  O=[]
  for R in J['arc_records']:
    if not R.get('exact'):continue
    D=fmpq_poly(list(map(fmpq,R['denominator'])));U=[]
    for L in R['numerators']:
       V=fmpq_poly()
       for i,w in L:V[i]=fmpq(w)
       U.append(V)
    data=[]
    for t in (fmpq(1,7),fmpq(-2,9),fmpq(3,5)):
       if not D(t):continue
       d=D(t);A0=[[u(t)/d for u in U[g*a:(g+1)*a]]for g in range(n)]
       B0=fmpq_mat([[u(t)/d for u in U[n*a+g*b:n*a+(g+1)*b]]for g in range(n)])
       P=matdyad(A0,C);assert P*B0==Y
       I=pin if rows(P,pin).det() else ys(P.transpose());assert len(I)==n
       PI=rows(P,I).inv();D0=sorted(set(range(a*c))-set(I));PD=rows(P,D0)
       data.append((t,PI,D0,PD,I,B0))
    for L in K['carriers']:
      if L['index']not in [0,1,2,20]:continue
      pts=[];dirs=[[[fmpq(w)for w in V]for V in P]for P in L['directions']];N=[matdyad(U,C)for U in dirs]
      for t,PI,I0,PD,I,B0 in data:
        M=[PI*rows(V,I)for V in N];E=[rows(V,I0)-PD*U for V,U in zip(N,M,strict=True)]
        fail=[i for i,V in enumerate(E)if any((V*B0).entries())]
        Y0=closure(B0,M,E)if not fail else None
        good=[]
        if Y0 is None:
           good=[i for i in range(len(N))if i not in fail and closure(B0,[M[i]],[E[i]])is not None]
        pts.append([str(t),None if Y0 is None else Y0.ncols(),fail,good])
      rec=dict(nonlinear_arc=R['tag'],affine_carrier=L['index'],dimension=L['dimension'],tests=pts);O.append(rec);print(rec,time.perf_counter()-tt,flush=True)
  (p/'F414-ORLY74-NONLINEAR-AFFINE-TRANSPORT-SCOUT.json').write_text(json.dumps(dict(records=O,seconds=time.perf_counter()-tt,scope='Exact rational at three named parameters only; potentially lifts a fixed affine direction carrier over a nonlinear base.'),separators=(',',':'))+'\n')
if __name__=='__main__':run()
