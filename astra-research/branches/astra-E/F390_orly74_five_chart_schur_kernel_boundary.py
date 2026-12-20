"""Exact generic criterion identifying where a compatible five-chart dyad drop could occur."""
from itertools import product
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F386_orly74_exact_five_parameter_schur_proof import mul,bareiss
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path):
 tt=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['source']).read_text())
 q,T=get(J['raw']);A0,B0,C0=[[U[i]for U in T]for i in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A0,B0,C0)]
 F=fmpq_mpoly_ctx.get(('x','y'))
 cv=lambda H:F.from_dict({(i,j):fmpq(w)for i,j,w in H});Z=F.constant(0)
 raw=list(map(cv,K['numerators']));DEN=cv(K['denominator']);DEL=cv(J['denominator']);DA=list(map(cv,J['polynomial_A_denominators']))
 U=[[p*DA[g]//DEN for p in raw[g*a:(g+1)*a]]for g in range(n)]
 assert all(v*DEN==u*DA[g]for g,V in enumerate(U)for v,u in zip(V,raw[g*a:(g+1)*a],strict=True))
 L=sum(J['C_shift_slots'],[]);DC=[[fmpq(0)]*c for g in L]
 for V,H in zip(DC,J['C_shift_entries'],strict=True):
   for j,w in H:V[j]=fmpq(w)
 P=[[u[i]*v[j]for u,v in zip(U,C0,strict=True)]for i,j in product(range(a),range(c))]
 QR=[[U[g][i]*v[j]for g,v in zip(L,DC,strict=True)]for i,j in product(range(a),range(c))]
 W=[list(map(cv,U))for U in J['W_numerators']]
 X=mul(P,W,Z);EN=[[u*DEL-v for u,v in zip(a,b,strict=True)]for a,b in zip(QR,X,strict=True)]
 E0=fmpq_mat([[w(0,0)for w in V]for V in EN]);ie=ys(E0);je=ys(cols(E0,ie).transpose())
 BL=[raw[n*a+g*b:n*a+(g+1)*b]for g in L];T0=fmpq_mat([[w(0,0)for w in V]for V in BL]);ib=ys(T0);jb=ys(cols(T0,ib).transpose())
 assert len(ie)==len(je)==5 and len(ib)==len(jb)==11
 def mdet(U,si,sj):
     _,p=bareiss([[U[i][j]for j in sj]for i in si],[[]for _ in si],F)
     assert p(0,0)
     return p
 def normalized(U,si,sj):
     G=[];L=[]
     for i in si:
        V=[U[i][j]for j in sj];g=next(w for w in V if w)
        for w in V:
           if w:g=g.gcd(w)
           if g.total_degree()==0:break
        assert g(0,0)
        G.append(g);L.append([w//g for w in V])
     P=mdet(L,list(range(len(si))),list(range(len(sj))))
     return P,G
 print('pinned residual and B minors',je,ie,jb,ib,flush=True)
 ed,eg=normalized(EN,je,ie);bd,bg=normalized(BL,jb,ib)
 print('reduced minor degrees',ed.total_degree(),bd.total_degree(),flush=True)
 def dump(H):return [[int(i),int(j),str(w)]for (i,j),w in sorted(H.to_dict().items())]
 def fac(D):return [[dump(w),int(e)]for w,e in D.factor()[1]]
 J0=DEN*DEL
 for d in DA:J0=J0*d//J0.gcd(d)
 base_factors=fac(J0);E_factors=fac(ed)+sum([fac(v)for v in eg],[]);B_factors=fac(bd)+sum([fac(v)for v in bg],[])
 print('sizes and minor factorizations',len(ie),len(ib),ed.factor(),bd.factor(),flush=True)
 O=dict(source=path,exact_residual_image_rank=5,exact_Bcore_rank=11,minor_E_rows=je,minor_E_cols=ie,minor_B_rows=jb,minor_B_cols=ib,
        Eminor=dump(ed),Bminor=dump(bd),Eminor_row_factors=list(map(dump,eg)),Bminor_row_factors=list(map(dump,bg)),E_factors=E_factors,B_factors=B_factors,known_base_pole_factors=base_factors,seconds=time.perf_counter()-tt,
        scope='Outside the saved exact A/Schur denominators and vanishing loci of both pinned minors (and singular chosen E kernel frames), the combined residual images are independent and B_H has full row rank. Then a dyad kernel is exactly a kernel of the 11×11 Schur operator on H and is incompatible with target B_H; no regular-z B-deletion or pair merge claim here.')
 (p/'F390-ORLY74-FIVE-CHART-SCHUR-RANK-BOUNDARY.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
 print('seconds',time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1])
