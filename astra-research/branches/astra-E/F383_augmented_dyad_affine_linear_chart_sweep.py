"""Linear closure for all 192 affine Segre charts at a rank-73 pole."""
from collections import Counter
from itertools import product,combinations_with_replacement
from flint import fmpq,fmpq_poly,fmpq_mat,nmod_mat
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F175_r45_independent_receiver_atlas import p
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
import time,sys,json
def sweep(S,H,a,c,pr=65521,max_exact=6):
 r=S.ncols()
 I=ys(S.transpose());SI=rows(S,I).inv();J=sorted(set(range(a*c))-set(I));K=rows(S,J)*SI
 Hd=null(H.transpose()).transpose()
 def mod(M):return nmod_mat(M.nrows(),M.ncols(),[int(w.numerator)*pow(int(w.denominator),-1,pr)%pr for w in M.entries()],pr)
 Nm=mod(K)
 def dr(M,i):return rows(M,i)
 def mm(M,i):return nmod_mat(len(i),M.ncols(),[M[u,v]for u in i for v in range(M.ncols())],pr)
 def mk(n,a,c,i,j,q=True):
    F=fmpq_mat if q else (lambda a,b:nmod_mat(a,b,pr))
    U,V=F(a,n+1),F(c,n+1);U[i,0]=V[j,0]=1;h=1
    for i0 in range(a):
      if i0!=i:U[i0,h]=1;h+=1
    for j0 in range(c):
      if j0!=j:V[j0,h]=1;h+=1
    assert h==n+1;return U,V
 def coeff(U,V):
   nz=U.ncols();z=list(combinations_with_replacement(range(nz),2));z.sort(key=lambda i:(i[0]==0,i))
   a,c=U.nrows(),V.nrows();T=[]
   for i,j in product(range(a),range(c)):
      T.append([U[i,u]*V[j,v]+(U[i,v]*V[j,u]if u!=v else 0)for u,v in z])
   return z,T
 def run0(i,j,q):
    # Polynomial coordinates represented by affine-linear forms in active variables.
    n=a+c-2;U,V=mk(n,a,c,i,j,q)
    F=fmpq_mat if q else (lambda a,b:nmod_mat(a,b,pr))
    for k in range(n+1):
       z,T=coeff(U,V);D=fmpq_mat(T)if q else nmod_mat(T,pr)
       E=rows(D,J)-K*rows(D,I)if q else mm(D,J)-Nm*mm(D,I)
       R,l=E.rref();h=len(z)-(n+1)
       P=[]
       for u in range(l):
           if any(R[u,j]for j in range(h)):continue
           w=[R[u,j]for j in range(h,h+n+1)]
           P.append(w)
       if not P:return U,V,E,z
       # z affine part is [x0²,x0*x1,...], P x=0 with x0=1.
       G=fmpq_mat(P)if q else nmod_mat(P,pr)
       if q:N=null(G)
       else:N,n0=G.nullspace();N=nmod_mat(N.nrows(),n0,[N[i,j]for i in range(N.nrows())for j in range(n0)],pr)
       i0=next((i for i in range(N.ncols())if N[0,i]),None)
       if i0 is None:return None
       W=F(N.nrows(),N.ncols());v0=N[0,i0]
       for u in range(N.nrows()):W[u,0]=N[u,i0]/v0
       ix1=[i for i in range(N.ncols())if i!=i0]
       for j,v in enumerate(ix1,1):
          for u in range(N.nrows()):W[u,j]=N[u,v]-N[0,v]*W[u,0]
       assert W.ncols()<=n
       U=U*W;V=V*W;n=W.ncols()-1
    raise AssertionError('no progress')
 hist=Counter();rays=[];paths=[]
 for i,j in product(range(a),range(c)):
    X=run0(i,j,False)
    if X is None:
       hist['modular inconsistency guide only']+=1
       continue
    U,V,E,z=X;n=U.ncols()-1;hist[f'modular free {n}']+=1
    if n>max_exact:continue
    Y=run0(i,j,True)
    if Y is None:hist['rational linear contradiction']+=1;continue
    U,V,E,z=Y;n=U.ncols()-1;hist[f'exact free {n}']+=1
    if n==0:
       G=matdyad([U.entries()],[V.entries()])
       if any((Hd*G).entries()):
           X=SI*rows(G,I);assert S*X==G
           rays.append((U.entries(),V.entries(),X))
    else:
       paths.append(dict(chart=[i,j],free=n,qcoords_A=[[str(v)for v in L]for L in U.tolist()],qcoords_C=[[str(v)for v in L]for L in V.tolist()],
           exact_normals=[[str(v)for v in L]for L in E.tolist()if any(L)],monomials=z))
 return hist,rays,paths

def run(arc,point):
 t0=time.perf_counter();J=json.loads((p/arc).read_text());q,T=get(J['source']);n=len(T);a,b,c=[len(U)for U in T[0]]
 A,B,C=[[U[j]for U in T]for j in range(3)];goal=matdyad(A,C)*fmpq_mat(B)
 r=next(R for R in J['arcs']if R.get('exact'));t=fmpq(point);P=[]
 for U in r['numerators']:
    z=fmpq_poly()
    for i,w in U:z[i]=fmpq(w)
    P.append(z)
 def aff(off,d):return [[u(t)for u in primitive(P[off+g*d:off+(g+1)*d])]for g in range(n)]
 U,V=aff(0,a),aff(n*(a+b),c);M=matdyad(U,V);I=ys(M);H=cols(M,I);Z=join(H,goal);S=cols(Z,ys(Z))
 assert H.ncols()==73 and S.ncols()==74
 hist,rays,paths=sweep(S,H,a,c)
 out=dict(source=arc,point=point,charts=hist,rays=[[[str(w)for w in A],[str(w)for w in C]]for A,C,X in rays],small_exact_charts=paths,archives=[],scope='All affine pivot charts screened heuristically mod p; exact small chart linear consequences and exact rank-one rays only. Modular inconsistency is not a Q no-rational-point proof.')
 for x,y,z in rays:
    G0=join(H,S*z);J0=ys(G0.transpose());XC=rows(G0,J0).inv()*rows(goal,J0)
    X=[[U[g],Y,V[g]]for g,Y in zip(I,XC.tolist(),strict=False)]+[[x,XC.tolist()[-1],y]]
    X,_=merge(X)
    if len(X)<74:
      fn=f'2x6x8_m{len(X)}_Q_F383-augmented-affine-pole.txt.gz';sha=put_exact(q,X,fn);out['archives'].append([fn,sha])
 out['seconds']=time.perf_counter()-t0
 dest=p/f'F383-ORLY74-MIXED-POLE-AFFINE-CHARTS-{point.replace("/","_")}.json'
 dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
 print({k:v if k not in ('rays','small_exact_charts')else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
