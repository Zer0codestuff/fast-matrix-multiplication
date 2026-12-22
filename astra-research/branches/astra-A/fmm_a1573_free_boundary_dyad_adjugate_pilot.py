"""Low-degree 9-minor equations for C+x_A L_B L_C, with movable reference."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact

P=1009
DIM=9
def piv(M):
 Q,r=M.rref()
 return [next(j for j in range(M.ncols())if Q[i,j])for i in range(r)]
def shear(K,U,V,d,mod=None):
 n=K.rows if mod is None else K.nrows()
 if mod is None:
    c=list(K.rref()[1]);r=list(K[:,c].T.rref()[1]);tp=sp.Matrix
 else:
    c=piv(K);r=piv(nmod_mat([[int(K[i,j])for i in range(n)]for j in c],mod))
    tp=lambda t:nmod_mat(t,mod)
 r0=[i for i in range(n)if i not in r];c0=[j for j in range(n)if j not in c]
 def ext(M,R,C):return M.extract(R,C) if mod is None else tp([[int(M[i,j])for j in C]for i in R])
 if len(r)<7:return len(r),lambda v:0
 Ki=ext(K,r,c).inv()
 # Basis-independent up to nonzero rank-pivot scalar and a permutation sign.
 G=ext(U,r0,[0,1])-ext(K,r0,c)*Ki*ext(U,r,[0,1]) if r0 else None
 H=Ki*ext(U,r,[0,1])
 B=Ki*ext(K,r,c0) if c0 else None
 def go(x):
    N=V(x);e=d(x)
    V0=ext(N,[0,1],c)
    E=(sp.eye(2) if mod is None else tp([[1,0],[0,1]]))*e+V0*H
    if not r0:return E.det()
    W=V0*B-ext(N,[0,1],c0)
    S=[[0]*len(c0)+[G[i,j]if mod is None else int(G[i,j])for j in range(2)]for i in range(len(r0))]
    S += [[W[i,j]if mod is None else int(W[i,j])for j in range(len(c0))]+[E[i,j]if mod is None else int(E[i,j])for j in range(2)]for i in range(2)]
    return tp(S).det()
 return len(r),go
def op(H,h,f,u,v,mod=None):
 a,b=(h+1)%3,(h+2)%3;n=DIM
 order=lambda j,i,k:tuple((j if s==h else i if s==a else k)for s in range(3))
 slices=[[[int(H.get(order(j,i,k),0))for k in range(n)]for i in range(n)]for j in range(n)]
 def mat(x):
    A=[[sum(v*s[i][j]for v,s in zip(x,slices))for j in range(n)]for i in range(n)]
    return sp.Matrix(A) if mod is None else nmod_mat([[x%mod for x in r]for r in A],mod)
 N=mat(f)
 if not N.det():return None
 G=N.inv();X=mat(u);Y=mat(v);GX=G*X;GY=G*Y
 K=X*GY-Y*GX
 col=lambda M: M[:,8] if mod is None else nmod_mat([[int(M[i,8])]for i in range(n)],mod)
 U0,U1=col(Y*G),col(-X*G)
 bm=lambda V:sp.Matrix(V) if mod is None else nmod_mat(V,mod)
 U=bm([[U0[i,0],U1[i,0]]if mod is None else [int(U0[i,0]),int(U1[i,0])]for i in range(n)])
 def V(x):
    row=bm([x]);R0=row*GX;R1=row*GY
    return bm([[R0[0,i]if mod is None else int(R0[0,i])for i in range(n)],[R1[0,i]if mod is None else int(R1[0,i])for i in range(n)]])
 def d(x):
    return 1+sum(x[i]*G[i,8] for i in range(n)) if mod is None else (1+sum(x[i]*int(G[i,8])for i in range(n)))%mod
 return shear(K,U,V,d,mod)
def recover(g,mod=None):
 x0=[0]*DIM;z=g(x0);ev=[]
 for j in range(DIM):
    x=[0]*DIM;x[j]=1;t=g(x);x[j]=-1;u=g(x)
    if mod is None:ev.append([(t-u)/2,(t+u-2*z)/2])
    else:ev.append([(int(t)-int(u))*pow(2,-1,mod)%mod,(int(t)+int(u)-2*int(z))*pow(2,-1,mod)%mod])
 L=[int(z)%mod if mod else z]+[a for a,b in ev]+[b for a,b in ev]
 for i,j in it.combinations(range(DIM),2):
    x=[0]*DIM;x[i]=x[j]=1
    v=g(x)-z-sum(ev[k][0]+ev[k][1] for k in (i,j))
    L.append(int(v)%mod if mod else v)
 return L
def main():
 H={t:int(v)for t,v in exact().items()if 9 not in t};rr=random.Random(582384)
 R=[]
 for axis in range(3):
    maps=[];hist=co.Counter();span=[];symbols=sp.symbols('x:9')
    mon=[sp.Integer(1),*symbols,*[x**2 for x in symbols],*[symbols[i]*symbols[j]for i,j in it.combinations(range(DIM),2)]]
    for j in range(100):
      h=(axis+1+j%2)%3
      f,u,v=[[rr.randint(-2,2)for _ in range(DIM)]for _ in range(3)]
      f[-1]=1;u[-1]=v[-1]=0
      data=op(H,h,f,u,v,P)
      if data is None:continue
      rank,g=data;hist[(h,rank)]+=1
      l=recover(g,P)
      if nmod_mat(span+[l],P).rank()<=len(span):continue
      span.append(l)
      data=op(H,h,f,u,v)
      if data[0]!=rank:raise ValueError((h,rank,data[0]))
      L=recover(data[1])
      for _ in range(5):
         x=[rr.randint(-4,4)for _ in range(DIM)]
         xs=dict(zip(symbols,x))
         q=sum(v*m.subs(xs)for v,m in zip(L,mon))
         assert q==data[1](x)
      p=sp.Poly(sum(v*m for v,m in zip(L,mon)),*symbols,domain=sp.QQ).clear_denoms()[1].primitive()[1]
      maps.append(dict(held=h,base_rank=rank,f=f,u=u,v=v,const_coeff=str(p.TC()),polynomial=str(p.as_expr()),factored=str(sp.factor(p.as_expr()))))
      print(axis,j,len(span),rank,maps[-1]['factored'],flush=True)
    equations=[sp.sympify(v['polynomial'])for v in maps]
    groebner=sp.groebner(equations,*symbols) if equations else []
    print(axis,dict(hist),'span',len(span),'grob',groebner,flush=True)
    R.append(dict(axis=axis,hist=[[h,r,c]for (h,r),c in hist.items()],linear_span=len(span),maps=maps,groebner=list(map(str,groebner))))
 with Path('FMM-A1573-free-boundary-dyad-adjugate-pilot-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
