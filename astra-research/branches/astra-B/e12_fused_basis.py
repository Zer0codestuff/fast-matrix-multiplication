"""Fuse the pinned integer change of basis and LITA's signed adjusted edges."""
from fractions import Fraction as F
from itertools import product
from functools import cache
import random,json
from pathlib import Path


def basis(d):
 L=d-1;S=lambda i,j:int(i==j)-int(i==L and j!=L);T=lambda i,j:int(i==j)+int(i!=L and j==L)
 P=[[0]*(2*d) for _ in range(2*d)];Q=[[0]*(2*d) for _ in range(2*d)]
 for i,j in product(range(d),repeat=2):
    P[i][j]=S(i,j);P[i][j+d]=T(i,j);P[i+d][j+d]=-T(i,j)
    Q[i][j]=T(i,j);Q[i+d][j]=T(i,j);Q[i+d][j+d]=-S(i,j)
 return P,Q

def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def pvec(v):
 d=len(v)//2;n=d-1;x=v[:d];y=v[d:];s=list(x[:n])+[x[n]-sum(x[:n])];t=[y[i]+y[n] for i in range(n)]+[y[n]]
 return [a+b for a,b in zip(s,t)]+[-b for b in t]
def qvec(v):
 d=len(v)//2;n=d-1;x=v[:d];y=v[d:];t=[x[i]+x[n] for i in range(n)]+[x[n]];s=list(y[:n])+[y[n]-sum(y[:n])]
 return t+[a-b for a,b in zip(t,s)]

def fused(M,with_g=False,wide_steiner=False):
 d=len(M)//2;L=d-1;t=d-2;X=d;U=set(range(d-1));
 def a(i,j):return M[i][j]
 def b(i,j):return M[i][j+d]
 def c(i,j):return M[i+d][j]
 def e(i,j):return M[i+d][j+d]
 r0={i:a(i,L) for i in U};r1={i:c(i,L) for i in U};W0={j:c(L,j)+c(L,L) for j in U}
 source={} # Real exceptional rows and columns only.
 rp=[(L,tuple(M[L][j]-sum(M[i][j] for i in U)+M[L+d][j] for j in range(2*d))),(L+d,[-v for v in M[L+d]])]
 for u,v in rp:
    for j,w in enumerate(qvec(v)):source[u,j]=w
 cp=[(L,tuple(row[L] for row in M)),(L+d,tuple(row[L]+sum(row[j+d] for j in U)-row[L+d] for row in M))]
 for v,q in cp:
    for i,w in enumerate(pvec(q)):
        if (i,v) in source and not with_g:assert source[i,v]==w,(i,v,source[i,v],w)
        source[i,v]=w
 rb=[v/(2*t) for v in pvec([row[L+d] for row in M])];cb=[v/(2*t) for v in qvec(M[L])];mid=M[L][d+L]/(4*t*t)
 @cache
 def k00(i,j):return c(i,j)+r1[i]+W0[j]
 def h01(i,j):return e(i,j)+e(L,j)
 @cache
 def raw(k,i,j):
    a0,b0=divmod(k,2);sg=1-2*b0
    if i==X and j==X:return mid
    if j==X:return rb[a0*d+i]
    if i==X:return sg*cb[b0*d+j]
    if i==L or j==L:return sg*source[a0*d+i,b0*d+j]
    K=k00(i,j);H=h01(i,j) if k in (1,3) else None
    if k==0:return a(i,j)+r0[i]+K
    if k==1:return b(i,j)+H-a(i,j)-r0[i]-K
    if k==2:return -K
    return K-H
 g=((a(0,0)-a(0,1)+b(0,1))+(e(0,1)-e(1,1))+(c(0,0)-c(0,1)-c(1,0)+c(1,1)))/3
 rho={L:raw(0,L,L)+raw(2,L,L),**{i:a(i,i)+r0[i] for i in U}};rho[X]=sum(rho.values(),0)/t
 C0={i:raw(2,i,i)+g for i in range(d)};C1={i:raw(3,i,i)-g for i in range(d)}
 C1[X]=-g-raw(1,X,X)-rho[X];C0[X]=(sum(C0.values())+sum(C1[i] for i in range(d)))/t-C1[X]
 bg={j:W0[j]+C0[j] for j in U};dg={j:e(L,j)+C1[j]+C0[j] for j in U};f={i:r0[i]-rho[i] for i in U}
 beta_new={}
 @cache
 def cell(i,j,shift=False):
    if i in U and j in U:
       w=e(i,j)+dg[j];v=c(i,j)+r1[i]+(beta_new[j] if shift else bg[j])
       if with_g=='factory' and i!=j:
          gg=a(i,j)+f[i];bd=b(i,j)-gg;ab=b(i,j)+w;q0=gg+v;q3=v-w;q1=bd-q3
          return (q0,q1,-v,q3),(-w,bd,gg,ab),((bd+w,gg+w) if wide_steiner or (5<=i<d-1 and 5<=j<d-1) else None)
       y0=a(i,j)+v+f[i]
       return (y0,b(i,j)-y0+w,-v,v-w),None,None
    return ((raw(0,i,j)-rho[i]+C0[j],raw(1,i,j)+rho[i]+C1[j],raw(2,i,j)-C0[j],raw(3,i,j)-C1[j]),None,None)
 def pair(i,j):return cell(i,j)[0]
 def install(shift):
    for j in range(5,d-1):beta_new[j]=bg[j]+shift
 if with_g=='factory':return cell,g,install
 Y={}
 for i,j in product(range(d+1),repeat=2):
    for k,v in enumerate(pair(i,j)):Y[k,i,j]=v
 return (Y,g) if with_g else Y


def reference(M):
 d=len(M)//2;t=d-2;X=d;P,Q=basis(d);N=2*d
 E=list(zip(*(mv(P,c) for c in zip(*M))));J=[mv(Q,row) for row in E]
 Y={}
 for a,b in product(range(2),repeat=2):
    for i,j in product(range(d),repeat=2):Y[2*a+b,i,j]=(-1)**b*J[a*d+i][b*d+j]
 for a,b in product(range(2),repeat=2):
    for i in range(d):
        Y[2*a+b,i,X]=sum(Y[2*a+k,i,j] for k in range(2) for j in range(d))/(2*t)
        Y[2*a+b,X,i]=sum(Y[2*k+b,j,i] for k in range(2) for j in range(d))/(2*t)
    Y[2*a+b,X,X]=sum(Y[k,i,j] for k in range(4) for i,j in product(range(d),repeat=2))/(4*t*t)
 g=(Y[0,0,0]+Y[1,0,1]+Y[2,1,0]+Y[3,1,1])/3
 rho={i:Y[0,i,i]+Y[2,i,i] for i in range(d)};rho[X]=sum(rho.values(),0)/t
 c0={i:Y[2,i,i]+g for i in range(d)};c1={i:Y[3,i,i]-g for i in range(d)}
 c1[X]=-g-Y[1,X,X]-rho[X];c0[X]=sum(c0[i]+c1[i] for i in range(d))/t-c1[X]
 out=Y.copy()
 for i,j in product(range(d+1),repeat=2):
    for k,q in enumerate((-rho[i]+c0[j],rho[i]+c1[j],-c0[j],-c1[j])):out[k,i,j]+=q
 return out

class V:
    adds=scales=0
    def __init__(self,x):self.x=x
    def __add__(self,y):
        if not isinstance(y,V):
            assert y==0; return self
        V.adds+=1;return V(self.x+y.x)
    __radd__=__add__
    def __neg__(self):return V(-self.x)
    def __sub__(self,y):return self+-y
    def __mul__(self,y):
        if y not in (-1,1):V.scales+=1
        return V(self.x*y)
    __rmul__=__mul__
    def __truediv__(self,y):return self*F(1,y)
    def __eq__(self,y):return self.x==(y.x if isinstance(y,V) else y)

def run():
 rng=random.Random(60113);checks=0;counts=[]
 for d in (4,5,8,13,16,25):
    for _ in range(2):
        M=[[F(rng.randrange(-4,6),rng.randrange(1,12)) for j in range(2*d)] for i in range(2*d)]
        V.adds=V.scales=0;A=fused([[V(v) for v in row] for row in M]);B=reference(M)
        assert A==B,[(k,A[k].x,B[k]) for k in A if A[k]!=B[k]][:5];checks+=len(A)
        core=12*d*d+45*d
        assert V.adds+V.scales<=core,(d,V.adds,V.scales,core)
        if _==0:counts.append((d,V.adds,V.scales,core))
 # Replace the base+Lift ledger in the shifted-table guarantee. H is retained.
 D=json.loads(Path('E12-SHIFTED-TABLE-BUDGET.json').read_text());a,b,c=D['polynomial_coefficients_after_7r'];
 new=[a-42,b+99,c-39];assert new==[64,813,-705]
 def r(d):return (8*d**3+36*d*d-83*d-42)//3
 def budget(d):return 7*r(d)+new[0]*d*d+new[1]*d+new[2]
 def gap(d,b):return ((2*d-5)*(2*d)**2-r(d))*(2*b-1)-(budget(d)-(2*d-5)*(2*d)*(2*d-1))
 cross={}
 for b in (2,3,4,5):
    d=next(i for i in range(13,1000) if gap(i,b)>0);v=[gap(d+j,b) for j in range(4)];w=[v[j+1]-v[j] for j in range(3)];u=[w[j+1]-w[j] for j in range(2)];assert w[0]>0 and u[0]>0 and u[1]>u[0]
    cross[b]=dict(d_min=d,positive_margin=v[0],previous=None if d==13 else gap(d-1,b))
 out=dict(exact_dense_checks=checks,raw_adjusted_cost_checks=counts,per_leg_fused_cost_polynomial=[20,62,8],polynomial_coefficients_after_7r=new,
   examples=[dict(d=d,rank=r(d),linear=budget(d)) for d in (13,25,40,67,100)],crossover=cross)
 Path('E12-FUSED-BASIS-BUDGET.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
if __name__=='__main__':run()
