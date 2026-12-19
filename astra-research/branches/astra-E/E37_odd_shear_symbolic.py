"""Uniform coefficient formulas for odd LITA after B's explicit fill and E37 shear."""
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
from time import perf_counter
from collections import Counter
import json,sys
from five_cut_symbolic import K,m,zero as z,one as o,eval_at
from five_cut_transport import HERE,ROOT,construct
L,D=4,5;INIT=(0,1,2,3,L,D);N=m+5;t=m+3
U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._sum=lambda a:sum(a,z)

def v_sum(names,F,include_D=True):
 J=sorted({j for j in names if j>=6})
 return sum((F(j) for j in (*((0,1,2,3,L,D) if include_D else (0,1,2,3,L)),*J)),z)+(m-len(J))*F(max(J,default=5)+1)

class Coord:
 def __init__(self,a,b,V,cut=(3,)):
    self.axis=a;self.row,self.col=b;self.V=V;self.cut=cut;self.D=D;self.w=-t;self.defects={j:Def(self,j) for j in (0,3)}
    self.q=sum((self.entry(i,D,D) for i in range(4)),z)/4
 def weight(self,i):return -t if i==D else o
 @memo(4096)
 def raw(self,r,s):
    if (r==(0,D) and self.axis in (0,1)):return z
    if self.axis==0 and r[0]==1 and r[1] in self.cut:r=(1,0)
    if self.axis==2 and s[0]==1 and s[1] in self.cut:return z
    if s!=(0,D):return o if (r,s)==(self.row,self.col) else z
    if self.axis not in (0,2):return o if (r,s)==(self.row,self.col) else z
    k,j=r
    if k or j==D:return z
    if j==L:
        return self.raw((1,0),(1,L))-v_sum((*self.V,self.row[1],self.col[1]),lambda i:self.raw((0,i),(0,i))+(self.raw((1,i),(1,i)) if i!=L else z),False)
    u=-self.raw((0,j),(0,j))-self.raw((0,j),(0,L))
    return u+(self.raw((1,0),(1,j))-self.raw((1,j),(1,j)) if j else z)
 @memo(4096)
 def hp(self,a,i,s):
    # Physical row action P' applied to an adapted column.
    if i==D:return z if a else (self.raw((0,L),s)-self.raw((0,D),s))/t
    if a:return -self.raw((1,L),s)-(self.raw((1,i),s) if i!=L else z)
    if i==L:return self.raw((0,L),s)+self.raw((1,L),s)-v_sum((*self.V,s[1],self.row[1],self.col[1]),lambda j:self.raw((0,j),s) if j!=L else z,False)
    return self.raw((0,i),s)+self.raw((1,i),s)+self.raw((1,L),s)
 @memo(4096)
 def entry(self,k,i,j):
    a,b=divmod(k,2);c=(0,D)
    if i==D and a:return z
    if j==D:return self.hp(a,i,(1,L))/t-self.hp(a,i,c) if b else self.hp(a,i,c)
    H=self.hp(a,i,(0,L))+self.hp(a,i,c)+(self.hp(a,i,(0,j)) if j!=L else z)
    if not b:return H
    J=self.hp(a,i,(1,j))
    if j==L:J-=v_sum((*self.V,i,self.row[1],self.col[1]),lambda k:self.hp(a,i,(1,k)) if k!=L else z,False)
    return J-H
class Def:
 def __init__(self,c,k):self.c=c;self.k=k
 def __getitem__(self,j):
    c=self.c;a,b=(0,2) if self.k==0 else (1,3)
    return v_sum((*c.V,j,c.row[1],c.col[1]),lambda i:c.weight(i)*(c.entry(a,i,j)+c.entry(b,i,j)))
class View:
 def __init__(self,c):
    self.c=c;X=c.entry;self.gamma=(X(0,2,2)+X(1,2,3)+X(2,3,2)+X(3,3,3))/3
    self.tot=v_sum((*c.V,c.row[1],c.col[1]),lambda j:X(3,j,j)-X(0,j,j),False)/t
    self.last=self.gamma-4*(t-1)*c.q-(X(3,D,D)-X(0,D,D)-self.tot)/2-X(0,D,D)
 @memo(4096)
 def entry(self,k,i,j):
    X=self.c.entry
    if j==D:h=self.last if k%2==0 else self.tot-self.last
    else:h=self.gamma-X(0,j,j) if k%2==0 else X(3,j,j)-self.gamma
    return X(k,i,j)+(h if k<2 else -h)
 @memo(4096)
 def half_sum(self,k,i,j):
    c=self.c
    return v_sum((*c.V,i,j,c.row[1],c.col[1]),lambda l:c.weight(l)*(self.entry(k,j,l)+self.entry(k,l,i)))/2
def value(ax,rc,g,cut=(3,)):
 k,V,r=g;c=Coord(ax,rc,V,cut);v=View(c);Y=v.entry;G=v.gamma
 if k=='edge':return U._edge_recipe(v,*V)[r//3][(ax+r)%3]
 if k=='cube':
    i,j,l=V;return U._cycle(v,*V,r)*c.weight(V[ax])*(-1 if ax==2 and r else 1)
 if k=='tri':return U._mixed_factors((v,v,v),*V,r)[ax]*c.weight(V[ax])
 if k=='vert':
    i,=V;u=Y(1,i,i)+G;e=Y(2,i,i)+G;pi=(ax+r)%3
    if r<3:
        if pi==2:return v.half_sum(0,i,i)-t*(Y(1,i,D)+Y(2,D,i))+(N-4)*G-c.defects[0][i]
        return (2*u,e)[pi]
    if pi==2:return v.half_sum(3,i,i)-t*(Y(1,D,i)+Y(2,i,D))+(N-4)*G-c.defects[3][i]
    return (-2*e,u)[pi]
 if k=='column':
    i,j=V;pi=(ax+r)%3
    if r<3:Z=(c.defects[0][i],Y(0,i,j)+Y(1,i,j),Y(2,i,j)-Y(2,i,i))
    else:Z=(-c.defects[3][i],Y(2,i,j)+Y(3,i,j),Y(1,i,j)-Y(1,i,i))
    return Z[pi]*(c.weight(i) if ax==0 else c.weight(j) if ax==1 else o)
 if k=='boundary':
    i,=V
    if r<2:
        a=(Y(3*r,i,D)+Y(3*r,D,i)+(t*Y(3*r,D,D)-G)/(N-3))
        return a*(t*(N-3) if ax==0 else (-1 if ax==2 and r else 1))
    if r<14:
        e=((i,i,D),(i,D,i),(i,D,D),(D,i,i),(D,i,D),(D,D,i))[(r-2)//2]
        return U._mixed_factors((v,v,v),*e,r%2)[ax]*c.weight(e[ax])
    i,j=(i,D) if r<21 else (D,i);a=U._seeds(v,i,j)
    b=list(U._heptad((a,a,a)))[(r-14)%7][ax]
    return b*(c.weight(i) if ax==0 else c.weight(j) if ax==1 else 2)
 if k=='center':
    a,b,c0,e=(Y(i,D,D) for i in range(4));h,u,v0=e-a,a+c0,a+b;s=N-3;k0=2*t-1;f=4*t-3
    aq=k0*(16*t**3-4*t*t-9*t+6)*c.q/6;bh=k0*(8*t*t+4*t-3)*h/6;ch=(8*t**3-11*t+6)*h/(6*s)
    p0=-v.half_sum(0,D,D)-G+4*aq-bh;p1=v.half_sum(3,D,D)+G-4*aq-bh;p2=v.half_sum(3,D,D)-v.half_sum(0,D,D)+ch
    x=2*s*u+k0*(v0+h);y=k0*(u+h)+2*s*v0;z0=k0*u+2*s*(v0+h);w=2*s*(u+h)+k0*v0;plus=2*s*(u-v0)+k0*h;minus=2*s*(v0-u)+k0*h
    w0=((p0,x,y),(p1,z0,w),(p2,plus,minus))[r//3][(r+ax)%3]
    return w0*((2*t*t/f if r<6 else t*t/(2*s*f)) if ax==0 else o)
 raise ValueError(g)
def coords(axis,Vs,cut=(3,)):
    c=tuple(product(range(2),Vs));r=c+(((0,D),) if axis==2 else ());s=c+(((0,D),) if axis==1 else ());r=tuple(q for q in r if not (axis==0 and q[0]==1 and q[1] in cut));s=tuple(q for q in s if not (axis==2 and q[0]==1 and q[1] in cut));return product(r,s)
def run(path):
    hits=json.load(open(path));check=[];t0=perf_counter()
    for (a,b,f,l,k),Ts in hits:
        V=tuple(int(j) if j not in ('u0',) and int(j)<4 else (6 if j=='u0' else L if int(j)==15 else D) for j in l);g=f,V,k
        for axis in (0,2):
            if not (a if axis==0 else b):continue
            R=tuple(coords(axis,tuple(range(5))+tuple(range(6,9 if 6 in V else 8))));n0=0
            for rc in R:
                h=value(axis,rc,g)
                assert not h,(axis,rc,g,h)
                n0+=1
            check.append((axis,g,len(Ts),n0))
    out=dict(d_domain='d >= 5; m=d-5. Unavailable template equalities omitted',targets=check,total_coeffs=sum(t[3] for t in check),elapsed=perf_counter()-t0)
    (HERE/'E37-odd-shear-uniform-zero-certificate.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='targets'},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]))
