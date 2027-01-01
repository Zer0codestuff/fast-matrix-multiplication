import json
from fractions import Fraction as F
S=10**20
def cd(a,b):return (a+b-1)//b
def ml(a,b):return a*b//S
def mh(a,b):return cd(a*b,S)
def dl(a,b):return a*S//b
def dh(a,b):return cd(a*S,b)
def exp(x):
 assert 0<=x<=7*S
 l=h=L=H=S
 for i in range(1,61):
  l=l*x//(S*i);h=cd(h*x,S*i);L+=l;H+=h
 return L,H+h
def em(x):
 l,h=exp(x);return dl(S,h),dh(S,l)
def loglo(x):
 assert x>=S
 t=dl(x-S,x+S);t2=ml(t,t);z=t;r=0
 for i in range(64):
  r+=z//(2*i+1);z=ml(z,t2)
 return 2*r
def ab(L):
 e0,e1=exp(L);a0=S-dh(L,e0-S);a1=S-dl(L,e1-S)
 return a0,a1,L-a1,L-a0
assert exp(S//10)[1]<9*S//8
assert (1-F(1,600))*F(9,25)-(1+F(10,9))*F(4,27)-2*F(3,5)*F(2,9)*F(1,20)>0
assert ab(7*S)[0]>99*S//100
assert exp(S)[1]<272*S//100
assert dl(2*em(S)[0]-em(6*S)[1],exp(S)[1])>26*S//100
assert mh(dh(199*S,99*S),em(198*S//100)[1])<28*S//100
n0=cd(S-em(2*S)[0],3)
assert n0<289*S//1000 and cd(n0,3)<97*S//1000 and cd(2*n0,9)<65*S//1000
assert F(56,272)/F(28,100)>F(85,100)**2
assert (1-F(289,1000))*F(85,100)**2-2*F(97,1000)*F(85,100)-(1+F(100,26))*F(65,1000)>0
L=S//10;c=0;minD=None;minE=None
while L<7*S:
 h=min(L*L//(100*S),S//50,7*S-L);assert h>0
 R=L+h;a0,_,b0,_=ab(L);_,a1,_,b1=ab(R);assert b0>a1>0
 A0=ml(a0,exp(a0)[0]);A1=mh(a1,exp(a1)[1])
 r=dl(ml(a1+S,em(a1)[0])-em(b0)[1],A1);T=dh(mh(a0+S,em(a0)[1])-em(b1)[0],A0);assert 0<r<=T
 z=loglo(dl(b0,a1));s=ml(ml(b0,em(b1)[0]),ml(z,z))
 for j in range(64):
  v=a1+(b0-a1)*j//64;w=a1+(b0-a1)*(j+1)//64;z=loglo(dl(v,a1))
  s+=ml(ml(ml(w-v,v),em(w)[0]),ml(z,z))
 W=dl(dl(s,A1),T);N0=cd(mh(a1,S-em(2*a1)[0]),3);N1=cd(N0,3);N2=cd(2*N0,9)
 D=ml(S-N0,W)-mh(S+dh(S,r),N2);E=ml(D,D)-mh(mh(4*N1,N1),W)
 assert D>0 and E>0
 minD=D if minD is None else min(D,minD);minE=E if minE is None else min(E,minE)
 L=R;c+=1
s=0
for i in range(100,600):
 x=i*S//100;y=(i+1)*S//100;z=loglo(x);s+=ml(ml(S//100,y),ml(em(y)[0],ml(z,z)))
assert s>56*S//100
print(json.dumps(dict(scale=S,middle_intervals=c,middle_integral_cells=64*c,large_integral_cells=500,large_integral_lower=s,min_middle_D=minD,min_middle_squared_margin=minE),sort_keys=True))
