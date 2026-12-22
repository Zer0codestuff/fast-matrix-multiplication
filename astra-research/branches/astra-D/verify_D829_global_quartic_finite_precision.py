#!/usr/bin/env python3
"""Conservative rational constants for finite-u full-output single-run L4 contraction."""
from verify_D823_DPS48_stochastic_rounding_variance import Q, Path, json, ast, vvmap, sqdiag
from math import isqrt
from fractions import Fraction

def root_cap(x,d=2,N=2**24):
 assert x>=0
 if not x:return Q(0)
 z=(x.numerator*N**d+x.denominator-1)//x.denominator
 if d==2:w=isqrt(z)
 else:
  assert d==4;w=isqrt(isqrt(z))
 if w**d<z:w+=1
 q=Q(w,N);assert q**d>=x
 return q
R2=root_cap(Q(2));R3=root_cap(Q(3));R34=root_cap(Q(3),4)

def trace(text,n,r):
 # Each exact affine form is the signed ideal coefficient row q plus j->a_j
 # offsets from all earlier rounded additions. Intermediate scalings exact.
 G=[];T={f'i{j}':(tuple(Q(i==j)for i in range(n)),{})for j in range(n)}
 def scale(v,s):return(tuple(s*x for x in v[0]),{i:s*y for i,y in v[1].items()if s*y})
 def expr(k):
  if isinstance(k,ast.Name):return T[k.id]
  if isinstance(k,ast.UnaryOp):
   assert isinstance(k.op,(ast.UAdd,ast.USub))
   return scale(expr(k.operand),-1 if isinstance(k.op,ast.USub) else 1)
  assert isinstance(k,ast.BinOp)
  if isinstance(k.op,(ast.Add,ast.Sub)):
   m,j=expr(k.left);n0,l=scale(expr(k.right),-1 if isinstance(k.op,ast.Sub)else 1)
   z=tuple(a+b for a,b in zip(m,n0));h=j.copy()
   for s,c in l.items():h[s]=h.get(s,Q(0))+c
   h={i:v for i,v in h.items()if v};G.append((z,h));return z,{**h,len(G)-1:Q(1)}
  assert isinstance(k.op,(ast.Div,ast.Mult)) and isinstance(k.right,ast.Constant) and type(k.right.value)==int
  w=Q(k.right.value)if isinstance(k.op,ast.Mult)else Q(1,k.right.value)
  assert w and abs(w.numerator).bit_count()==1 and w.denominator.bit_count()==1
  return scale(expr(k.left),w)
 for line in text.splitlines():
  name,p=line[:-1].split(':=');T[name]=expr(ast.parse(p,mode='eval').body)
 return G,[T['o'+str(i)]for i in range(r)]

def sq(x):return sum(t*t for t in x)

def errors(G,O,u,prenorm):
 B=[]
 def noise(h):return R3*root_cap(sum(x*x*B[i]**2 for i,x in h.items()))
 for (g,h),d in zip(G,prenorm):B.append(R2*u*(d+noise(h)))
 return [noise(h)for _,h in O]

def icap(G,O,u):
 e=errors(G,O,u,[root_cap(sq(g))for g,h in G]);a=[root_cap(sq(g))for g,h in O]
 return a,e

def run(Gs,Os,texts,u,independent=True):
 (a,ae),(b,be)=[icap(G,O,u)for G,O in zip(Gs[:2],Os[:2])]
 m=[(z+x)*(w+y) for z,x,w,y in zip(a,ae,b,be)]
 delta=[a0*db+b0*da+da*db for a0,b0,da,db in zip(a,b,ae,be)]
 W=[w for w,_ in Os[2]]
 vL,vR=[[sqdiag(Merr) for _,_,Merr in vvmap(raw,16,48,u)[0]]for raw in texts[:2]]
 # A centered fourth-moment perturbation of a Hilbert norm has no linear correction.
 def shift(z,e,v):return 6*z*z*v+4*z*root_cap(v)*e*e+e**4
 a4=[shift(z,e,v)for z,e,v in zip(a,ae,vL)];b4=[shift(z,e,v)for z,e,v in zip(b,be,vR)]
 m4=[root_cap(z**4+x,4)*root_cap(w**4+y,4)for z,x,w,y in zip(a,a4,b,b4)]
 d4=[z**4*y+w**4*x+x*y for z,x,w,y in zip(a,a4,b,b4)]
 c4=root_cap(Q(43,64)+sum(w**4*x for wr in W for w,x in zip(wr,d4)),4)
 eta=root_cap(sum(sum(abs(w)*x for w,x in zip(wr,delta))**4 for wr in W),4)
 d0=[sum(abs(v)*z for v,z in zip(g,m4))for g,h in Gs[2]]
 d1=[(R34 if independent else R3)*root_cap(sq(v*z for v,z in zip(g,m4)))for g,h in Gs[2]]
 e0=errors(Gs[2],Os[2],u,d0);e1=errors(Gs[2],Os[2],u,d1)
 b0=root_cap(sum(e**4 for e in e0),4);b1=root_cap(sum(e**4 for e in e1),4)
 r=max(sum(bool(w) for w in wr)for wr in W)
 # Cross-loading from the D828 variance-profile norm <=Qprof^2 u^2 for each child.
 vp=56 if u<=Q(1,256) else 64
 cross=3*r*(vp*c4)**4
 return c4,eta,b0,b1,cross

def main():
 texts=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP']
 Gs,Os=zip(*(trace(raw,n,r)for raw,(n,r)in zip(texts,[(16,48),(16,48),(48,16)])))
 from verify_D823_DPS48_stochastic_rounding_variance import sms
 for i,tag in enumerate('LRP'):
  assert [list(p)for p,_ in Os[i]]==sms(Path(f'd801-dps-public-4x4x4-accurate_{tag}.sms'))
 assert list(map(len,Gs))==[80,68,108]
 L=[]
 for q in (14,13,12,11,10,9,8,7,6):
  u=Q(1,2**q);c,p,d,a,z=run(Gs,Os,texts,u)
  p/=u;d/=u
  got=dict(u=str(u),waterfall=list(map(float,(c,p,d,a,z))),
           exact={'c':str(c),'p_per_u':str(p),'d_per_u':str(d),'a':str(a),'cross_per_u4':str(z)})
  if c**4+6*c*c*a*a+4*c*a**3+a**4<1:
    def certificate(C):
      s=root_cap(c**4*C**4+z,4)
      # Conditional on rounded A/B maps and orientation the signed child error S has mean zero.
      x=root_cap(s**4+4*p*s**3+6*p*p*s*s+p**4,4)
      # Conditional on all child results, output innovation D has mean zero.
      y=a*C+d
      return x**4+6*x*x*y*y+4*x*y**3+y**4 <= C**4
    lo,hi=2,4
    while not certificate(hi):hi*=2
    while lo+1<hi:
      md=(lo+hi)//2
      if certificate(md):hi=md
      else:lo=md
    assert certificate(hi)
    got['C']=hi
  print({k:v for k,v in got.items()if k!='exact'},flush=True);L.append(got)
 Path('verify-D829-DPS48-global-fourth-moment.json').write_text(json.dumps(L,indent=2)+'\n')
if __name__=='__main__':main()
