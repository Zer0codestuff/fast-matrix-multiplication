#!/usr/bin/env python3
"""One fixed-entry sixth moment at finite precision, independent actual SR streams."""
from verify_D827_DPS48_finite_precision_fourth_moment import trace, Q, Path, json, sq
from verify_D823_DPS48_stochastic_rounding_variance import vvmap, sqdiag, fullvar
from verify_D819_public_DPS48_SLP_signed_forward_error import parse
from verify_D827_DPS48_finite_precision_fourth_moment import run as quartet
from math import comb

def root(x,d=2,N=2**24):
 assert x>=0
 if not x:return Q(0)
 z=(x.numerator*N**d+x.denominator-1)//x.denominator
 lo,hi=0,1
 while hi**d<z:hi*=2
 while lo+1<hi:
  m=(hi+lo)//2
  if m**d<z:lo=m
  else:hi=m
 a=Q(hi,N);assert a**d>=x;return a
R5=root(Q(5));R16=root(Q(16),6)

def errors(G,O,u,prenorm):
 B=[]
 def noise(h):return R5*root(sum(x*x*B[i]**2 for i,x in h.items()))
 for (g,h),d in zip(G,prenorm):B.append(R16*u*(d+noise(h)))
 return [noise(h)for _,h in O]

def icap(G,O,u):
 e=errors(G,O,u,[root(sq(g))for g,h in G]);a=[root(sq(g))for g,h in O]
 return a,e

def run(Gs,Os,texts,u):
 (a,ae),(b,be)=[icap(G,O,u)for G,O in zip(Gs[:2],Os[:2])]
 L0,L1=[[sqdiag(Merr)for _,_,Merr in vvmap(raw,16,48,u)[0]]for raw in texts[:2]]
 def shift(z,e,v):return 15*z**4*v + sum(comb(6,j)*z**(6-j)*e**j for j in range(3,7))
 a6=[shift(z,e,v)for z,e,v in zip(a,ae,L0)];b6=[shift(z,e,v)for z,e,v in zip(b,be,L1)]
 m6=[root(z**6+x,6)*root(w**6+y,6)for z,x,w,y in zip(a,a6,b,b6)]
 d6=[z**6*y+w**6*x+x*y for z,x,w,y in zip(a,a6,b,b6)]
 W=[w for w,_ in Os[2]]
 c6=Q(39,40)+max(sum(w**6*x for w,x in zip(wr,d6))for wr in W)
 delta=[a0*db+b0*da+da*db for a0,b0,da,db in zip(a,b,ae,be)]
 p=max(sum(abs(w)*x for w,x in zip(wr,delta))for wr in W)
 d0=[sum(abs(v)*z for v,z in zip(g,m6))for g,h in Gs[2]]
 d1=[R5*root(sq(v*z for v,z in zip(g,m6)))for g,h in Gs[2]]
 e0=errors(Gs[2],Os[2],u,d0);e1=errors(Gs[2],Os[2],u,d1)
 return c6,p,max(e0),max(e1),max(sum(bool(w) for w in wr)for wr in W)

def main():
 texts=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP']
 Gs,Os=zip(*(trace(raw,n,r) for raw,(n,r) in zip(texts,[(16,48),(16,48),(48,16)])))
 # Deterministic bound for the weighted square sum of actual rounded inputs,
 # and separate fourth-order average. Never use a stochastic second-moment cap pointwise.
 pflags=[('L',16,48),('R',16,48),('P',48,16)]; P=[parse(Path(f'D818-public-accurate48-{tag}.slp'),n,r)for tag,n,r in pflags]
 E0=[vvmap(raw,n,r,Q(0))[0]for raw,(_,n,r)in zip(texts,pflags)]
 m0=fullvar(*E0,'max-entry',Q(0))[0]
 l,b=[[root(sq(z))for z in p[0]]for p in P[:2]]
 al,bl=[[root(sq(z))for z in p[1]]for p in P[:2]]
 def cross_stats(v):
  # Pathwise perturbation below uses |innovation/pre|<=2v, and the published signed rows.
  la,ba=[[((1+2*v)**d-1)*r for d,r in zip(p[2],r0)]for p,r0 in zip(P[:2],[al,bl])]
  delta=[a*y+b*x+x*y for a,b,x,y in zip(l,b,la,ba)]
  M2=(root(m0)+max(root(sum((z*q)**2 for z,q in zip(wr,delta)))for wr in P[2][0]))**2
  C4=Q(3,16)+quartet(Gs,Os,texts,v)[0]**4-Q(165,256)
  return M2,C4
 tab={(Q(z["max_multiplication_u"]),z["min_precision_ratio"]):z["global_C"]for z in json.loads(Path("verify-D830-mixed-precision-global-fourth.json").read_text())if "min_precision_ratio"in z}
 R=[]
 for w,Rat in [(Q(1,2**p),1)for p in (13,12,11,10)]+[(Q(1,16),k)for k in (64,128,256,512,1024,2048,4096)]+[(Q(1,2048),8192),(Q(1,256),65536)]:
  u=w/Rat;c,p,d,a,r=run(Gs,Os,texts,u); p/=w;d/=w
  Q0=17 if Rat==1 else 1
  assert Rat==1 or Rat>=56
  def total(x,y,i0=0):return sum(comb(6,j)*x**(6-j)*y**j for j in range(7) if j!=i0)
  lead=root(c,6)
  k=dict(multiplication_w=str(w),ratio=Rat,linear_v=str(u),waterfall=list(map(float,(c,p,d,a))))
  if total(lead,a,1)<1: # pure asymptotic coefficient
   M2,C4=cross_stats(u)
   z3=25*M2*C4*Q0**3;z0=15*M2*M2*Q(53,100)*Q0**6
   z4=25*M2*C4*Q0**2*tab[(w,Rat)]**4 if (w,Rat) in tab else None
   def ok(C):
    z=min(z3*C**3,z4)if z4 is not None else z3*C**3
    s=root(c*C**6+z+z0,6)
    x=root(total(s,p,5),6)
    y=a*C+d
    return total(x,y,1)<=C**6
   lo,hi=2,4
   while not ok(hi):hi*=2
   while lo+1<hi:
    md=(lo+hi)//2
    if ok(md):hi=md
    else:lo=md
   assert ok(hi)
   k['C']=hi;k['exact_coefficients']=list(map(str,(c,p,d,a,z3,z0,z4)))
  print({a:b for a,b in k.items()if a!='exact_coefficients'},flush=True);R.append(k)
 Path('verify-D840-finite-marked-sixth.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
