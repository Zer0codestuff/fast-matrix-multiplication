"""Numerical reconnaissance of C801 necessary margins. Outputs are NOT certificates."""
import argparse,json,itertools
import numpy as np
from scipy.optimize import least_squares

def E(i,j):
 a=np.zeros((3,3),complex);a[i-1,j-1]=1;return a
D=E(1,1)-E(2,2);P=E(1,1)+E(2,2)
h,k,x,y=E(1,3),E(3,1),E(2,3),E(3,2)
Xu,Xv=E(1,2),E(2,1)
a=(-3+1j*np.sqrt(3))/6
dQ=-2*a-1

def geom(var,rot,sign):
 kap,du,ub,vc,nd,nb,nc,tD,tU,tV=var
 b=-2*du**2/kap;m=-1/(2*du**2)
 dv=sign*du/b
 ru=du*D+ub*Xu;rv=dv*D+vc*Xv
 rn=nd*D+nb*Xu+nc*Xv
 r=tD*D+tU*Xu+tV*Xv
 U=-np.trace(rv@rn);V=-np.trace(ru@rn);N0=np.trace(rn@rn)+2*U*V
 N=np.trace(rn@r);xi=1-(-1)**rot*3*kap
 t=P+r-N*(h+dQ*k)
 la=[rv+xi*x-(xi-1)*U*h,k+rn-U*ru+V*x-N0*h]
 lb=[ru+y,rv+xi*x,h,k+rn+V*x+U*y]
 ra=[ru+xi*y-dQ*(xi-1)*V*k,h+dQ*(rn-V*rv+U*y)-dQ*dQ*N0*k]
 rb=[ru+xi*y,rv+x,k,h+dQ*(rn+V*x+U*y)]
 return locals()

def residual_complex(var,rot,sign,normalize):
 G=geom(var,rot,sign);t=G['t'];N=G['N'];kap=G['kap'];b=G['b'];m=G['m'];ru=G['ru'];rv=G['rv'];rn=G['rn'];U=G['U'];V=G['V']
 Pa=np.array([[2,b],[-1,b],[-1,-2*b]],complex)/3
 if rot:Pa=Pa[::-1,:]
 def rp(C):return Pa@np.array([C[1,2]+np.trace(ru@C),C[2,1]+np.trace(rv@C)])+(C[0,0]+C[1,1])/2
 def rq(C):
  v=C[0,2]+C[2,0]/dQ+U*C[1,2]+V*C[2,1]+np.trace(rn@C)
  return np.array([C[2,0]+a*v,v,dQ*C[0,2]+a*v])
 pt,qt=rp(t),rq(t)
 def val(A,B):
  ph=np.trace(A@B@t)
  pterm=m*np.sum(rp(A)*np.roll(rp(B),-1)*np.roll(pt,-2))
  qa,qb=rq(A),rq(B)
  qterm=np.sum(qa*np.roll(qb,-1)*np.roll(qt,-2))-qa[1]*qb[1]*qt[1]
  scale=1 if not normalize else np.sqrt(1+abs(ph)**2+abs(pterm)**2+abs(qterm)**2)
  return (ph-pterm-qterm)/scale
 gram=((2 if not rot else -1)+sign)*kap-1
 pairs=list(itertools.product(G['la'],G['rb']))+list(itertools.product(G['lb'],G['ra']))
 r=G['r']
 z=1+G['tD']-(a+1)*N
 cubic=2+3*np.trace(r@r)+240*m+3*dQ*N*N*z
 out=np.array([G['ub']*G['vc']-gram,np.trace(ru@r)-9,b*np.trace(rv@r)+9,cubic]+[val(A,B) for A,B in pairs])
 return out

def execute(ro,si,args):
 def decode(x):
  if not args.fixed_D:return x[:10]+1j*x[10:]
  q=x[:9]+1j*x[9:]
  return np.insert(q,1,args.fixed_D*1j*np.sqrt(3)/2)
 nvar=9 if args.fixed_D else 10
 rng=np.random.default_rng(args.seed+13*ro+7*si)
 def fun(x):
  zz=decode(x)
  try:
   with np.errstate(all='ignore'):
    v=residual_complex(zz,ro,si,args.normalized)
  except (ZeroDivisionError,FloatingPointError):
   return np.full(40,1e15)
  return np.nan_to_num(np.concatenate((v.real,v.imag)), nan=1e15,posinf=1e15,neginf=-1e15)
 best=float('inf')
 for it in range(args.starts):
  v=rng.normal(size=2*nvar)*rng.choice([.2,.6,1,1.5])
  v[:2]+=rng.choice([1,2,-1],size=2)
  sol=least_squares(fun,v,method='lm',max_nfev=args.nfev,ftol=1e-10,xtol=1e-10,gtol=1e-10)
  zz=decode(sol.x)
  ur=float(np.linalg.norm(residual_complex(zz,ro,si,False)))
  no=float(np.linalg.norm(sol.fun))
  obj=dict(rot=ro,sign=si,run=it,res=no,raw_res=ur,abs_n=float(np.linalg.norm(zz[4:7])),
           kap=float(abs(zz[0])),du=float(abs(zz[1])),vars=[[z.real,z.imag] for z in zz],nfev=sol.nfev)
  if ur<best or args.all:
   print(json.dumps(obj),flush=True)
   best=min(ur,best)
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--rot',type=int,required=True);p.add_argument('--sign',type=int,required=True)
 p.add_argument('--starts',type=int,default=10);p.add_argument('--nfev',type=int,default=500)
 p.add_argument('--fixed-D',type=int,choices=[-1,0,1],default=0);p.add_argument('--seed',type=int,default=801);p.add_argument('--normalized',action='store_true');p.add_argument('--all',action='store_true')
 a0=p.parse_args()
 execute(a0.rot,a0.sign,a0)
