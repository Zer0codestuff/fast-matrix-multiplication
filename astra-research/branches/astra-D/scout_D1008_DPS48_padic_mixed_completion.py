#!/usr/bin/env python3
"""Odd-adic local lift and candidate minimal-polynomial recognition on an independently moved core."""
from pathlib import Path
import numpy as np,json,hashlib
from flint import fmpq as Q,fmpz_mat,fmpz_poly,nmod_mat
from verify_D873_DPS48_full_tangent import raw,mod
from scout_D935_DPS48_short_palette_kernel import prepare
from scout_D1006_DPS48_exact_mixed_completion_probe import eqs

def main(A):
 p=A.prime;dx=A.digits
 M=p**dx
 U=eqs()
 T,ds,_=raw();T=T[32:]
 D=json.loads(Path('verify-D896-fixed-rank-two-core-jets.json').read_bytes())
 cols,rows,f=D['selected_analytical_solve_cols'],D['selected_equations'],D['parameter_coord']
 X=np.array(T.reshape(-1),np.int64)
 J=np.zeros((4864,768),np.int64)
 for r,V in enumerate(U):
  for (i,j,k),s in V:
   J[r,i]+=s*X[j]*X[k];J[r,j]+=s*X[i]*X[k];J[r,k]+=s*X[i]*X[j]
 G=J[:,cols]%p;Z=mod(G[rows],p).inv()
 Y,_,Den,_,_,_,_=prepare()
 def v(q,pr=M):
  q=Q(q);return int(q.numerator)*pow(int(q.denominator),-1,pr)%pr
 def poly(F,x,y):
  return sum(v(q)*pow(x,a,M)*pow(y,b,M)for (a,b),q in F.to_dict().items())%M
 theta=[Q(k*p,A.scale)for k in (1,2,-2,3,5,-4)]
 C=np.empty((3,33,4,4),object)
 for a in range(3):
  x,y=map(v,theta[2*a:2*a+2]);d=pow(poly(Den[a],x,y),-1,M)
  for i,q in enumerate(Y[a].flat):C[a].flat[i]=poly(q,x,y)*d%M
 C[0,1:]*=-1
 B=np.r_[np.einsum('hij,hkl,hmn->ilknmj',*C).reshape(-1)*int(np.prod(ds))%M,np.zeros(768,object)]
 fval=(int(X[f])+v(Q(A.extra*p,A.scale)))%M
 X=[int(v)%p for v in X];mask=p
 assert X[f]==fval%p
 for i in range(1,dx):
  P=mask*p
  # The free saved coordinate is matched one digit at a time.
  X[f]=fval%P
  r=[(int(y)-sum(s*X[i]*X[j]*X[k]for (i,j,k),s in V))%P for y,V in zip(B,U)]
  assert all(t%mask==0 for t in r)
  R=np.array([t//mask for t in r],np.int64)
  z=np.array((Z*mod(R[rows].reshape(-1,1),p)).entries(),np.int64)
  bad=(G@z-R)%p;assert not np.any(bad),(i,np.flatnonzero(bad)[:8])
  for j,u in zip(cols,z):X[j]=(X[j]+int(u)*mask)%P
  mask=P
  if i%20==0:print('digit',i,'bits',P.bit_length(),flush=True)
 assert not any((int(y)-sum(s*X[i]*X[j]*X[k]for (i,j,k),s in V))%M for y,V in zip(B,U))
 O=dict(prime=p,digits=dx,scale=A.scale,extra=A.extra,modulus=str(M),p_adic_raw_factors=list(map(str,X)))
 f=Path('scout-D1008-DPS48-padic-mixed-completion-p'+str(p)+'-n'+str(dx)+'.json')
 s=json.dumps(O,separators=(',',':'))+'\n';f.write_text(s);print('full residual zero',hashlib.sha256(s.encode()).hexdigest(),flush=True)
 ind=[2,3,8,11,17,20,34,36,47,51,60,95,96,98,191,341,412,500,745]
 result=[]
 for i in ind:
  t=(X[i]-int(T.reshape(-1)[i]))*A.scale%M
  if not t:continue
  for d in range(1,A.degree+1):
   n=d+2
   rows=[[int(j==k)for j in range(d+1)]+[pow(t,k,M)]for k in range(d+1)]
   rows.append([0]*(d+1)+[M])
   B=fmpz_mat(n,n,[x for r in rows for x in r]).lll()
   candidates=[]
   for j in range(n):
    if B[j,n-1]:continue
    V=fmpz_poly([B[j,k]for k in range(d+1)])
    if V.degree()<1:continue
    height=max(abs(int(x)) for x in V.coeffs()).bit_length()
    if height*(d+2)>int(M.bit_length()*.6):continue
    for z,e in V.factor()[1]:
     if int(z(t))%M==0 and int(z.derivative()(t))%p!=0:candidates.append((z,height))
   if candidates:
    z,h=min(candidates,key=lambda v:(v[0].degree(),v[1]))
    result.append(dict(coordinate=i,scale=A.scale,base_raw_coordinate=int(T.reshape(-1)[i]),minpoly_candidate=list(map(int,z.coeffs())),height_bits=h))
    print(result[-1],flush=True);break
 out=Path('scout-D1008-DPS48-padic-algebraic-candidates.json')
 out.write_text(json.dumps(result,indent=2)+'\n')
 print('candidates',len(result),flush=True)
if __name__=='__main__':
 import argparse
 P=argparse.ArgumentParser()
 P.add_argument('--prime',type=int,default=5);P.add_argument('--digits',type=int,default=180)
 P.add_argument('--extra',type=int,default=3);P.add_argument('--scale',type=int,default=2048)
 P.add_argument('--degree',type=int,default=15);main(P.parse_args())
