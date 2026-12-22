#!/usr/bin/env python3
"""Exact variance propagation through inert SLP using martingale rounding innovations."""
from verify_D819_public_DPS48_SLP_signed_forward_error import *

def zmat(n):return [[Q(0)for _ in range(n)]for __ in range(n)]
def copp(X):return [r.copy()for r in X]
def dy(v):return [[a*b for b in v]for a in v]
def adds(Z,M,s=1):
 if s:
  for i,r in enumerate(M):
   for j,x in enumerate(r):
    if x:Z[i][j]+=s*x
 return Z
def sqdiag(M):return sum(r[i]for i,r in enumerate(M))
def vvmap(text,n,r,u):
 zero=(Q(0),)*n; tab={}; noise=[]
 for i in range(n):tab['i'+str(i)]=(tuple(Q(i==j)for j in range(n)),{})
 def add(a,b,s):
    A,c=a; B,d=b
    h=c.copy()
    for k,v in d.items():
       h[k]=h.get(k,0)+s*v
    return tuple(x+s*y for x,y in zip(A,B)),{k:v for k,v in h.items()if v}
 def sc(a,s):
    v,h=a;return tuple(s*x for x in v),{k:s*x for k,x in h.items()if s*x}
 def leaf(x):
    if isinstance(x,ast.Name):return tab[x.id]
    if isinstance(x,ast.UnaryOp):
       assert isinstance(x.op,(ast.UAdd,ast.USub));return sc(leaf(x.operand),-1 if isinstance(x.op,ast.USub)else 1)
    assert isinstance(x,ast.BinOp)
    if isinstance(x.op,(ast.Add,ast.Sub)):
       v,h=add(leaf(x.left),leaf(x.right),-1 if isinstance(x.op,ast.Sub)else 1)
       L0=dy(v)
       for k,x0 in h.items():adds(L0,noise[k],x0*x0)
       j=len(noise);noise.append([[u*u*x0 for x0 in z]for z in L0]);h[j]=Q(1)
       return v,h
    assert isinstance(x.op,(ast.Mult,ast.Div)) and isinstance(x.right,ast.Constant) and type(x.right.value)==int
    s=Q(x.right.value)if isinstance(x.op,ast.Mult)else Q(1,x.right.value)
    assert s and abs(s.numerator).bit_count()==1 and s.denominator.bit_count()==1
    return sc(leaf(x.left),s)
 for line in text.splitlines():
    if not line.strip():continue
    q,s=line[:-1].split(':=',1);assert q and q not in tab
    tab[q]=leaf(ast.parse(s,mode='eval').body)
 R=[]
 for j in range(r):
    v,c=tab['o'+str(j)]
    M=zmat(n)
    for k,s in c.items():adds(M,noise[k],s*s)
    R.append((v,dy(v),M))
 return R,len(noise)
def pair(A,B,weights):
    n=len(A[0])*len(B[0])
    R=zmat(n)
    for A0,B0,w in zip(A,B,weights):
     if w:
      for i,a in enumerate(A0):
       for j,v in enumerate(a):
        if v:
         for h,b in enumerate(B0):
          for k,z in enumerate(b):
           if z:R[i*len(B0)+h][j*len(B0)+k]+=w*v*z
    return R
def absrow(M):return max(sum(abs(x)for x in r)for r in M)
def asnp(M):return np.array(M,float)
def numer(M):return np.linalg.eigvalsh(asnp(M))[-1]
def products0(A,B,w):
 # Rank-one signed base: small coefficient Gram controls the biggest eigenvalue.
 G0=[[sum(a*b for a,b in zip(u,v)) for v in A]for u in A]
 G1=[[sum(a*b for a,b in zip(u,v)) for v in B]for u in B]
 I=[i for i,v in enumerate(w)if v]
 if not I:return Q(0)
 M=[[G0[i][j]*G1[i][j] for j in I]for i in I]
 Z=np.sqrt(np.array([w[i]for i in I],float));v=np.linalg.eigvalsh(Z[:,None]*asnp(M)*Z[None,:])[-1]
 cap=Q(ub(v,10000))
 assert ldl([[cap*int(k==j)/w[I[k]]-x for j,x in enumerate(row)]for k,row in enumerate(M)])
 return cap
def varcap(A,B,w):
 # For actual term input second moments, keep the exact signed base. Its remaining
 # tensor summands are PSD; their spectral value is <= trace.
 U,BU=[list(map(list,zip(*t))) for t in (A,B)]
 # U=(vectors, exact outer matrices, variance envelopes), BU same.
 s=products0(U[0],BU[0],w)
 t=sum(p*(sqdiag(av)*sqdiag(b0)+sqdiag(a0)*sqdiag(bv)+sqdiag(av)*sqdiag(bv))for p,a0,av,b0,bv in zip(w,U[1],U[2],BU[1],BU[2]))
 return s+t,s,t
def eigen_cap(M,scale=Q(1)):
 if not any(x for r in M for x in r):return Q(0)
 A=[[x/scale for x in r]for r in M]
 q=Q(ub(numer(A),10000))
 assert ldl([[q*int(i==j)-x for j,x in enumerate(r)]for i,r in enumerate(A)])
 return q*scale
def fullvar(A,B,C,group,u):
 n=len(C);W=[c[0]for c in C]
 L=zmat(len(W[0]))
 for c in C:adds(L,c[2])
 if group=='frobenius':
    w0=[sum(z[j]**2 for z in W)for j in range(len(W[0]))]
    outputs=[(w0,L,eigen_cap([[sum(a*b for a,b in zip(w,v))for v in W]for w in W]))]
 else:
    outputs=[([x*x for x in row],var,sum(x*x for x in row))for row,_,var in C]
 out=[]
 for w0,Z,qR in outputs:
   # Exact W child variance plus local output-variance envelope on child variances.
   w=[q+Z[i][i]for i,q in enumerate(w0)]
   s,k,t=varcap(A,B,w)
   # Local output variance on exact completed child products (condition on input maps).
   # Bound the small PSD L by an exact scaled eigenvalue cap.
   zmax=eigen_cap(Z,u*u if u else Q(1))
   ez,_,_=varcap(A,B,[zmax]*len(w))
   # Local input perturbation through the exact output reconstruction.
   ins=0
   for (_,a,da),(_,b,db) in zip(A,B):
       ins+=sqdiag(da)*sqdiag(b)+sqdiag(a)*sqdiag(db)+sqdiag(da)*sqdiag(db)
   h=ez+qR*ins
   out.append((s,h,k,t))
 return max(p[0]for p in out),max(p[1]for p in out),out
def main():
 T=load();raw=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP']
 D=[(16,48),(16,48),(48,16)]
 F0=[]
 for u in [Q(0),Q(1,1024),Q(1,256),Q(1,16)]:
    A,B,C=[vvmap(x,n,r,u)[0]for x,(n,r)in zip(raw,D)]
    assert [c[0]for c in A]==[tuple(x[0])for x in T] and [c[0]for c in B]==[tuple(x[1])for x in T]
    for group in ('frobenius','max-entry'):
       f,h,o=fullvar(A,B,C,group,u)
       b=Q(ub(float(f)**.25))
       assert b**4>f
       rec=dict(u=str(u),mode=group,macro_RMS_per_binary_level_upper=str(b),macro_variance_amplification_upper=str(f),
              additive_variance_upper=str(h),norm_envelopes=len(o))
       if f>1 and u:
          v=Q(ub((1+float(h/u**2/(f-1)))**.5))
          assert v*v>1+h/u**2/(f-1)
          rec['uniform_RMS_prefactor']=str(v)
       print(rec,flush=True)
       F0.append(rec)
 Path('verify-D823-DPS48-stochastic-rounding-variance.json').write_text(json.dumps(F0,indent=2)+'\n')
if __name__=='__main__':main()
