#!/usr/bin/env python3
"""Implicit plane curve of a varying 16-core fibre over a one-line exterior deformation."""
from pathlib import Path
import numpy as np,json
from itertools import product,combinations,permutations
from flint import nmod_mat,nmod_poly,fmpq
from verify_D873_DPS48_full_tangent import raw,mod
from scout_D935_DPS48_short_palette_kernel import prepare
from scout_D944_DPS48_fast_series_probe import sections,residual,pa,pair,trailing,eq

def primeval(q,p):
    q=fmpq(q)
    return int(q.numerator)*pow(int(q.denominator),-1,p)%p
def main(argv):
    p,N=argv.prime,argv.order
    T0,ds,_=raw();T0=T0[32:].astype(np.int64)
    J0=json.loads(Path('verify-D896-fixed-rank-two-core-jets.json').read_bytes())
    cols=J0['selected_analytical_solve_cols'];rows=J0['selected_equations'];f=J0['parameter_coord']
    D=json.loads(Path('verify-D901-DPS48-core-rational-uniformization.json').read_bytes())
    G=[[[(nmod_poly([primeval(v,p)for v in cs],p),nmod_poly([primeval(v,p)for v in a['denominator']],p))for cs in a['numerators']]for a in D['factors'][3*j:3*j+3]] for j in range(16)]
    I=[];sg=[]
    for a,b in product(combinations(range(4),3),repeat=2):
      for l in permutations(range(3)):
        I.append(tuple(a[j]*4+b[l[j]]for j in range(3)))
        sg.append((-1)**sum(l[j]>l[k]for j,k in combinations(range(3),2)))
    I=np.array(I,np.intp);sg=np.array(sg,np.int64)
    Y,_,Q,_,_,_,_=prepare()
    r=residual(sections(Y,Q,argv.seed,p,N),p,N)*int(np.prod(ds))%p
    E=np.hstack((r,np.zeros((N+1,768),np.int64)))
    def evalfun(t):
        R=np.zeros_like(T0)
        for i,j,k in product(range(16),range(3),range(16)):
            A,B=G[i][j][k];b=int(B(t))
            if not b:return None
            R[i,j,k]=int(A(t))*pow(b,-1,p)%p
        for i in range(16):
            for j in (0,1):
                k=next(k for k in range(16)if T0[i,j,k])
                v=int(R[i,j,k])
                if not v:return None
                lam=int(T0[i,j,k])*pow(v,-1,p)%p
                R[i,j]=R[i,j]*lam%p;R[i,2]=R[i,2]*pow(lam,-1,p)%p
        return R
    P=[]
    for t in range(p):
      if len(P)>=argv.samples:break
      T=evalfun(t)
      if T is None:continue
      assert not (T[0,0,2]-t*(T[0,0,3]-1))%p
      assert np.array_equal(eq(T,T,T,I,sg,p),E[0])
      J=np.zeros((768,4096),np.int64)
      X=J.reshape(16,3,16,16,16,16)
      for j in range(16):
       R,S,V=T[j]
       for i in range(16):
        X[j,0,i,i,:,:]=np.outer(S,V)
        X[j,1,i,:,i,:]=np.outer(R,V)
        X[j,2,i,:,:,i]=np.outer(R,S)
      JJ=np.zeros((768,768),np.int64)
      for j,row in enumerate(T.reshape(48,16)):
       for k,((u,v,w),s) in enumerate(zip(I,sg)):
        JJ[16*j+k//6,16*j+u]+=s*row[v]*row[w]
        JJ[16*j+k//6,16*j+v]+=s*row[u]*row[w]
        JJ[16*j+k//6,16*j+w]+=s*row[u]*row[v]
      M=np.vstack((J.T,JJ))
      M0=M[:,cols]%p
      try:H=mod(M0[rows],p).inv()
      except ZeroDivisionError:continue
      U0=np.zeros(768,np.int64);U0[f]=1
      U0[cols]=np.array((H*mod((-M[rows,f]%p).reshape(-1,1),p)).entries(),np.int64)
      a=(int(U0[2])-t*int(U0[3]))%p
      if not a:continue
      S=[T];U=[pa((np.zeros((16,16,16),np.int64),np.zeros((48,96),np.int64)),pair(T,T,I),p)]
      for n in range(1,N+1):
        rhs=E[n].copy()
        Q=(np.zeros_like(U[0][0]),np.zeros_like(U[0][1]))
        for i in range(1,n):Q=pa(Q,pair(S[i],S[n-i],I),p)
        rhs-=trailing(Q,S[0],I,sg)
        for i in range(1,n):rhs-=trailing(U[i],S[n-i],I,sg)
        rhs%=p
        v=np.zeros(768,np.int64);v[cols]=np.array((H*mod(rhs[rows].reshape(-1,1),p)).entries(),np.int64)
        if np.any((M0@v[cols]-rhs)%p):break
        v=(v+(t*int(v[3])-int(v[2]))*pow(a,-1,p)%p*U0)%p
        S.append(v.reshape(T.shape))
        U.append(pa(pa(Q,pair(S[0],S[n],I),p),pair(S[n],S[0],I),p))
      if len(S)!=N+1:
       print('obstruction',t,n,np.count_nonzero((M0@v[cols]-rhs)%p),flush=True);continue
      S=np.array(S,np.int64)
      P.append(dict(t=t,V=S[:,0,0,3].tolist(),coordinates=S.reshape(N+1,768).tolist() if argv.all_coordinates else None))
      print('row',len(P),t,flush=True)
    fit=[]
    for d in range(2,argv.curve_degree+1):
      mon=[(i,j)for i,j in product(range(d+1),repeat=2)if i+j<=d]
      arr=np.zeros((len(P),N+1,len(mon)),np.int64)
      for h,P0 in enumerate(P):
        V=nmod_poly(P0['V'],p);U=(V-1)*P0['t']
        lu,lv=[[nmod_poly([1],p)]for i in range(2)]
        for i in range(d):
          lu.append((lu[-1]*U).truncate(N+1));lv.append((lv[-1]*V).truncate(N+1))
        for k,(i,j) in enumerate(mon):
          Q=(lu[i]*lv[j]).truncate(N+1)
          arr[h,:,k]=[int(Q[t])for t in range(N+1)]
      M=np.zeros((len(P),N+1,N+1,len(mon)),np.int64)
      for a in range(N+1):
        for b in range(a+1):M[:,a,b,:]=arr[:,a-b,:]
      M=M.reshape(len(P)*(N+1),len(mon)*(N+1))
      K,n=mod(M,p).nullspace()
      Pn=np.array(K.tolist(),np.int64)[:len(mon),:n]
      r=mod(Pn.copy(),p).rank()
      print('degree',d,'monomials',len(mon),'kernel',n,'leading admissible rank',r,flush=True)
      fit.append(dict(degree=d,rows=len(P),kernel=n,leading_rank=r))
      if r:
        j=next(j for j in range(n)if np.any(Pn[:,j]))
        R=[int(K[i,j])for i in range(len(mon)*(N+1))]
        fit[-1].update(monomials=mon,first_relation=np.array(R).reshape(N+1,len(mon)).tolist())
        break
    out=dict(prime=p,exterior_seed=argv.seed,order=N,profiles=P,fit=fit)
    st=json.dumps(out,separators=(',',':'))+'\n'
    f='scout-D945-DPS48-planar-fibre-'+str(p)+'-n'+str(N)+'.json';Path(f).write_text(st)
    print(f,flush=True)
if __name__=='__main__':
    import argparse
    P=argparse.ArgumentParser()
    P.add_argument('--seed',type=int,nargs=6,default=[1,2,-2,3,5,-4]);P.add_argument('--prime',type=int,default=1009)
    P.add_argument('--order',type=int,default=10);P.add_argument('--samples',type=int,default=52);P.add_argument('--curve-degree',type=int,default=7)
    P.add_argument('--all-coordinates',action='store_true')
    main(P.parse_args())
