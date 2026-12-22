"""Joint affine rank-19 completion for the prescribed cross dyad in A1821."""
from pathlib import Path
import itertools as it,json,time,collections as co
import numpy as np
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def decode(V):return {i:Q(v)for i,v in V}
def vs(X,a):return {i:q*a for i,q in X.items()if q*a}
def reproduce(A,S,G,v,alpha_override=None):
 h,k,l=A['axes'];aa,b1,b3,c=[decode(A[x])for x in ('a','b1','b3','c')]
 x,w,y,z1,z2=[decode(A[x])for x in ('x','w','y','z1','z2')]
 assert tensor([*G,[aa,b3,v]])==tensor([[S[i][h],S[i][k],S[i][l]]for i in A['near']+A['far']])
 D=[*G,[aa,b3,v]]
 VC=[outer(B,C)for _,B,C in D];VC[-1]=outer(b3,vc_add(v,c,-1))
 targ=vs(outer(b3,c),Q(-1));F=coordinate_target(VC,targ)
 if F is None:return
 alpha=F
 # gamma equations: sum gamma_i Ai*Bi + u0*b1=0 and
 # sum alpha_i*gamma_i*Bi+lambda*b1=-(1-alpha_last)*b3.
 basis=list(pivots(F[0]for F in D).values())
 col=[]
 for j,(A0,B0,C0) in enumerate(D):
    T={(i,j):z for (i,j),z in literal_outer(A0,B0).items()}
    m.add(T,{(-1,k):z*alpha.get(j,0)for k,z in B0.items()},1);col.append(T)
 for E in basis:col.append(literal_outer(E,b1))
 col.append({(-1,k):z for k,z in b1.items()})
 wanted={(-1,k):-z*(1-alpha.get(len(D)-1,0))for k,z in b3.items()}
 aa0=coordinate_target(col,{i:z for i,z in wanted.items()if z})
 if aa0 is None:return
 u={}
 for j,E in enumerate(basis):m.add(u,E,aa0.get(len(D)+j,0))
 m.add(u,w,aa0.get(len(D)+len(basis),0))
 beta=vs(b3,1-alpha.get(len(D)-1,0))
 X=[[vc_add(x,u,1),b1,z1],[w,vc_add(y,beta,1),vc_add(vc_add(z1,z2,1),c,1)]]
 for j,(A0,B0,C0)in enumerate(D):
    L=vc_add(C0,z1,aa0.get(j,0))
    if j==len(D)-1:m.add(L,z2,1)
    X.append([vc_add(A0,w,alpha.get(j,0)),B0,L])
 def phys(G):
    P=[None]*3
    for q,r in zip((h,k,l),G):P[q]=r
    return P
 R=[phys(Y)for Y in X if all(Y)];assert len(R)==22
 assert tensor(R)==tensor([S[i]for i in A['I']])
 return R
def literal_outer(A,B):return {(i,j):v*w for i,v in A.items()for j,w in B.items()}
def vc_add(A,B,q):
 T=A.copy();m.add(T,B,q);return T
def solve(A,S,limit,seed):
 ax=A['axes'];h,k,l=ax
 F=[[S[i][g]for g in ax]for i in A['near']+A['far']]
 old=tensor(F);Y,d=compact(old);P=marginal_pivots(old);r=19
 Z=np.zeros(d)
 for i,c in Y.items():Z[i]=float(c)
 V=[np.array([[float(F[q][h].get(i,0))for q in range(len(F))]for i in P[h]])for h in range(3)]
 a,b=[decode(A[x])for x in ('a','b3')]
 a0=np.array([float(a.get(i,0))for i in P[0]]);b0=np.array([float(b.get(i,0))for i in P[1]])
 L=np.einsum('i,j->ij',a0,b0);norm=np.sum(L*L)
 C=[];rr=np.random.default_rng(seed);best=float('inf')
 for drop in list(range(20))+[rr.integers(20)for _ in range(45)]:
    if time.monotonic()>limit:break
    B=[np.delete(X,drop,axis=1)for X in V];noise=rr.choice([0,.01,.03,.07]);B=[X+noise*rr.normal(size=X.shape)for X in B]
    err=[]
    for j in range(1450):
       Z0=Z-np.einsum('ir,jr,kr->ijk',*B);v=np.einsum('ij,ijk->k',L,Z0)/norm
       D=Z-np.einsum('ij,k->ijk',L,v)
       H=[D.transpose(g,(g+1)%3,(g+2)%3).reshape(d[g],-1)for g in range(3)]
       for g in range(3):
          u,w=(g+1)%3,(g+2)%3
          P0=np.einsum('ir,jr->ijr',B[u],B[w]).reshape(d[u]*d[w],r)
          B[g]=np.linalg.lstsq(P0,H[g].T,rcond=2e-13)[0].T
       if j%10==0 or j==1449:
          e=np.linalg.norm(np.einsum('ir,jr,kr->ijk',*B)-D);err.append(float(e))
          if e<1e-10 or (len(err)>20 and abs(e-err[-14])<1e-12):break
       if j%50==0:
          nn=[np.linalg.norm(W,axis=0).clip(1e-90)for W in B];g=(nn[0]*nn[1]*nn[2])**(1.0/3)
          B=[W*(g/x)[None,:]for W,x in zip(B,nn)]
    C.append([int(drop),float(noise),err[-1],j])
    if err[-1]<best:
       best=err[-1];print(A['exterior'],'affine19',best,'drop',drop,flush=True)
    if err[-1]>1e-7:continue
    for j in range(r):
       for g in (0,1):
          z=B[g][np.argmax(abs(B[g][:,j])),j]
          if z:B[g][:,j]/=z;B[2][:,j]*=z
    bas=[list(pivots(F[q][g]for q in range(len(F))).values())for g in range(3)]
    def lift(U,g):
       K=[{j:X.get(i,0)for j,i in enumerate(P[g])if X.get(i,0)}for X in bas[g]]
       D=coordinate_target(K,U)
       if D is None:return
       W={}
       for j,v in D.items():m.add(W,bas[g][j],v)
       return W
    for k in (8,16,64,256,1024,32768,1000000):
       U=[[{i:Q(float(v)).limit_denominator(k)for i,v in enumerate(B[g][:,j])if abs(v)>1e-9}for g in range(3)]for j in range(r)]
       V1={i:Q(float(w)).limit_denominator(k)for i,w in enumerate(v)if abs(w)>1e-9}
       a1={i:a.get(j,0)for i,j in enumerate(P[0])if a.get(j,0)}
       b1={i:b.get(j,0)for i,j in enumerate(P[1])if b.get(j,0)}
       if tensor([*U,[a1,b1,V1]])!=Y:continue
       F0=[[lift(W,g)for g,W in enumerate(X)]for X in U];v0=lift(V1,2)
       assert tensor([*F0,[a,b,v0]])==old
       m.dump_tape(f'FMM-A1822-exact-affine19-anchors{A["exterior"][0]}.json',F0,dict(exterior=A['exterior'],v=[[i,str(z)]for i,z in v0.items()]))
       return F0,v0,C
 return None,None,C
def main():
 S,_,_,_=frame();P=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());C=[]
 for i in (0,3):
    A=P[i];F,v,R=solve(A,S,time.monotonic()+35,1822+i)
    C.append(dict(E=A['exterior'],exact19=F is not None,trial=R))
    if F is None:continue
    W=reproduce(A,S,F,v)
    if W:
       G=[F0 for j,F0 in enumerate(S)if j not in A['I']]+W
       assert m.brent(G)==36**3 and tensor(G)==tensor(S)and len(G)==152
       m.dump_tape('FMM-A1822-exact-six-square-152.json',G,dict(origin=A['exterior']))
       print('152 VERIFIED',flush=True);break
 with Path('FMM-A1822-bridge-rank19-affine-constructive-result.json').open('x')as file:json.dump(C,file,indent=2)
if __name__=='__main__':main()
