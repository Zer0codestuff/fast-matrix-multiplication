"""Rank release pricing over all 5040 coordinate flags of one physical gauge."""
from pathlib import Path
from itertools import permutations, product
from fractions import Fraction as F
from collections import Counter
from math import lcm
import os,subprocess,sys,time,json
from flint import fmpq_mat
from sympy import Matrix,eye
import numpy as np
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes
p=Path(__file__).parent;D=p.parent/'astra-D'

def nat(V):
 J=V.entries();d=lcm(*(int(x.denominator)for x in J));return np.array([int(x*d)for x in J],dtype=np.int64).reshape(V.nrows(),V.ncols()),d

def restrictions(G,N,Q,W):
 k=C(G.tolist());I=k.inv();T=[(nat(x[1]*k),nat(I*x[2]))for x in N]
 bound=max(int(np.abs(h).max())for V in T for h,d in V);assert 2*bound*bound<2**62
 cnt=np.zeros((2,128,23),dtype=np.int8)
 for s in range(1,128):
   K=[j for j in range(7)if s>>j&1]
   P=[((A[:,K].ravel(),d),(B[K,:].ravel(),h))for (A,d),(B,h)in T]
   for z,(i,j)in enumerate(Q):
     (U,du),(S,ds)=P[i];(V,dv),(T0,dt)=P[j];A=bool(U.any() and S.any());B=bool(V.any() and T0.any());orig=int(A)+int(B);k=orig
     if orig==2:
        a=int(np.flatnonzero(U)[0]);b=int(np.flatnonzero(S)[0]);br=bool(V[a] and np.array_equal(U*V[a],V*U[a]));cr=bool(T0[b] and np.array_equal(S*T0[b],T0*S[b]))
        if br or cr:
           k=1
           if br and cr and W[i]*int(U[a])*int(S[b])*dv*dt+W[j]*int(V[a])*int(T0[b])*du*ds==0:k=0
     cnt[:,s,z]=k,orig
 assert np.all(cnt[:,127,:]==2)
 return cnt

def run(shape,allperm,limit=96):
 t0=time.time();dim,f,N,Q,W,T=source()
 basis=str(os.environ.get('F38_CASE','D67'));Z=next(j['final']for j in json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text())if tuple(j['orientation'])==shape)
 if basis=='F35':
   j=next(z for z in json.loads((p/'F35-P7-PENCIL-ATLAS-r5-step1.json').read_text())['improvements']if tuple(z['shape'])==shape);Z=dict(Z,gauges=j['gauges'])
 if basis.startswith('F37_'):
   i=int(basis[4:]);h=json.loads((p/'F37-P7-PRICE-INDEPENDENT-CHANNEL-ATLAS-r5-step1.json').read_text())['profiles'][i];Z=dict(Z,gauges=[*Z['gauges'][:2],h['G']])
 G=[Matrix(x)for x in Z['gauges']];cnt=restrictions(G[2],N,Q,W);n=shape[2];Pr=[];H=native_axes(G,N,Q,Z['partitions']);
 P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
 for a,b in H:
   R=[0]+[P[tuple(sorted((a,b,c)))]for c in range(1,97)]
   for c in range(97,2*n+1):R.append(min(R[j]+R[c-j]for j in range(1,c//2+1)))
   assert all(x<=y for x,y in zip(R[1:],R[2:]));Pr.append(R[:2*n+1])
 J={};old=Z['partitions'][2];inc=[0,0];report=[]
 P0=list(permutations(range(7)))if allperm else [tuple(range(7))]
 for u in P0:
   P1=[sum(1<<j for j in u[:a])for a in range(1,8)]
   V=cnt[:,P1,:];assert np.all(V[:,1:,:]>=V[:,:-1,:]);starts=np.stack([(V>=h).argmax(axis=1)for h in (1,2)],axis=2)
   for k in range(2):
      R=tuple(tuple(map(int,z))for z in starts[k]);J.setdefault((k,R),u)
      if u==tuple(range(7)):inc[k]=sum(Pr[i][old[a]+old[b]]for i,(a,b)in enumerate(R))
 U=list(J);X='\n'.join([f'{n} {len(U)} {limit} {inc[0]} {inc[1]}',*(' '.join(map(str,A))for A in Pr),*(' '.join(map(str,(h,*(k for w in R for k in w))))for h,R in U)])+'\n'
 Y=subprocess.check_output([p/'F38_multilevel_rank_width_prices.run'],input=X,text=True)
 for line in Y.splitlines():
   k,v,i,N0,sol,*w=map(int,line.split());z=dict(method=k,baseline_fixed_gauge=inc[k],rank=v,nodes=N0,solutions=sol,widths=w if i>=0 else old,permutation=J[U[i]]if i>=0 else list(range(7)),releases=U[i][1]if i>=0 else next(x[1]for x in U if x[0]==k));assert v==sum(Pr[g][z['widths'][a]+z['widths'][b]]for g,(a,b)in enumerate(z['releases']));report.append(z)
 result=dict(shape=shape,source=f,basis=basis,both_objectives=['Q compressed','support-only'],allperms=allperm,width_cap=limit,count_release_tables=len(J),cases=report,G=[[[str(x)for x in z]for z in g.tolist()]for g in G],first_two_widths=Z['partitions'][:2],groups=Q,seconds=time.time()-t0)
 (p/f'F38-MULTILEVEL-CHANNEL-WIDTHS-{basis}-{"x".join(map(str,shape))}-allperm{allperm}.json').write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items()if k not in ('groups','G')},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))),*map(int,sys.argv[2:]))
