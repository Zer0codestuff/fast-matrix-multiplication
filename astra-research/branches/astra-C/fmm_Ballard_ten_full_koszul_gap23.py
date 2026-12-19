"""Probe rank-one side excess 1 using exact candidate witnesses found in bidegree (2,2)."""
from pathlib import Path
from itertools import combinations, product, combinations_with_replacement
import argparse,json, math,random,numpy as np
from flint import nmod_mat
p=65521
h=Path('fmm_Ballard_ten_full_koszul_envelope.py').read_text();exec(h[h.index('F,U=seed()'):h.index('O={}\nfor')].replace('F,U=seed()',"F,U=__import__('fmm_ballard_standard_cyclic_two_fixed').seed()"));
P=argparse.ArgumentParser();P.add_argument('--profile',required=True);P.add_argument('--out',required=True);P.add_argument('--skip',required=True);P.add_argument('--max-input',type=int,default=10);P.add_argument('--density',type=int,default=4);P.add_argument('--supports',type=int,default=2);P.add_argument('--compressed',action='store_true');P.add_argument('--prioritize-big',action='store_true');p0=P.parse_args();RNG=random.Random(489)

def bivars(d,c):
 IA=list(combinations_with_replacement(range(d),2));IC=list(combinations_with_replacement(range(c),2));
 ze1=np.asarray([u for u,v in product(IA,IC)]);ze2=np.asarray([v for u,v in product(IA,IC)])
 return ze1[:,0],ze1[:,1],ze2[:,0],ze2[:,1]

def to_array(M):return np.asarray([[int(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())],dtype=np.int64)

def mat_minors(E,L,C,d,b):
 R=np.asarray([L[k//len(C)] for k in L[0:0]],dtype=np.int64) if False else None
 IA,IB,IC,ID=bivars(d,b)
 r,s,u,v=np.asarray(L,dtype=np.int64).T
 out=np.zeros((len(L),len(IA)),dtype=np.int64)
 for i,j,w in [(IA,IB,np.ones(len(IA),dtype=np.int64)),(IB,IA,IA!=IB)]:
  for k,l,z in [(IC,ID,np.ones(len(IC),dtype=np.int64)),(ID,IC,IC!=ID)]:
   out+=(E[u[:,None],r[:,None],i[None,:],k[None,:]]*E[v[:,None],s[:,None],j[None,:],l[None,:]]-E[u[:,None],s[:,None],i[None,:],k[None,:]]*E[v[:,None],r[:,None],j[None,:],l[None,:]])*w[None,:]*z[None,:]
 return out%p

def candidates(d,c,maxsupport):
 N=d*c;V=[]
 for sz in range(1,maxsupport+1):
  for J in combinations(range(N),sz):
   for signs in product((1,-1),repeat=sz-1):
    z=[0]*N
    for j,k in zip(J,(1,*signs)):z[j]=k
    V.append(z)
 return np.asarray(V,dtype=np.int64)

def side(W,F,trip,T,ni,nj,flip):
 A,B,C=W;d,b,c=map(len,W)
 if flip:F=F.T;trip=[(j,i,l,s) for i,j,l,s in trip];ni,nj=nj,ni;b,c=c,b;B,C=C,B;T=T.transpose(0,2,1)
 N=null(F.T).T.reshape(-1,nj,c); nr=N.shape[0];E=np.zeros((ni,nr,d,c),dtype=np.int64)
 for i,j,l,s in trip:E[i,:,l,:]=s*N[:,j,:]
 RC=list(combinations(range(nr),2));CC=list(combinations(range(ni),2)); IA,IB,IC,ID=bivars(d,c);nm=len(IA);total=len(RC)*len(CC)
 K=RNG.sample(range(total),min(total,p0.density*nm));L=[(*RC[z//len(CC)],*CC[z%len(CC)]) for z in K];G=mat_minors(E,L,None,d,c);M=nmod_mat(G.tolist(),p)
 R,r=M.rref();R=to_array(R)[:r];I=[int(np.flatnonzero(z)[0]) for z in R];free=sorted(set(range(nm))-set(I));
 V=candidates(d,c,p0.supports);VA=V.reshape(len(V),d,c);A1=(VA[:,IA,IC]*VA[:,IB,ID]+VA[:,IA,ID]*VA[:,IB,IC]);A1=A1-np.where((IA==IB)&(IC==ID),VA[:,IA,IC]*VA[:,IB,ID],0);A1=A1*np.where((IA!=IB)&(IC!=ID),2,1)[None,:]
 # expansion: when both indices differ, 2 times both AB cross products; when exactly one differs, the two identical terms give 2; diagonal/diagonal gives 1.
 Q=A1[:,free]-(A1[:,I]@R[:,free])%p;hits=np.flatnonzero(np.all(Q%p==0,axis=1));U=V[hits,:];D=T.transpose(0,2,1).reshape(d*c,b);test=U@D
 witness=hits[np.flatnonzero(np.any(test%p!=0,axis=1))]

 if p0.compressed and len(U) and not len(witness):
  # Return to ordinary degree-two polynomials after imposing the linear consequences found in bidegree.
  piv0=rref(U.T)[1]; LB=U[piv0,:]; V0=null(LB); orig=(A[:,None,:]*C[None,:,:]).reshape(d*c,-1);q0=orig[:,np.all(LB@orig%p==0,axis=0)];VV=np.hstack((q0,V0));V1=VV[:,rref(VV)[1]];n=V1.shape[1]
  if n:
   zero1,G1=mons(V1,d,c); # function returns (rows,monomials)
   EV=(E.reshape(-1,d*c)@V1%p).reshape(ni,nr,n);seq=list(combinations_with_replacement(range(n),2));IA,IB=np.asarray(seq,dtype=np.int64).T
   r0,s0,u0,v0=np.asarray(L,dtype=np.int64).T
   H=[]
   for ii in range(0,len(L),256):
    win=slice(ii,ii+256);x,y,z,t=EV[u0[win],r0[win]],EV[v0[win],s0[win]],EV[u0[win],s0[win]],EV[v0[win],r0[win]]
    H.append((x[:,IA]*y[:,IB]-z[:,IA]*t[:,IB]+(x[:,IB]*y[:,IA]-z[:,IB]*t[:,IA])*(IA!=IB)[None,:])%p)
   G2=np.vstack((zero1,*H))
   G2=G2[np.any(G2,axis=1)]
   T2,r2=nmod_mat(G2.tolist(),p).rref();T2=to_array(T2)[:r2];pc=[int(np.flatnonzero(z)[0]) for z in T2];free2=sorted(set(range(len(seq)))-set(pc))
   sel=rref(V1.T)[1];D1=inv_mod(V1[sel,:])@D[sel,:]%p;assert not np.any((V1@D1-D)%p)
   dead={seq[j][0] for i,j in enumerate(pc) if seq[j][0]==seq[j][1] and not np.any(T2[i,free2])}; units={seq[j] for i,j in enumerate(pc) if not np.any(T2[i,free2])}; act=set(range(n))-dead
   ed={i:{j for j in act if j!=i and (min(i,j),max(i,j)) not in units} for i in act};grp=[]
   while act:
    seen={min(act)};todo=list(seen)
    while todo:
     for j in ed[todo.pop()]-seen:seen.add(j);todo.append(j)
    grp.append(sorted(seen));act-=seen
   rr2=[len(rref(D1[z,:])[1]) for z in grp];pr=bool((dead and np.any(D1[sorted(dead),:])) or sum(rr2)>9)
   V2=candidates(1,n,min(3,p0.supports+1));Vmon=V2[:,IA]*V2[:,IB]*(1+(IA!=IB))[None,:]
   test2=Vmon[:,free2]-Vmon[:,pc]@T2[:,free2]%p;hits2=np.flatnonzero(np.all(test2%p==0,axis=1));direct2=bool(len(hits2) and np.any(V2[hits2,:]@D1%p));
   compress=dict(dim=n,rank=r2,used_dead=bool(dead and np.any(D1[sorted(dead),:])),component_ranks=rr2,proof=pr or direct2,direct2=direct2,newann=len(rref(V2[hits2,:])[1]) if len(hits2) else 0)
  else: compress=dict(dim=0,proof=True)
 else: compress=None
 result=dict(side='R' if flip else 'L',rank_q=r,total_minors=total,sampled=len(L),linear_ann=len(rref(U)[1]) if len(U) else 0,linear_hits=len(hits),direct=bool(len(witness)),compressed=compress)
 if len(witness):
  # independent modular rows selected from the explicitly sampled minors.
  M2,rr0=nmod_mat(G.T.tolist(),p).rref(); rowids=[next(j for j in range(M2.ncols()) if M2[i,j]) for i in range(rr0)];
  result.update(minors=[L[j] for j in rowids],monomial_pivots=I,direction=V[int(witness[0])].tolist())
 return result

O={};J=json.loads(Path(p0.profile).read_text());skip=set(map(str,json.loads(Path(p0.skip).read_text())));
P0=[(i,z) for i,R in J.items() for z in R if i not in skip and 2<=z['target']-z['rank']<=3];P0.sort(key=lambda t:(t[1]['target']-t[1]['rank'],-t[1]['dims'][0]*max(t[1]['dims'][1:]) if p0.prioritize_big else t[1]['dims'][0]*max(t[1]['dims'][1:])))
for ix,z in P0:
 if ix in O:continue
 m=z['mode'];ids=z['ids'];W=[term[ids,j,:].T[I,:] for j,I in enumerate(z['coords'])];W=W[m:]+W[:m]
 F,D,T,ni,nj=cmat(W,z['p']);rr=len(rref(F)[1]);
 if rr!=z['rank']:continue
 S=[side(W,F,D,T,ni,nj,f) for f in (False,True)];print(ix,z['dims'],z['p'],[(v['linear_ann'],v['direct'],v['compressed']) for v in S],flush=True);O[ix]=z|dict(sides=S)
 Path(p0.out).write_text(json.dumps(O,indent=2));
 if len(O)>=p0.max_input:break
