"""Cut rank lemma: every flattened drop on an untouched axis charges a lost rank term."""
from pathlib import Path
import sys
H=Path('fmm_Ballard_eleven_new_slices_quadratic.py').read_text();p=H.index("P=argparse.ArgumentParser()");e=H.index("a=P.parse_args();MOD");H=H[:e]+"P.add_argument('--pairs',action='store_true'); "+H[e:];e=H.index('\nJ=[]\nfor j,mask');exec(H[:e])
from flint import fmpz_mat

def flat(T,m):return np.moveaxis(T,m,0).reshape(T.shape[m],int(np.prod([T.shape[j] for j in range(3) if j!=m])))
def exact_rank(M):return fmpz_mat(M.shape[0],M.shape[1],M.ravel().tolist()).rank()
def can(v):
 ii=np.flatnonzero(v)
 return tuple() if not len(ii) else tuple(prim(v)*(1 if v[ii[0]]>0 else -1))
def candidates(U,ax,dep):
 Z=list(dict.fromkeys(t for x in U[:,ax] if (t:=can(x))))
 if a.pairs and dep==0:
  NN=np.asarray(Z,dtype='int64');
  Z=list(dict.fromkeys([*Z,*[z for i,j in combinations(range(len(Z)),2) for eps in (-1,1) if (z:=can(NN[i]+eps*NN[j]))]]))
 return [(ax,np.array(v,dtype='int64')) for v in Z]
def project_pair(T,U,ax,v):
 i=int(np.flatnonzero(v)[0]);TT=proj(T,ax,v);VV=U.copy();VV[:,ax]=v[i]*VV[:,ax]-VV[:,ax,i,None]*v;VV[:,ax,i]=0
 return TT,VV,i

def replayU(U,axes): return [U[:,m,axes[m]] for m in range(3)]

def find_coord(T):
 tt=T;A=[]
 for m in range(3):
  M=flat(tt,m);d=len(M);Q=nmod_mat(d,M.shape[1],(M.ravel()%MOD).tolist(),MOD).transpose();R,r=Q.rref()
  J=[next(j for j in range(d) if R[ii,j]) for ii in range(r)]
  if not J:return None,None
  tt=np.take(tt,J,axis=m);A.append(J)
 return tt,A

def lowrank2(T,m):
 S=np.moveaxis(T,m,0);d,b,c=S.shape;C=covectors(d,1);M=S.reshape(d,-1);L=len(C)
 SS=(C@M).reshape(L,b,c);F=SS.reshape(L,-1);P=np.argmax(F!=0,axis=1);R=P//c;Q=P%c;I=np.arange(L);u=SS[I,:,Q];v=SS[I,R,:];p=F[I,P];
 H=p[:,None,None]*SS-u[:,:,None]*v[:,None,:];F1=H.reshape(L,-1);P1=np.argmax(F1!=0,axis=1);R1=P1//c;Q1=P1%c;u1=H[I,:,Q1];v1=H[I,R1,:];p1=F1[I,P1];
 mask=(p!=0)&(p1!=0)&np.all(u1[:,:,None]*v1[:,None,:]==p1[:,None,None]*H,axis=(1,2));O={}
 for i in np.flatnonzero(mask):
  # The pivot column and a Schur column are independent. Same for rows.
  O.setdefault(paircan(SS[i]),((prim(u[i]),prim(u1[i])),(prim(v[i]),prim(v1[i]))))
 return list(O.values())

def cut_native(T,U,ax,v):
 i=int(np.flatnonzero(v)[0]);TT=proj(T,ax,v);VV=U.copy();ZZ=v[i]*VV[ax]-VV[ax][:,i,None]*v;VV[ax]=np.delete(ZZ,i,axis=1)
 return TT,VV,i

def solve(T,g,d,mask,native):
 rng=np.random.default_rng(mask);seen=set();cnt=[0,0,0,0,0]
 def dfs(T,U,g,dep):
  if g<=0:return dict(test=dict(bound=g,trivial=True),tensor_shape=T.shape,leaf_projection=[list(range(k)) for k in T.shape],path=[])
  if cnt[0]>=a.budget:return None
  T,co=find_coord(T)
  if T is None:return None
  ky=(g,T.shape,T.tobytes());
  if ky in seen:return None
  seen.add(ky);cnt[0]+=1
  h=lower(T,g,rng)
  if h:return {'test':h,'tensor_shape':T.shape,'leaf_projection':co,'path':[]}
  if dep==d:return None
  rr=[exact_rank(flat(T,m)) for m in range(3)]
  UU=[U[m][:,co[m]] for m in range(3)]
  choices=[]
  for ax in range(3):
   ls=list(dict.fromkeys(t for x in UU[ax] if (t:=can(x))))
   if a.pairs and dep==0:
    NN=np.asarray(ls,dtype='int64')
    ls=list(dict.fromkeys([*ls,*[z for i,j in combinations(range(len(ls)),2) for eps in (-1,1) if (z:=can(NN[i]+eps*NN[j]))]]))
   for vv in ls:
    v=np.asarray(vv,dtype='int64');i=int(np.flatnonzero(v)[0]);TT=proj(T,ax,v);cnt[1]+=1
    ka=range(3);ms=[m for m in ka if m!=ax];diff=[rr[m]-rank(flat(TT,m)) for m in ms]
    if max(diff)<=0:continue
    dif=[rr[m]-exact_rank(flat(TT,m)) for m in ms];w=int(np.argmax(dif));delta=dif[w]
    if delta<=0:continue
    cnt[2]+=1;cnt[3]+=delta;cnt[4]+=int(delta>=2)
    t0=UU[ax];zz=v[i]*t0-t0[:,i,None]*v;VV=UU.copy();VV[ax]=np.delete(zz,i,axis=1)
    choices.append((delta,int(np.max(np.abs(TT),initial=0)),TT,VV,dict(drop_axis=ms[w],cut_axis=ax,vector=v.tolist(),flat_before=rr[ms[w]],flat_after=rr[ms[w]]-delta,coords=co,shape=T.shape)))
  if dep==0:
   # Joint projection may remove flattening rank even with no drop for either first cut.
   # Native basis lines only at this stage, and at most two cut vectors.
   nativecho=[(ax,np.asarray(v,dtype='int64')) for ax in range(3) for v in dict.fromkeys(filter(None,map(can,UU[ax])))];
   for (ax,v),(ay,w0) in combinations(nativecho,2):
    ax0=int(np.flatnonzero(v)[0]);T1=proj(T,ax,v);VV=UU.copy();ZZ=v[ax0]*VV[ax]-VV[ax][:,ax0,None]*v;VV[ax]=np.delete(ZZ,ax0,axis=1)
    w=w0 if ay!=ax else np.delete(v[ax0]*w0-w0[ax0]*v,ax0)
    if not np.any(w):continue
    ay0=int(np.flatnonzero(w)[0]);T2=proj(T1,ay,w);cnt[1]+=1
    ms=[m for m in range(3) if m not in (ax,ay)];dif=[rr[m]-rank(flat(T2,m)) for m in ms]
    if max(dif)<2:continue
    dif=[rr[m]-exact_rank(flat(T2,m)) for m in ms];j=int(np.argmax(dif));delta=dif[j]
    if delta<2:continue
    cnt[2]+=1;cnt[3]+=delta;cnt[4]+=1
    ZZ=w[ay0]*VV[ay]-VV[ay][:,ay0,None]*w;VV[ay]=np.delete(ZZ,ay0,axis=1)
    choices.append((delta,int(np.max(np.abs(T2),initial=0)),T2,VV,dict(drop_axis=ms[j],joint_cuts=[(ax,v.tolist()),(ay,w.tolist())],flat_before=rr[ms[j]],flat_after=rr[ms[j]]-delta,coords=co,shape=T.shape)))
  if dep==0:
   one=set()
   for m in range(3):
    ax,ay=[j for j in range(3) if j!=m]
    for (u,z),(v,w) in lowrank2(T,m):
     for first,second,dir0,dir1 in [(ax,ax,u,z),(ay,ay,v,w),(ax,ay,u,w),(ax,ay,z,v)]:
      if not np.any(dir0) or not np.any(dir1):continue
      T1,U1,i=cut_native(T,UU,first,dir0)
      vv=dir1 if second!=first else np.delete(dir0[i]*dir1-dir1[i]*dir0,i)
      if not np.any(vv):continue
      vv=prim(vv);sig=(first,second,can(dir0),can(vv))
      if sig in one:continue
      one.add(sig);T2,UU2,_=cut_native(T1,U1,second,vv);cnt[1]+=1
      ms=[l for l in range(3) if l not in (first,second)];dif=[rr[l]-rank(flat(T2,l)) for l in ms]
      if max(dif)<2:continue
      dif=[rr[l]-exact_rank(flat(T2,l)) for l in ms];j=int(np.argmax(dif));delta=dif[j]
      if delta<2:continue
      cnt[2]+=1;cnt[3]+=delta;cnt[4]+=1
      choices.append((delta,int(np.max(np.abs(T2),initial=0)),T2,UU2,dict(drop_axis=ms[j],joint_cuts=[(first,dir0.tolist()),(second,vv.tolist())],flat_before=rr[ms[j]],flat_after=rr[ms[j]]-delta,coords=co,shape=T.shape,rank2_proposal=m)))
  choices.sort(key=lambda x:(-x[0],x[1]));
  for delta,_,TT,VV,step in choices:
   Z=dfs(TT,VV,g-delta,dep+1)
   if Z:
    Z['path'].insert(0,step);return Z
  return None
 U=[native[:,m] for m in range(3)]
 return dfs(T,U,g,0),cnt

hidden=set()
for nm in ('C-FMM-703-Ballard-eleven-telescope-pilot.json','C-FMM-705-Ballard-eleven-square-full.json','C-FMM-706-Ballard-eleven-two-simultaneous-cut-full.json'):
 for x in json.loads(Path(nm).read_text()):
  if x['certificate']:hidden.add(x['mask'])
J=[]
for j,mask in enumerate(I[a.offset:a.offset+a.rows],a.offset):
 if mask in hidden:continue
 ids=[i for i in range(23) if mask>>i&1];U=A0[ids];T=np.einsum('ia,ib,ic->abc',U[:,0],U[:,1],U[:,2]);s,c=solve(T,11,a.depth,mask,U)
 J.append(dict(index=j,mask=mask,ids=ids,certificate=s,counts=c));Path(a.out).write_text(json.dumps(J,indent=2));print('case',j,mask,'certificate',bool(s),'counts',c,flush=True)
