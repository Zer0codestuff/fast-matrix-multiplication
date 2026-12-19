"""Exact local GL_3×GL_2×GL_3 actions on discovered 15-slot MM cores."""
from pathlib import Path
from itertools import permutations,combinations,product
from collections import defaultdict,deque
import argparse,json,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a414_Vquot_matrix_algebra_structure import cols,rows,basis,xor

def chart(L):
 B={};U=[]
 for x in L:
  y=x;h=0
  while y:
   i=(y&-y).bit_length()-1
   if i not in B:B[i]=(y,h^(1<<len(U)));U.append(x);break
   z,j=B[i];y^=z;h^=j
 def co(x):
  h=0
  while x:
   i=(x&-x).bit_length()-1
   if i not in B:return None
   y,z=B[i];x^=y;h^=z
  return h
 def inv(x):return xor(U[j]for j in pos(x))
 return len(U),co,inv

def trans(x,rows,cols,a,b,row):
 if row:return x^(((x>>(b*cols))&((1<<cols)-1))<<(a*cols))
 return x^sum(((x>>(i*cols+b))&1)<<(i*cols+a)for i in range(rows))

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--no-pair-orbits',action='store_true');a=p.parse_args();tick=time.monotonic();Z=json.loads(a.source.read_bytes());T0=json.loads(Path(Z['source']).read_bytes());T1=json.loads(Path(T0['source']).read_bytes());N=json.loads(Path(T1['source']).read_bytes());seed=next(iter(read(Path(T1['source']))));n=N['n'];m=N['m'];dim=[len(N[k][0])for k in 'uvw'];sources=[q for q in Z['records']if q['status']=='known-mm233'];assert len(sources)==4
 Q=[];pairs=[(0,1),(1,2),(2,0)];names=['uv','vw','wu'];aug=[set(),set(),set()];orbits={};win=None
 G=[(0,i,j)for i,j in permutations(range(3),2)]+[(1,i,j)for i,j in permutations(range(3),2)]+[(2,i,j)for i,j in permutations(range(2),2)]
 def transform(x,k,g):
  h,i,j=G[g]
  if h==0:return trans(x,3,2,i,j,1)if k==0 else trans(x,3,3,j,i,1)if k==1 else x
  if h==1:return trans(x,3,2,i,j,1)if k==2 else trans(x,3,3,j,i,0)if k==1 else x
  return trans(x,3,2,i,j,0)if k==0 else trans(x,3,2,j,i,0)if k==2 else x
 can={(1<<(i*2+l),1<<(i*3+j),1<<(j*2+l))for i,j,l in product(range(3),range(3),range(2))}
 for gi in range(len(G)):
  Y=[tuple(transform(x,k,gi)for k,x in enumerate(z))for z in can];assert len(Y)==len(can)
  H=set()
  for x,y,z in Y:
   for i,j,k in product(pos(x),pos(y),pos(z)):
    q=i,j,k
    if q in H:H.remove(q)
    else:H.add(q)
  assert H=={(i*2+l,i*3+j,j*2+l)for i,j,l in product(range(3),range(3),range(2))}
 def mv(x,v):return sum(((y&v).bit_count()%2)<<j for j,y in enumerate(rows(x,6,6)))
 for c,record in enumerate(sources):
  I=record['slots'];R=record['classical_core'];T=[seed[i]for i in I];dims=record['factor_dims'];h=dims.index(9);u=(h+1)%3;w=(h+2)%3;perm=[u,h,w];
  _,coU,backU=chart([x[u]for x in T]);_,coW,backW=chart([x[w]for x in T]);X=R['basis'];_,Xi,_=chart(X);H=int(R['identity'],16);HM={mv(H,v):v for v in range(64)};assert len(HM)==64;
  XW=[HM[v]for v in X];Wout=[sum(((q>>j)&1)<<i for i,q in enumerate(XW))for j in range(6)];_,Wi,_=chart(Wout)
  TU=[Xi(coU(t[u]))for t in T];TW=[xor(Wout[j]for j in pos(coW(t[w])))for t in T];
  V=[xor(t[h]for t,x,y in zip(T,TU,TW)if x>>(2*i)&1 and y>>(2*j)&1)for i in range(3)for j in range(3)];dV,coV,backV=chart(V);assert dV==9
  def forward(k,x):
   if k==0:
    q=coU(x);return None if q is None else Xi(q)
   if k==1:return coV(x)
   q=coW(x);return None if q is None else xor(Wout[j]for j in pos(q))
  def backward(k,x):
   if k==0:return backU(xor(X[j]for j in pos(x)))
   if k==1:return backV(x)
   return backW(Wi(x))
  H0=tuple(tuple(forward(k,t[g])for k,g in enumerate(perm))for t in T);assert all(all(x is not None and x for x in y)for y in H0)
  V0=set()
  for z in H0:
   for q in product(*(list(pos(x))for x in z)):
    if q in V0:V0.remove(q)
    else:V0.add(q)
  assert V0=={(i*2+l,i*3+j,j*2+l) for i,j,l in product(range(3),range(3),range(2))}
  # Freeze charts for later exact materialization, since closures capture per-core values.
  image=[tuple(backward(k,1<<i)for i in range((6,9,6)[k]))for k in range(3)];U0=[]
  for mode,(k0,k1) in enumerate(pairs):
   a0,b0=perm.index(k0),perm.index(k1);dd=(6,9,6)[b0];B={};F=deque();witnesses={}
   for i,t in enumerate(H0):
    z=(t[a0],t[b0]);x=sum(z[1]<<(dd*j)for j in pos(z[0]));
    if add(B,x,0)is None:F.append((z,i,()))
   while F:
    z,i,path=F.popleft();x,y=[xor(image[k][j]for j in pos(t))for k,t in zip((a0,b0),z)];aug[mode].add((x,y));witnesses[x,y]=(i,path)
    for gi in range(len(G)):
     q=(transform(z[0],a0,gi),transform(z[1],b0,gi));v0=sum(q[1]<<(dd*j)for j in pos(q[0]));
     if add(B,v0,0)is None:F.append((q,i,path+(gi,)))
   U0.append(dict(pair=names[mode],orbit_span_rank=len(B),actual_generators=len(witnesses)))
   Wits={}
   if not a.no_pair_orbits and time.monotonic()-tick<a.seconds*.75:
    # Full pair-orbit census only for potential collisions, independently of span closure.
    todo=deque();v0=set();
    for i,t in enumerate(H0):
     z=t[a0],t[b0]
     if z not in v0:v0.add(z);todo.append((z,i,()))
    done=True
    while todo:
     if len(Wits)%256==0 and time.monotonic()-tick>a.seconds*.95:done=False;break
     z,i,path=todo.popleft();x,y=[xor(image[k][j]for j in pos(t))for k,t in zip((a0,b0),z)];Wits[x,y]=(i,path)
     for gi in range(len(G)):
      q=transform(z[0],a0,gi),transform(z[1],b0,gi)
      if q not in v0:v0.add(q);todo.append((q,i,path+(gi,)))
    orbits[c,mode]=Wits;U0[-1].update(pair_orbit_count=len(Wits),orbit_complete=done)
  Q.append(dict(slots=I,canonical_slots=H0,mode_permutation=perm,lift_columns=image,data=U0))
  print(dict(core=c,slots=I,details=U0,elapsed=time.monotonic()-tick),flush=True)
 def alter(C,path):
  q=Q[C];O=[]
  for z in q['canonical_slots']:
   x=tuple(z)
   for gi in path:x=tuple(transform(v,k,gi)for k,v in enumerate(x))
   t=[0]*3
   for k,v in enumerate(x):t[q['mode_permutation'][k]]=xor(q['lift_columns'][k][j]for j in pos(v))
   O.append(tuple(t))
  return O
 offers=[]
 for (c,j),W in orbits.items():
  a0,b0=pairs[j];others=set(Q[c]['slots']);
  for i,t in enumerate(seed):
   if i in others:continue
   r=W.get((t[a0],t[b0]));
   if r:offers.append((j,c,r,i,None,None))
  for k in range(c):
   V=orbits.get((k,j),{});same=W.keys()&V.keys()
   if same:
    l=min(same);offers.append((j,c,W[l],None,k,V[l]))
 if offers:
  j,c,(i,path),r,k,x=offers[0];A=list(seed);x0=alter(c,path);
  for k0,q in zip(Q[c]['slots'],x0):A[k0]=q
  i=Q[c]['slots'][i]
  if r is None:
   v0,path0=x;B0=alter(k,path0);
   for j0,q in zip(Q[k]['slots'],B0):A[j0]=q
   r=Q[k]['slots'][v0]
  u,v=pairs[j];w=3-u-v;assert all(A[i][l]==A[r][l]for l in (u,v));y=list(A[r]);y[w]^=A[i][w];A[r]=tuple(y);del A[i];A=[q for q in A if all(q)];assert len(A)<m
  def ident(T):
   D=[0]*dim[2]
   for u,v,w in T:
    s=sum(v<<(dim[1]*i)for i in pos(u));
    for j in pos(w):D[j]^=s
   return D
  assert ident(A)==ident(seed)
  f=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(A)}.json');
  with f.open('x')as fp:json.dump(dict(n=n,m=len(A),**{c:[[z[i]>>j&1 for j in range(dim[i])]for z in A]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  win=dict(path=str(f),rank=len(A),pair=names[j],offers=len(offers))
 for j,p in enumerate(names):
  f=a.out.with_name(a.out.stem+f'-augmentation-{p}.json');
  with f.open('x')as fp:json.dump(dict(source=str(a.source),pair=p,extra_dyads=sorted(aug[j]),scope='Every stored dyad occurs in the exact local physical gauge orbit of a term in a verified 15-term multiplication core.'),fp,indent=2);fp.write('\n')
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),cores=Q,offers=len(offers),witness=win,augmentation_count=list(map(len,aug)),elapsed=time.monotonic()-tick,scope='Four exact disjoint local core subtensors verified against canonical MM. Each elementary generator preserves the tensor exactly. Pair orbit span obtained by linear representation closure on independent literal atom vectors; a separate raw orbit census tests possible direct pair collisions. Any shortened full scheme reverified exactly.'),f,separators=(',',':'));f.write('\n')
 print(dict(offers=len(offers),witness=win,growth_basis=list(map(len,aug)),elapsed=time.monotonic()-tick),flush=True)
if __name__=='__main__':main()
