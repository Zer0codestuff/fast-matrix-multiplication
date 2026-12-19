"""Dyad-span rank lowering in other pair orientations via a sparse exact re-coordination problem."""
from pathlib import Path
import collections,itertools,json,time,argparse
from binary425_D114_pair_span_exact_hyperplanes import *
from binary425_D129_binary_fixed_axis_confinements import xor
def coordinates(T,h):
 i,j=sorted((x for x in range(3)if x!=h),key=lambda a:D[a])
 basis=[pair(t[i],t[j],D[j])for t in T]
 S=cols_with_reps(basis);assert len(S)==33
 X=physical_slices(h,i,j);Bx=[rep(S,x)for x in X];assert all(x is not None for x in Bx)
 mat=[0]*33
 for k,x in enumerate(Bx):
    for l in bits(x):mat[l]|=1<<k
 cat=rank1_catalog(canon_basis(basis),i,j)
 B0=set(basis);ext=[(u,v,z,rep(S,z))for u,v,z in cat if z not in B0]
 return i,j,mat,ext
def pack(ext,mat):
 rows=[set()for _ in range(33)]
 for k,e in enumerate(ext):
   for j in bits(e[3]):rows[j].add(k)
 P=set(range(len(ext)));C=[]
 while P:
   S={P.pop()};T=set();keep=True
   while keep:
    keep=False
    for g,r in enumerate(rows):
      if g not in T and S&r:
       T.add(g);S|=r;keep=True
   P-=S;C.append((sorted(S),sorted(T)))
 return C,rows
def solve_part(ext,mat,rows,J,I,budget,cap):
 def cons(A,B,N,d=0):
    P={}
    for i in N:
      e=A[i];g=B[i]
      while e:
        k=e.bit_length()-1;p=P.get(k)
        if p is None:P[k]=(e,g);break
        e^=p[0];g^=p[1]
      else:
        if g:return None
    return P
 total=0;limit=False
 if len(J)>cap:return None,0,True
 for k in range(1,len(J)+1):
  for S in itertools.combinations(J,k):
   ids=[i for i in I if any(j in rows[i]for j in S)]
   Z=[sum(1<<l for l,j in enumerate(S)if j in R)for R in rows]
   if len(ids)<=k:continue
   grouped=collections.defaultdict(list)
   for i in ids:grouped[Z[i],mat[i]].append(i)
   typ=[[k,v,w]for(k,v),w in grouped.items()]
   typ.sort(key=lambda t:(-len(t[2]),t[0],t[1]))
   if len(canon_basis((Z[i]<<20)|mat[i] for i in ids))==len(ids):continue
   def dfs(j,P,O):
    nonlocal total,limit
    total+=1
    if total>budget:limit=True;return None
    if len(O)>k:return P,O
    if len(O)+sum(len(z[2])for z in typ[j:])<=k:return None
    for t,(e,g,ids0)in enumerate(typ[j:],j):
      add=0
      while e:
       d=e.bit_length()-1;k0=P.get(d)
       if k0 is None:
        P[d]=(e,g);add=1;break
       e^=k0[0];g^=k0[1]
      else:
       if g:continue
      ans=dfs(t+1,P,O+ids0)
      if ans is not None:return ans
      if add:del P[d]
      if limit:return None
    return None
   ans=dfs(0,{},[])
   if ans is not None:
    P,O=ans;V=[0]*k
    for j,(e,g) in sorted(P.items()):
     V[j]=g^xor(V[l]for l in bits(e)if l<j)
    assert all(xor(V[l]for l in bits(Z[i]))==mat[i]for i in O)
    return (S,O,V),total,False
   if limit:return None,total,True
 return None,total,False
def audit(T,h,budget,cap):
 idx=[a for a in range(3)if a!=h];i,j=idx
 X=physical_slices(h,i,j);L=[(t[i],t[j],pair(t[i],t[j],D[j])) for t in T]
 if len(cols_with_reps([z for u,v,z in L]))<33:
    terms=build(L,X,h,i,j);assert len(terms)<33
    return {'axis':h,'direct_deficient_pairspan':True,'terms':terms}
 i,j,M,E=coordinates(T,h);G,R=pack(E,M)
 info={'axis':h,'extras':len(E),'components':[(len(J),len(I))for J,I in G],'m0_zero_rows':[i for i,x in enumerate(M) if not x]}
 if info['m0_zero_rows']:
    Z=[t for k,t in enumerate(T)if M[k]]
    assert calc(Z)==target;info['terms']=Z;return info
 total=0;lim=False
 for J,I in G:
    res,n,b=solve_part(E,M,R,J,I,budget,cap);total+=n;lim|=b
    if res is None:continue
    D,O,V=res
    H=list(M)
    for k,v in zip(D,V):
     for t in bits(E[k][3]):H[t]^=v
    Z=[]
    for t,u in zip(T,H):
     if u:
      a=list(t);a[h]=u;Z.append(tuple(a))
    for k,v in zip(D,V):
     if v:
      a=[0]*3;a[h]=v;a[i],a[j]=E[k][:2];Z.append(tuple(a))
    assert calc(Z)==target and len(Z)<33
    info['terms']=Z;info['repair']={'extra_indices':D,'dropped_original':O,'reassign':V};return info
 info['complete']=not lim;info['nodes']=total;return info

def main():
 P=argparse.ArgumentParser();P.add_argument('lo',type=int);P.add_argument('hi',type=int);P.add_argument('--cap',type=int,default=10);P.add_argument('--budget',type=int,default=20000);a=P.parse_args()
 J=json.loads(Path('binary425-D119-exact-pairspan-neighbor-pool.json').read_bytes())['pool'];out=[]
 F=Path(f'binary425-D132-pairspan-other-axes-{a.lo}-{a.hi}.json');t0=time.time()
 for z in range(a.lo,a.hi):
  T=[tuple(t)for t in J[z]['terms']];assert calc(T)==target
  for h in (0,1):
   r=audit(T,h,a.budget,a.cap);r['state']=z;out.append(r)
   if 'terms'in r:
    print('EXACT RANK',len(r['terms']),'state',z,flush=True)
    F.write_text(json.dumps({'shape':[4,2,5],'results':out},indent=2)+'\n');return
  if z%10==0:print(z,round(time.time()-t0,3),out[-2:],flush=True)
 F.write_text(json.dumps({'shape':[4,2,5],'results':out},separators=(',',':'))+'\n')
 print('done',len(out),'complete',sum(r.get('complete',False)for r in out),round(time.time()-t0,3),flush=True)
if __name__=='__main__':main()
