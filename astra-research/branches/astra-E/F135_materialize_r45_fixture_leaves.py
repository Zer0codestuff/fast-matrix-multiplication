"""Public exact physical leaf recipes for the best r45 grouped transfer."""
from pathlib import Path
from itertools import product, permutations,accumulate
from collections import Counter,defaultdict
from fractions import Fraction as F
import json,sys,gzip,time,hashlib,urllib.request
from F04_materialize_grouped_outer import from_file,put
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from F46_materialize_wide_cross_group import emit
from compose_E20_exact_rectangular import pack,permute
from five_cut_transport import ROOT
p=Path(__file__).parent
db={v['file']:v for v in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if v.get('file')}
def fname(Q,n,x):return p/('x'.join(map(str,Q))+f'_m{n}_Q_F135-{x}.txt.gz')
def public(T):
 J=json.loads((ROOT/'.local/ref/renew/avivorly.tree').read_text());o=next(x for x in J['tree']if x['path']==T);url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{J["sha"]}/{T}';f=p/('F135-public-Orly-'+T.split('/')[-1]);b=urllib.request.urlopen(url).read() if not f.exists()else f.read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==o['sha'];f.write_bytes(b);S=json.loads(b);n=S['m'];u=tuple(S['n']);R=[]
 for i in range(n):
    V=[]
    for k in 'uvw':
      L=S[k+'_sparse'][str(i)];V.append({j:F(z)for j,z in zip(L['i'],L['c'],strict=True)})
    R.append((F(1),tuple(V)))
 q,G=pack(u,R);dest=fname(q,n,'Orly');h=put(dest,q,n,iter(G));return dict(leaf=dest.name,primary=url,git_blob=o['sha'],primary_sha=hashlib.sha256(b).hexdigest(),artifact_sha_uncompressed=h,rank=n,shape=q)
def stock(id):
 D=db[id];T=None;q=None
 for q0 in sorted(set(permutations(D['format']))):
    L=[tuple(C(V.tolist())for V in U)for U in outer_read(q0,D)]
    if not any(not any(M.entries()) for q in L for M in q) and check_q(q0,L):q=q0;T=L;break
 assert T is not None,id
 return q,T
def stockflat(id,name,D=None):
 q,T=stock(id);q,V=pack(q,[(F(1),tuple({i:F(str(v))for i,v in enumerate(M.entries())if v}for M in U))for U in T]);n=len(V)
 if D:
   D=tuple(D);q,V=permute((q,V),next(h for h in permutations(range(3))if tuple(q[i]for i in h)==D))
 d=fname(q,n,name);h=put(d,q,n,iter(V));return dict(leaf=d.name,source=id,artifact_sha_uncompressed=h,rank=n,shape=q)

def expanded_file(master,shape,n,V,metadata):
 V=list(V);active=len(V);assert active<=n
 K=fname(shape,active,master);h=put(K,shape,active,V);return dict(leaf=K.name,artifact_sha_uncompressed=h,rank=active,nominal=n,shape=shape,**metadata)
def direct(D,P0,T,W,leaves):
 Z=tuple(list(accumulate((0,*c)))for c in W);assert tuple(map(sum,W))==D
 T=[tuple(dict(((i,j),F(str(U[i,j])))for i,j in product(range(U.nrows()),range(U.ncols()))if U[i,j])for U in X)for X in T]
 RR=[];records=[];LC={}
 for i,A in enumerate(T):
   K=tuple(min(max(W[j][x]for x,y in U),max(W[j][y]for x,y in T[i][(j+2)%3]))for j,U in enumerate(A));R0=leaves[tuple(sorted(K))];M=[]
   if K not in LC:LC[K]=from_file(p/R0['leaf'],K)[1]
   for j,U in enumerate(A):
      k=(j+1)%3;M.append([tuple(((Z[j][x]+a)*D[k]+Z[k][y]+b,c)for (x,y),c in U.items()if a<W[j][x]and b<W[k][y])for a,b in product(range(K[j]),range(K[k]))])
   R=list(emit(LC[K],M));RR.extend(R);records.append(dict(term=i,leaf=K,nominal=len(LC[K]),active=len(R),source=R0['leaf']))
 return RR,records
def grouped(id,leaves):
 Q,T=stock(id);G=None
 for h in range(3):
   R0=Q[h:]+Q[:h];U0=[Z[h:]+Z[:h]for Z in T];L=defaultdict(list)
   for i,z in enumerate(U0):
      w=next(x for x in z[0].entries()if x);L[tuple(x/w for x in z[0].entries())].append((i,F(str(w))))
   if Counter(map(len,L.values()))=={1:3,2:24}:Q=R0;T=U0;G=L;break
 assert G is not None
 D=tuple(3*q for q in Q);V=[];groups=[]
 for A,X in G.items():
   K=(3,3,3*len(X));leaf=leaves[K];B0=from_file(p/leaf['leaf'],K)[1];maps=[];W=[dict()for k in range(3)]
   W[0]={divmod(i,Q[1]):F(str(v))for i,v in enumerate(A)if v}
   def phy(U,j,x,y,a=F(1)):
      k=(j+1)%3;return tuple(((3*i+x)*D[k]+3*l+y,a*v)for (i,l),v in U.items())
   maps.append([phy(W[0],0,x,y)for x,y in product(range(3),repeat=2)])
   for j in (1,2):
     k=(j+1)%3;M=[]
     for x,y in product(range(K[j]),range(K[k])):
       kk=(y//3 if j==1 else x//3);s,w=X[kk];Z=T[s][j];B={(i,l):F(str(Z[i,l]))for i,l in product(range(Z.nrows()),range(Z.ncols()))if Z[i,l]};M.append(phy(B,j,x%3,y%3,w if j==2 else F(1)))
     maps.append(M)
   W=list(emit(B0,maps));V+=W;groups.append(dict(terms=[k[0]for k in X],shape=K,active=len(W),source=leaf['leaf']))
 D0=tuple(sorted(D));Q1,V=permute((D,V),next(h for h in permutations(range(3))if tuple(D[i]for i in h)==D0))
 assert Q1==(6,12,24)
 return expanded_file('grouped-51-leaf',Q1,1029,V,dict(outer=id,outer_Brent=(Q[0]*Q[1]*Q[2])**2,group_histogram={1:3,2:24},groups=groups))
def run():
 L=[];t=time.perf_counter()
 for uri in ('r14/6x11x24-r950.json','r12/2x6x8-r74.json'):
   q=public(uri);L.append(q);print(q,flush=True)
 for id,name,q in [('known/section6/2x5x6-r47-perminov_cr181_fv63_cn332_ZT_reduced-413a41d.json','2x5x6', (2,5,6)),('known/section6/2x6x6-r56-perminov_ZT-5791b42.json','2x6x6',(2,6,6)),('known/section6/3x3x6-r40-smirnov13-d246191.json','Smirnov40',(3,3,6))]:
   q=stockflat(id,name,q);L.append(q);print(q,flush=True)
 K0=next(z['file']for z in db.values()if z['rank']==23 and z['format']==[3,3,3]and z.get('multiplications') and 'laderman'in z['file'])
 z=stockflat(K0,'Laderman23',(3,3,3));L.append(z);print(z,flush=True)
 D=next(z for z in L if z['rank']==40);E=next(z for z in L if z['rank']==23)
 z=grouped('known/section8/2x4x8-r51-perminov_ZT-4f864e0.json',{(3,3,6):D,(3,3,3):E});L.append(z);print({a:b for a,b in z.items()if a!='groups'},flush=True)
 A0={(2,5,6):next(a for a in L if a['rank']==47),(2,6,6):next(a for a in L if a['rank']==56),(2,6,8):next(a for a in L if a['rank']==74)}
 J=json.loads((p/'F134-6x24x34-r2889-RECIPE.json').read_text())[0];id=J['outer']['file'];Q,T=stock(id);W0=tuple(J['outer']['shape'])
 T=[list(V)for V in T]
 # F05 supports are permuted tensor directions. Apply the full oriented tensor permutation.
 U,V=pack(Q,[(F(1),tuple({i:F(str(w))for i,w in enumerate(M.entries())if w}for M in U))for U in T]);Q,V=permute((U,V),tuple(J['outer']['orientation']));assert Q==W0
 T=[tuple(C([[0]*Q[(j+1)%3]for i in range(Q[j])])for j in range(3))for _ in V]
 for G,(w,U) in zip(T,V,strict=True):
   for j,A in enumerate(U):
      for i,z in A:G[j][i//G[j].ncols(),i%G[j].ncols()]=C([[z*w if j==0 else z]])[0,0]
 assert check_q(Q,T)
 D0=tuple(J['shape']);widths=tuple(tuple(a//b+((m>>i)&1)for i in range(b))for a,b,m in zip(D0,Q,J['masks'],strict=True));V,W=direct(D0,Q,T,widths,A0);Z=expanded_file('adaptive-r54',D0,2889,V,dict(outer=id,outer_Brent=(Q[0]*Q[1]*Q[2])**2,groups=W,widths=widths));L.append(Z);print({a:b for a,b in Z.items()if a!='groups'},flush=True)
 q,T=stock('known/section6/3x3x6-r40-smirnov13-d246191.json');assert q==(3,3,6)
 for z in (35,36):
   D0=(6,24,z);W0=( (2,)*3,(8,)*3,(6,)*5+(z-30,) );V,W=direct(D0,q,T,W0,A0);Z=expanded_file('adaptive-r40',D0,2960,V,dict(outer='Smirnov13/r40',outer_Brent=(q[0]*q[1]*q[2])**2,groups=W,widths=W0));L.append(Z);print({a:b for a,b in Z.items()if a!='groups'},flush=True)
 (p/'F135-R45-ALL-FIXTURE-LEAF-ARCHIVES.json').write_text(json.dumps(dict(checked_structural=True,leaves=L,seconds=time.perf_counter()-t),indent=2)+'\n')
if __name__=='__main__':run()
