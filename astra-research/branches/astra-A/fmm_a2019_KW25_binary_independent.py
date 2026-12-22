"""Direct paired Segre enumeration and independent physical unit-pin replay."""
from itertools import product,combinations
from pathlib import Path
import subprocess,json
from flint import nmod_mat as M
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2018_KW25_binary_full_shell import tensor,compact,cut,rank1_slices,slices
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame

def gf_rank(V):
 return M([[v>>i&1 for i in range(36)]for v in V],2).rank()

def main():
 S,*_=frame();S=list(map(enc,S))
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[enc([decode(w)for w in f])for f in Z[k]]for k in('core_original','core_new')]
 assert tensor(K[0])==tensor(K[1])
 O=[i for i in range(len(S))if i not in set(Z['moved_old'])]
 P0=json.load(open('FMM-A2016-KW25-binary-wide-collisions-result.json'))
 W0={tuple(z['extra']):z['actual']for z in json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))['cases']}
 W1={tuple(z['I']):z['charts']for z in json.load(open('FMM-A2017-KW25-binary-pin-frontier-result.json'))['unclosed']}
 P1=json.load(open('FMM-A2018-KW25-binary-full-shell-result.json'))['results']
 P={I:(u,z,I0,w,pr)for I,u,z,I0,w,pr in []}
 for p in P0:
  if not p['profile']['complete']:continue
  I=tuple(p['I']);u=p['chart'];w=W0[I][u];h=p['mode']
  P[I]=(u,w['groups'][0],w['walk'],['paired sparse',h,list(p['profile'].values())])
 for p in P1:
  I=tuple(p['I']);assert p['done'];p=p['charts'][-1];u=p['u'];w=W1[I][u]
  P[I]=(u,w['rest'],w['pins'],p['done'])
 assert len(P)==60
 immediate=0;I0=K[0]
 D=[gf_rank([x[h]for x in I0])for h in range(3)]
 # Binary images of the 130 old outside atoms; both choices are checked by
 # independent physical column ranks, with all 23 core vectors present.
 non=0
 for i,j in combinations(O,2):
  if (i,j)in P:continue
  found=False
  for x,y in ((i,j),(j,i)):
   c=[gf_rank([a[h]for a in I0]+[S[y][h],S[x][h]])-
      gf_rank([a[h]for a in I0]+[S[y][h]])for h in range(3)]
   if sum(c)>=2:found=True;break
  assert found
  immediate+=1
 assert immediate==8325
 Cache={};R=[]
 for (i,j),(u,rest,walk,p)in P.items():
  F=K[u]+[S[i],S[j]];J=list(range(25))
  for x,hh in walk:
   assert x in J and len(set(hh))==2
   J.remove(x)
   for h in hh:
    w=[F[y][h]for y in J]
    assert gf_rank(w+[F[x][h]])==gf_rank(w)+1
  assert sorted(J)==sorted(rest)
  W,d=compact(tensor([F[x]for x in J]));r=len(J);pr=p
  if p[0]=='literal rank-one pin':
   _,h,i0,j0,w,p=p
   z=[(v1,v2)for f,v1,v2 in rank1_slices(W,d,h)if f==i0];assert len(z)==1 and z[0][(j0-h)%3-1]==w
   W,d=cut(W,j0,w);r-=1
  if p[0]=='Koszul':
   _,h,l,c,z=p;a,b=(h+1)%3,(h+2)%3
   row={q:i for i,q in enumerate(product(combinations(range(d[h]),l+1),range(d[b])))}
   col={q:i for i,q in enumerate(product(combinations(range(d[h]),l),range(d[a])))}
   A=M(len(row),len(col),2)
   for V,x in col:
    for t in W:
     if t[a]==x and t[h]not in V:
      ii=row[tuple(sorted((*V,t[h]))),t[b]];jj=col[V,x];A[ii,jj]=1-int(A[ii,jj])
   rr=A.rank();assert rr==z and rr>c*(r-1)
   R.append(dict(I=[i,j],pin=len(walk),wedge_rank=rr));continue
  assert p[0]=='paired sparse';h=p[1]
  L,m,k=slices(W,d,h);s=r-1-len(L)
  a,b=(h+1)%3,(h+2)%3
  # Different coordinate ordering from the sparse checker.
  V=[sum(1<<((d[a]-1-t[a])*d[b]+(d[b]-1-t[b]))for t in W if t[h]==q)for q in range(d[h]-1,-1,-1)]
  raw=tuple((d[h],m,k,s,*[t for x in V for t in (x&((1<<64)-1),x>>64)]))
  if raw not in Cache:
   v=subprocess.run(['./fmm_a2019_KW25_binary_independent'],input=' '.join(map(str,raw))+'\n',text=True,capture_output=True,check=True)
   Cache[raw]=list(map(int,v.stdout.split()))
  x=Cache[raw];exp=p[2]
  assert x[1:6]==exp[6:11] and x[-1]==0
  R.append(dict(I=[i,j],pin=len(walk),direct=x))
 print('direct physical',immediate,'explicit charts',len(R),'independent Segre runs',len(Cache),flush=True)
 with Path('FMM-A2019-KW25-independent-binary-shell-result.json').open('x')as file:json.dump(dict(immediate=immediate,rows=R,direct_run_count=len(Cache)),file,indent=2)
if __name__=='__main__':main()
