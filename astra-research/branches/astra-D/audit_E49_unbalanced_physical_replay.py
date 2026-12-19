"""Independent exact termwise replay; manually transcribed published permuted outer Strassen."""
from audit_E45_adaptive_physical_replay import norm,header,rec
from pathlib import Path
from itertools import product,permutations
from collections import defaultdict
import hashlib,gzip,sys,json
A=[(0,0,0,1),(0,0,1,1),(0,1,0,0),(1,0,0,0),(1,0,1,0),(1,0,1,1),(1,1,1,1)]
B=[(1,-1,-1,1),(1,-1,0,0),(0,0,0,1),(0,1,0,0),(1,0,-1,0),(1,-1,-1,0),(0,0,1,0)]
C=[(0,0,0,1),(-1,1,0,0),(0,0,1,0),(1,-1,1,-1),(0,1,0,1),(1,-1,0,-1),(1,0,0,0)] # c11,c21,c12,c22 (trace)
def base():
 O=[]
 for a,b,c in zip(A,B,C,strict=True):
   a=(a[0],a[1]-a[0],a[2],a[3]-a[2]) # A' = A G, G={{1,-1},{0,1}}
   b=(b[0]+b[2],b[1]+b[3],b[2],b[3]) # B'=G^-1 B
   O.append([[(q//2,q%2,v)for q,v in enumerate(p)if v]for p in (a,b,c)])
 D=defaultdict(int)
 for u,v,w in O:
  for (a,b,x),(c,d,y),(e,f,z) in product(u,v,w):D[(a,b),(c,d),(e,f)]+=x*y*z
 assert {k:v for k,v in D.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(range(2),repeat=3)}
 return O
def run(path,out):
 J=json.loads(Path(str(path).removesuffix('.txt.gz')+'-certificate.json').read_text())
 assert J['outer']['file']=='known/section2/2x2x2-r7-perminov_cr15_cn24_ZT_reduced-e498eb7.json' and J['flags']==[0,2,0]
 O=base();P=J['partitions'];target=tuple(map(sum,P));assert target==tuple(J['shape'])
 offs=[(0,v[0])for v in P];hash0=hashlib.sha256();N=M=0;rows=[]
 with gzip.open(path,'rb')as F0:
  line=F0.readline();hash0.update(line);shape,n=header(line);assert shape==target and n==J['rank']
  for s,cell in enumerate(O):
   K=tuple(min(max(P[h][i]for i,j,_ in cell[h]),max(P[h][j]for i,j,_ in cell[(h-1)%3]))for h in range(3))
   ob=J['leaves'][s];assert ob['term']==s and tuple(ob['effective_shape'])==K
   maps=[]
   for h in range(3):
      k=(h+1)%3;buf=[]
      for i,j in product(range(K[h]),range(K[k])):
         buf.append([( (offs[h][r]+i)*target[k]+offs[k][c]+j,sg) for r,c,sg in cell[h] if i<P[h][r]and j<P[k][c]])
      maps.append(buf)
   check=hashlib.sha256();alive=0;cropped=0
   with gzip.open(path.parent.parent/ob['source'],'rb')as G:
    line=G.readline();check.update(line);L,r=header(line);M+=r
    p=next(p for p in permutations(range(3))if all(L[p[j]]>=K[j]for j in range(3)))
    for s1,leaf in enumerate(G):
       check.update(leaf);w,U=rec(leaf);I=[];cropping=False
       for h in range(3):
          a=p[h];b=p[(h+1)%3]
          if (a+1)%3==b:Y=[(q//L[b],q%L[b],v)for q,v in U[a]]
          else:Y=[(q%L[a],q//L[a],v)for q,v in U[b]]
          S=[(i*K[(h+1)%3]+j,v)for i,j,v in Y if i<K[h]and j<K[(h+1)%3]]
          if not S:cropping=True;break
          d,P0=norm([(outidx,c*sg)for j,c in S for outidx,sg in maps[h][j]])
          if not d:break
          w*=d;I.append(P0)
       if len(I)!=3:
          cropped+=bool(cropping);continue
       ref0=F0.readline();assert ref0;hash0.update(ref0);c,R=rec(ref0)
       for h,V0 in enumerate(R):
          d,Y=norm(V0);c*=d
          assert I[h]==Y,(s,s1,h,len(I[h]),len(Y))
       assert c==w,(s,s1,c,w)
       N+=1;alive+=1
    assert s1+1==r and alive==ob['active']==ob['leaf_rank']
   rows.append(dict(term=s,effective_shape=K,source=ob['source'],source_sha256_uncompressed=check.hexdigest(),original=r,cropped=cropped,active=alive))
   print(s,K,N,check.hexdigest(),flush=True)
  assert not F0.read()
 sha=hash0.hexdigest();assert N==n and sha==J['sha256_uncompressed'] and M==J['count_upper']
 X=dict(shape=target,all_factor_terms_replayed=N,outer_tensor_entries=64,sha256_uncompressed=sha,rank_table_sum=M,leaves=rows)
 out.write_text(json.dumps(X,indent=2)+'\n');print({k:v for k,v in X.items()if k!='leaves'},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
