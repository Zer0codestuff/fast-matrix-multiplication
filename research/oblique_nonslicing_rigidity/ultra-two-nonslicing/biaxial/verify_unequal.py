"""Independent exact component and decoder audit of all unequal-load hash-matched compositions."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import csv,gzip,hashlib,json
P=Path(__file__).parent;root=P.resolve().parents[3];assert root.name=='fmm';lane=P.parent
stock={}
for z in csv.DictReader((root/'results.csv').open()):
 h=tuple(map(int,z['format'].split('x')));n=int(z['products']);assert z['violations']=='0';stock[h]=(n,root/'schemes'/f'{z["format"]}_m{n}_Q.txt.gz',z['sha256_uncompressed'])
stock[(3,3,6)]=(40, lane.parent/'astra-E/3x3x6_m40_Q_F135-Smirnov40.txt.gz','dc77b47abeb2773f19c8909cea1b9e59deafbfbad8252767a8d0ed4dc25673fa')
stock[(3,8,9)]=(160,lane/'coded-evidence/8x3x9_m160_Q.txt.gz','20e4bb219ca0ed6a3ae15f21dd9fa87ed924565b67e281b324d92e882a1904e5')
stock[(28,42,58)]=(30831,lane/'coded-evidence/42x28x58_m30831_Q.txt.gz','68004f66e4e7f3ebc3ca669a214abc6961b770f417035ae6456c2ecbbf945962')

def check(A):
 d=len(A[0]); n=len(A);assert n>=d;T=[[Q(x)for x in r]+[Q(int(i==j))for j in range(n)]for i,r in enumerate(A)]
 for i in range(d):
  j=next(j for j in range(i,n)if T[j][i]);T[i],T[j]=T[j],T[i];c=T[i][i];T[i]=[x/c for x in T[i]]
  for j in range(n):
   if j!=i:
    c=T[j][i]
    if c:T[j]=[x-c*y for x,y in zip(T[j],T[i])]
 D=[r[d:]for r in T[:d]];assert all(sum(D[i][j]*A[j][k]for j in range(n))==int(i==k)for i,k in product(range(d),repeat=2));assert all(z.denominator==1 for r in D for z in r)
 return d*d

comp={};n_targets=0;eq=0
R=list(csv.reader((P/'unequal.tsv').open(),delimiter='\t'))
for a,b,c,rv,fee,m,s,w,L,total,data in R[1:]:
 a,b,c,rv,fee,m,s,w,L,total=map(int,(a,b,c,rv,fee,m,s,w,L,total));sizes=list(map(int,data.split(',')));assert len(sizes)==L and sum(sizes)==total
 p=L-1;r=total-m;assert 2*r<=total<=p*r and max(sizes)<=r and tuple(sorted((m,s,p*w)))==(a,b,c) and fee<rv
 tags=[];cost=0
 for j,x in enumerate(sizes):
  u=tuple(sorted((x,s,(p-1)*w)));v,path,sha=stock[u];cost+=v;tags.extend([j]*x)
  if u not in comp:
   raw=gzip.decompress(path.read_bytes());assert hashlib.sha256(raw).hexdigest()==sha;comp[u]=sha
 assert cost==fee;n_targets+=1
 for t in range(r):
  q=tags[t::r];assert 2<=len(q)<=p and len(set(q))==len(q);rows=[];num=len(q)-1
  for i,sym in enumerate(q):
   if sym<p:H=[{z:1}for z in range(p)if z!=sym]
   else:H=[{z:1,p-1:-1}for z in range(p-1)]
   for h in H:rows.append([(-1 if i==num else int(i==u))*h.get(j,0)for u,j in product(range(num),range(p))])
  eq+=check(rows)
print(json.dumps(dict(recipes=n_targets,checked_source_files=len(comp),integer_decoder_equalities=eq,violations=0,mode='certified composition, not end-to-end factors for every recipe'),indent=2))
