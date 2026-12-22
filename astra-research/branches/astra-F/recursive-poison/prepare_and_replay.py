#!/usr/bin/env python3
"""Read only five local 47-term seeds. Independently validate old duals and rank-one hits."""
from ast import literal_eval
from collections import Counter
import hashlib,json,struct
from pathlib import Path
from zipfile import ZipFile
here=Path(__file__).resolve().parent
seeds=[
 ('AT',here.parent/'alphatensor_factorizations_f2.npz',here.parent/'at47_simple_dual.json'),
 *[(k,here.parent/f'{p}/km47_seed.npz',here.parent/f'{p}/km47_simple_dual.json') for k,p in
 [('KM','km47'),('C3','class-seeds/C3'),('C4','class-seeds/C4'),('C5','class-seeds/C5')]]]
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def read(p):
 with ZipFile(p) as inst:b=inst.read('4,4,4.npy')
 assert b[:8]==b'\x93NUMPY\x01\x00'
 l=struct.unpack_from('<H',b,8)[0];m=literal_eval(b[10:10+l].decode().strip())
 assert m['descr'] in ('<i8','|u1') and not m['fortran_order'] and m['shape']==(3,16,47)
 vals=struct.unpack_from('<'+str(3*16*47)+('q' if m['descr']=='<i8' else 'B'),b,10+l)
 assert set(vals)=={0,1}
 return [tuple(sum(vals[(16*ax+j)*47+i]<<j for j in range(16)) for ax in range(3)) for i in range(47)]
def outer(a,b,c):
 return sum(1<<(256*i+16*j+k) for i in bits(a) for j in bits(b) for k in bits(c))
def reduce_rows(rows):
 B={}
 for v in rows:
  while v:
   p=v.bit_length()-1
   if p not in B:B[p]=v;break
   v^=B[p]
 return list(B.values())
def decomp(M):
 B=reduce_rows(M);d={}
 for i,v in enumerate(B):d[v.bit_length()-1]=v,i
 P=[0]*len(B)
 for ii,w in enumerate(M):
  while w:
   v,i=d[w.bit_length()-1];w^=v;P[i]|=1<<ii
 return [(a,b) for a,b in zip(P,B) if a]
T=[(4*i+j,4*j+k,4*k+i) for i in range(4) for j in range(4) for k in range(4)]
SET=set(T)
def validation(f,U):
 carry=0
 for i in range(16):
  for j in range(16):
   for k in range(16):
    x=sum(((a>>i)&(b>>j)&(c>>k))&1 for a,b,c in f)-((i,j,k) in SET)
    assert x%2==0
    if x%4:carry|=1<<(256*i+16*j+k)
 assert (U&carry).bit_count()%2==1
 pts=[(z//256,z//16%16,z%16) for z in bits(U)]
 for d in f:
  for axis in range(3):
   j,k=[i for i in range(3) if i!=axis];v=0
   for a in pts:
    if (d[j]>>a[j])&(d[k]>>a[k])&1:v^=1<<a[axis]
   assert v==0
 return carry
def pieces(U,axis):
 L=[]
 j,k=[i for i in range(3) if i!=axis]
 for t in range(16):
  M=[0]*16
  for x in bits(U):
   s=x//256,x//16%16,x%16
   if s[axis]==t:M[s[j]]|=1<<s[k]
  for a,b in decomp(M):
   V=[0]*3;V[axis]=1<<t;V[j]=a;V[k]=b;L.append(tuple(V))
 return L
def main():
 import sys
 F={k:read(p) for k,p,_ in seeds}
 if len(sys.argv)>1 and sys.argv[1]=='prepare':
  for k,_,_ in seeds:print(len(F[k]));print(*(' '.join(map(str,v)) for v in F[k]),sep='\n')
  return
 data={}
 if (here/'rank_one_dual_result.txt').exists():data={k:list(map(int,l.split())) for (k,_,_),l in zip(seeds,(here/'rank_one_dual_result.txt').read_text().splitlines())}
 out={}
 for k,p,d in seeds:
  if not d.exists():continue
  rows=json.loads(d.read_text())['rows'];assert len(set(rows))==len(rows)
  U=sum(1<<r for r in rows);K=validation(F[k],U)
  V=[pieces(U,a) for a in range(3)]
  L=min(V,key=len)
  s=0
  for v in L:s^=outer(*v)
  assert s==U
  o={'sha256_seed':hashlib.sha256(p.read_bytes()).hexdigest(),'sparse_dual_weight':len(rows),'three_slice_rank_counts':list(map(len,V)),'existing_dual_cp_terms':L}
  if k in data:
   *d0,a,b,c=data[k];o['rank_one_census']=d0
   if a:
    Q=outer(a,b,c);assert validation(F[k],Q)==K
    o['rank_one_dual']=[a,b,c]
  out[k]=o;print(k,len(rows),list(map(len,V)),o.get('rank_one_dual'),o.get('rank_one_census'))
 (here/'checked_dual_certificates.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
