"""Generate signed F3 packets in compact local coordinates, preserving exactly the diagonal shared mode."""
import json
D=json.load(open('FMM-A671-native-signed-15-and-aligned-60-compact-exact.json'))['local']
O=json.load(open('FMM-A667-native-eight-retracted-exterior-raw-audit.json'))['unresolved']
def coord(Z,d):
 B={};T=[]
 for v in Z:
  x=[q%3 for q in v];r=[0]*d
  for i in sorted(B):
   y,k=B[i];u=x[i]
   if u:
    x=[(a-u*b)%3for a,b in zip(x,y)];r[k]=u
  if any(x):
   i=next(i for i,v in enumerate(x)if v)
   assert i not in B
   u=x[i];y=[a*u%3for a in x];k=len(B);B[i]=y,k;r[k]=u
  T.append(r)
 return len(B),[v[:len(B)]for v in T]
def trits(v):return tuple(sum(1<<j for j,x in enumerate(v)if x==i)for i in [1,2])
R=[]
for ix,I in enumerate(O):
 X=[D[i]for i in I];dims,Z=zip(*(coord(v,len(v[0]))for v in zip(*X)));Y=[]
 a,b,c=dims
 for i in range(4):
  for u,v,w in zip(*Z):
   A=[0]*a*4;A[i*a:i*a+a]=u
   W=[0]*c*4;W[i*c:i*c+c]=w
   V=[0]*b*3
   if i<3:V[i*b:i*b+b]=v
   else:V=v*3
   Y.append((A,V,W))
 R.append(dict(id=ix,subset=I,dims=[4*a,3*b,4*c],terms=Y))
with open('FMM-A672-native-eight-prime3-exterior-input.json','x')as f:json.dump(R,f,indent=2);f.write('\n')
with open('FMM-A672-native-eight-prime3-exterior-input.txt','x')as f:
 print(len(R),file=f)
 for X in R:
  print(X['id'],*X['dims'],len(X['terms']),file=f)
  for t in X['terms']:print(*(b for v in t for b in trits(v)),file=f)
