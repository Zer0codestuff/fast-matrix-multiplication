"""Necessary pair-span frontier for rational equality-slide absorption by localized rebases."""
from pathlib import Path
from itertools import combinations,product
import argparse,json,time,collections
import sympy as sp

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('lock',type=Path);p.add_argument('out',type=Path);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());C=json.loads(a.lock.read_bytes());P=Z['packet'];J=C.get('quadruple',[297,300,302,310]);g=list(map(sp.Rational,C['signed_outside_W_pair_relation']));dims=[len(T[k][0])for k in 'uvw'];F=[[sp.Matrix(T[k][i])for i in range(T['m'])]for k in 'uvw'];
 def outer(v,w):return v*w.T
 M=sum((a*outer(F[1][i],F[2][i])for i,a in zip(J,g)),sp.zeros(dims[1],dims[2]));assert M.rank()==2
 # Select sufficient quotient coordinates once, preserving all V/W factors and the correction.
 Bs=[]
 for mode in range(3):
  N=sp.Matrix.hstack(*(F[mode][i]for i in sorted(set(P+J))));Bs.append(list(N.T.rref()[1]))
 A=[[tuple(F[k][i][j]for j in Bs[k])for i in range(T['m'])]for k in range(3)];M=M.extract(Bs[1],Bs[2]);
 def basis(values,d):
  if not values:return []
  return list(sp.Matrix(values).rowspace())
 def get(S):return [basis([A[k][i]for i in S],len(Bs[k]))for k in range(3)];
 def rank(S):
  if not S:return 0
  return sp.Matrix(S).rank()
 def dense(v,w):return [x*y for x in v for y in w]
 U=[[i]for i in P];R=[];step=0
 while True:
  B=[get(S) for S in U];A0=[]
  for F0 in B:A0.extend(dense(v,w)for v,w in product(F0[1],F0[2]))
  D=sp.Matrix(A0);r=D.rank();rr=D.col_join(sp.Matrix(1,len(M),list(M))).rank();
  H=[]
  for i,j in combinations(range(len(U)),2):
   ds=[len(B[i][k])+len(B[j][k])-rank(B[i][k]+B[j][k])for k in range(3)]
   if any(ds):H.append(dict(i=i,j=j,intersection=ds))
  R.append(dict(step=step,packets=U,modal_span_dims=[[len(b)for b in K]for K in B],pair_dictionary_rank=r,augmented_rank=rr,included=r==rr,span_contacts=H))
  print(dict(step=step,packet_sizes=list(map(len,U)),span_rank=r,augmented_rank=rr,contacts=len(H),elapsed=time.monotonic()-start),flush=True)
  if not H or len(U)==1:break
  G=list(range(len(U)))
  def root(x):
   while x!=G[x]:x=G[x]
   return x
  for h in H:G[root(h['j'])]=root(h['i'])
  T0=collections.defaultdict(list)
  for i,S in enumerate(U):T0[root(i)]+=S
  U=[sorted(S)for S in T0.values()];step+=1
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),lock=str(a.lock),projected_correction=[[str(x)for x in M.row(i)]for i in range(M.rows)],waves=R,elapsed=time.monotonic()-start,scope='For any local operations confined to the indicated modal factor span packets, the correction matrix must lie in the summed V×W block rectangle. Intersection closure is only permissive, not a certificate that contacts or rank-minimal rebases can be realized. Records the first necessary positive frontier over Q, not a rank shortcut.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
