"""Pack exact original target coordinates and fully saturated raw dictionary for a bounded flag search."""
import json,itertools,collections,argparse
p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('--tag',required=True);a=p.parse_args()
F=json.load(open(a.source));assert F['status'] in ['unsatisfiable','observed','satisfiable','unknown','incomplete']
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=F['axis']]
D=[49,63,63];n=313;e=D[t]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0]+[int(x,16)for x in F['grade_basis']]
A=[tuple(map(int,t))for t in F['known_atoms']+F['new_atoms']];assert all(pair(u,v)==xsum(R[i]for i in bits(x))for u,v,x in A)
P=list(range(len(R)))
def root(i):
 while P[i]!=i:i=P[i]
 return i
for u,v,x in A:
 H=list(bits(x));r=root(H[0])
 for j in H[1:]:P[root(j)]=r
G=collections.defaultdict(list)
for i in range(len(R)):G[root(i)].append(i)
L=[]
for C in G.values():
 if not any(j>=n for j in C):continue
 M={j:i for i,j in enumerate(C)};cm=mask(C);bits0=[i for i in C if i<n]
 idx=[i for i,(_,_,v)in enumerate(A)if v&cm]
 atom=[mask(M[i]for i in bits(A[j][2]))for j in idx]
 Z=[T0[i][F['axis']]if i<n else 0 for i in C]
 Y=[mask(i for i,z in enumerate(Z)if (z>>j)&1)for j in range(D[F['axis']])]
 L.append([C,bits0,idx,atom,Y])
with open(f'FMM-A772-packed-flags-{a.tag}.txt','x')as file:
 print(len(L),file=file)
 for C,I,J,A0,Y in L:
  print(len(C),len(I),len(A0),len(Y),file=file)
  print(*A0,file=file);print(*Y,file=file)
with open(f'FMM-A772-packed-flags-{a.tag}.json','x')as file:json.dump(dict(source=a.source,components=[dict(coordinates=C,original=I,atom_indices=J)for C,I,J,_,_ in L]),file,indent=2);file.write('\n')
