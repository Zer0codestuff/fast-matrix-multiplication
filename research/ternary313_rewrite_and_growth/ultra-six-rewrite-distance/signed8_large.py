#!/usr/bin/env python3
"""Full signed eight-circuits, filtered only when another necessary test fails."""
from rational7 import *
def input8(M,a):
 return f"{len(M[0])} {a}\n"+"\n".join(" ".join(map(str,m))for m in M)+"\n"
def full8(M,a):
 p=subprocess.Popen([str(D/"eightjoin.run"),"--all"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
 p.stdin.write(input8(M,a));p.stdin.close()
 for ln in p.stdout:
  yield sum(1<<int(i)for i in ln.split())
 p.stdout.close();assert p.wait()==0
def reps(A,I,budget,mask,B,sup):
 x=sum(1<<i for i in I)
 if budget==1:
  return [(j,)for j,v in enumerate(A)if not(x>>j&1) and not(sup[j]&~mask) and not reduct(v,B)]
 J=[j for j in range(len(A))if not(x>>j&1)]
 if budget==2:
  # For a pair to become proportional after contraction, its parts
  # outside the seed support must first be proportional (or both zero).
  H=collections.defaultdict(list)
  for j in J:
   v=A[j]
   if not(sup[j]&mask):z=v
   else:z=vec({i:a for i,a in v if not(mask>>i&1)})
   H[z].append(j)
  J=[j for h,L in H.items()if not h or len(L)>1 for j in L]
 G=collections.defaultdict(list)
 for j in J:G[reduct(A[j],B)].append(j)
 extras=[(j,)for j in G.pop((),())];extras.extend(U for z in G.values()for U in C(z,2))
 if budget>=3:
  vs=list(G);binary=binarysix([modword(v)for v in vs]) if budget==6 else None
  for y in local(vs,budget,binary):
   extras.extend(itertools.product(*(G[vs[k]]for k in members(y))))
 return extras
def screen(M,T,a,word):
 I=list(members(word))
 if rank(M[(a+1)%3][j]for j in I)==8 and rank(M[(a+2)%3][j]for j in I)==8:return False
 # Exact native ranks via rational integer rows. At least one of the
 # other two axes must support a circuit through each label.
 F=0
 for b in ((a+1)%3,(a+2)%3):
  B=T[b]; r=len(echelon(B[j]for j in I))
  if r==8:continue
  for j,x in enumerate(I):
   if not (F>>j&1) and len(echelon(B[i]for i in I if i!=x))==r:F|=1<<j
 return F==255
def run(M,T,a):
 G=T[a];sup=[sum(1<<i for i,_ in v)for v in G];closed=set();ct=collections.Counter()
 # The eligibility predicate is independent of which binary seed generated S.
 gate=functools.lru_cache(maxsize=16384)(lambda x:screen(M,T,a,x))
 short=binarysix(M[a])+list(fulls(M[a]))
 for x in short:
  I=list(members(x));B=echelon(G[j]for j in I)
  if len(B)<len(I):continue
  budget=8-len(I);mask=0
  for j in I:mask|=sup[j]
  for J in reps(G,I,budget,mask,B,sup):
   if len(J)!=budget:continue
   z=x|sum(1<<j for j in J)
   if z in closed or not gate(z):continue
   S=I+list(J)
   if all(len(echelon(G[k]for k in S if k!=j))==7 for j in I):closed.add(z)
 print("axis",a,"proper-binary-seed candidates",len(closed),flush=True,file=sys.stderr)
 for x in full8(M,a):
  if gate(x) and len(echelon(G[j]for j in members(x)))<8:closed.add(x)
 print("axis",a,"all signed full-circuit closed",len(closed),flush=True,file=sys.stderr)
 return closed
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k]for k in "uvw"];M=[[bitset(v)for v in X]for X in T];Xt=[[vec(dict(enumerate(v)))for v in X]for X in T];cs=set()
 for a in range(3):cs.update(run(M,Xt,a))
 ans=collections.Counter();fail=[]
 for s in sorted(cs):
  I=list(members(s));v=trial(M,I)
  if v:ans[v[0]]+=1
  else:fail.append(I)
 print(json.dumps({"scope":"closed signed eight-supports containing at least one signed eight-circuit","candidates":len(cs),"koszul":dict(ans),"unresolved":fail},indent=2))
if __name__=="__main__":main()
