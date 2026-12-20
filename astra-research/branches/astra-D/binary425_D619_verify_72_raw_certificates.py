from pathlib import Path
import re
def dy(a,b):return sum(b<<(5*i) for i in range(4) if (a>>i)&1)
def rank(V):
 R={}
 for x in V:
  while x:
   k=x.bit_length()-1
   if k not in R:R[k]=x;break
   x^=R[k]
 return len(R)
def span(V):
 S={0}
 for x in V:S.update({y^x for y in S})
 return S
out=[]
for l in Path('binary425-D619-two-size3-independent-raw-cert.log').read_text().splitlines():
 if not l.startswith('BOTH '):continue
 ih,A=l.split(' A ');i,j=map(int,re.findall(r'\d+',ih))
 A,B=A.split(' B ');B,F=B.split(' FOUR ');F,H=F.split(' HIGH ');H,R=H.split(' ranks ')
 A=list(map(int,A.split()));B=list(map(int,B.split()));F=list(map(int,F.split()))
 H=[tuple(map(int,p.split(','))) for p in H.split()];R=list(map(int,R.split()))
 assert len(A)==len(B)==6 and len(F)==4 and len(H)==len(set(H))==8
 x=dy(A[i],B[i]);y=dy(A[3+j],B[3+j])
 assert F[0] in {dy(A[i],b) for b in range(1,32) if b!=B[i]}
 assert F[1] in {dy(a,B[i]) for a in range(1,16) if a!=A[i]}
 assert F[2] in {dy(A[3+j],b) for b in range(1,32) if b!=B[3+j]}
 assert F[3] in {dy(a,B[3+j]) for a in range(1,16) if a!=A[3+j]}
 G=[(dy(A[t]^A[3+u],B[t]^B[3+u]),int(t==i)|int(u==j)<<1) for t,u in H]+list(zip(F,[1,1,2,2]))
 S=span([g|(v<<20) for g,v in G])
 assert len(S)==1<<R[0] and rank([g for g,v in G])==R[0]
 old=[dy(A[k],B[k])for k in range(6)]
 assert rank(old)==6 and rank(old+[g for g,v in G])==6+R[0]
 L=[old[k]for k in range(6)if k not in [i,j+3]]+[v for v in S if v<1<<20]
 T=L+[x^F[0],y^F[2]]
 d=[dy(A[t],B[3+u])for t,u in H]
 assert rank(T)==R[1] and rank(T+d)==R[2]
 assert R[2]-R[1]<8
 out.append(R[2]-R[1])
assert len(out)==72
print(dict(certificates=len(out),raw_diagonal_hist={i:out.count(i)for i in sorted(set(out))}))
