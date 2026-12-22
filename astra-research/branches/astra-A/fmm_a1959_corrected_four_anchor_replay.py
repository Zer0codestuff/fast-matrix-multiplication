"""A1956: orthogonal raw tensor parsing, exact FLINT linear tests.
Replay every pure pin and independently derive all four-slot quotient charges.
"""
from pathlib import Path
import collections as co,itertools as it,json
from flint import fmpq as Q,fmpq_mat as M

def rows(M0):return [[M0[i,j]for j in range(M0.ncols())]for i in range(M0.nrows())]
def mat(L,n=36):return M(L) if L else M(0,n)
def rank(L,n=36):return mat(L,n).rank()
def null(L,n):
 A,k=mat(L,n).rref();I=[]
 for i in range(k):
  j=next(j for j in range(n)if A[i,j]);I.append(j)
 out=[]
 for j in range(n):
  if j in I:continue
  out.append([Q(1)if j==l else -A[I.index(l),j] if l in I else Q(0) for l in range(n)])
 return out
def mul(A,B):
 assert all(len(a)==len(B)for a in A)
 return rows(M(A)*M(B))if A else []
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def vec(k,L):return [dot(k,v)for v in zip(*L)]
def orbit(C0):
 G=[]
 for u in C0:
  X=[Q(0)]*36
  for i,q in u:X[i]=Q(str(q))
  G.append(X)
 return G

def main():
 raw=json.loads(Path('FMM-A1538-inner-sequential-v2-3-r153.json').read_text())['formula']
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 I=sum(grp,[]);S=[orbit(s)for s in raw];assert len(S)==153
 G=[[S[i][h]for i in I]for h in range(3)]
 H0=[[null([S[i][h]for i in J],36)for J in grp]for h in range(3)]
 N=[null(g,36)for g in G];assert all(len(n)==18 for n in N)
 S0=[[S[i][h]for i in range(len(S))]for h in range(3)]
 R=[[[dot(u,v)for v in N[h]]for u in S0[h]]for h in range(3)]
 A=json.loads(Path('FMM-A1958-corrected-four-anchor-quotient-pressure-result.json').read_text())['data']
 C0=json.loads(Path('FMM-A1954-four-anchor-frontier-result.json').read_text())['stops']
 exact_pairs={tuple(x['I'])for x in json.load(open('FMM-A1777-simultaneous-multi-pin-lift-result.json'))[0]['cases'] if x['winner']}
 known=exact_pairs|{tuple(j['I'])for j in C0['3']}
 result=co.Counter();out=[]
 for X in A:
  J=X['I']
  if W:=X.get('walk'):
   K=[[],[],[]];T=J.copy()
   for step in W:
    i=step[0]
    if i=='known':
     assert list(step[1:])==T
     assert len(T)==1 or tuple(T)in known
     for a in range(3):
      V=G[a]+[S0[a][j]for j in T];L=K[a]
      assert rank(V+L)==rank(V)+rank(L)
     T=[];break
    h,g=step[1:];assert h!=g and i in T
    T.remove(i)
    V=G[h]+K[h]+[S0[h][j]for j in T]
    assert rank(V+[S0[h][i]])==rank(V)+1
    V=G[g]+K[g]
    assert rank(V+[S0[g][i]])==rank(V)+1
    K[g].append(S0[g][i]);result['pure_steps']+=1
    assert all(rank(K[a]+[S0[a][j]])==len(K[a])+1 for j in T for a in range(3))
   assert not T
   result['pure_paths']+=1
   continue
  assert sorted(sum((list(g)for g in X['components']),[]))==sorted(I+J)
  cmp=[]
  for group in X['components']:
   cmp.append(dict(anchors=len(set(group)&set(J)),r=len(group),dimensions=[rank([S0[h][j]for j in group])for h in range(3)]))
  for h in range(3):
   assert rank([S0[h][j]for j in I+J])==sum(c['dimensions'][h]for c in cmp)
  # If independent product spaces across groups and at most one non-BPR group,
  # exact group rank (from the already settled ≤3-anchor totals) is additive.
  sep=False
  if sep:result['closed_by_separated_BPR']+=1
  F=[[S0[h][j]for j in J]for h in range(3)];O=[[R[h][j]for j in J]for h in range(3)]
  chart_best=0;proofs=[]
  for w in X['charts']:
   c=w['C'];Kc=null(list(map(list,zip(*O[c]))),len(J))
   D=[vec(k,F[c])for k in Kc]
   d=rank(D);assert d==w['lost_dim']
   dc=rank(F[c]);assert dc==w['native_C_width']
   assert [d-rank([[dot(v,u)for u in n]for v in D],len(n))for n in H0[c]]==w['C_lost_by_host']
   for a,b in [((c+1)%3,(c+2)%3),((c+2)%3,(c+1)%3)]:
    Ka=null(list(map(list,zip(*O[a]))),len(J))
    Z=[vec(k,F[a])for k in Ka];L=len(Ka);rb=rank(O[b],18)
    q0=rank(Z)
    x=w['charges'][f'{a}{b}']
    assert q0==x['forced_A_relation_width']
    if dc==len(J):
     best=rb+1
     for mask in range(1<<len(J)):
      U=[i for i in range(len(J))if(mask>>i)&1]
      V=[[k[i]for k in Ka]for i in U]
      M0=V+list(map(list,zip(*Z))) if Z else V
      if rank(V,L)==rank(M0,L):
       best=min(best,rank([O[b][i]for i in U],18))
    else:
     # Direct affine consistency for vanishing whole exterior B tensor.
     # Columns are indexed by anchors, rows by (B-quotient, physical C).
     E=[list(q)for q in zip(*[[u*v for u in ov for v in cv]for ov,cv in zip(O[b],F[c])])]
     A0=Ka+E
     W0=[list(row)+list(rhs)for row,rhs in zip(A0,Z+[[Q(0)]*36 for _ in E])]
     best=int(rank(W0,len(J)+36)>rank(A0,len(J)))
    assert [len(J)-L,best]==x['guarantee'],(J,a,b,c,x,len(J)-L,best)
    result['independent_charge_charts']+=1;chart_best=max(chart_best,len(J)-L+best)
    if d==0 and len(J)-L+best>=4:proofs.append([a,b,c,len(J)-L,best])
  if proofs:result['closed_by_lossless_cut']+=1
  out.append(dict(I=J,blocks=cmp,separated_proof=sep,lossless_cuts=proofs,highest_charge=chart_best))
 print(dict(result),flush=True)
 with Path('FMM-A1959-corrected-raw-independent-charge-replay-result.json').open('x')as file:
  json.dump(dict(tally=result,data=out),file,indent=2)
if __name__=='__main__':main()
