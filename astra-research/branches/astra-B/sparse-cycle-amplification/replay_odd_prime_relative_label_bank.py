"""Independent finite ordinary F3 replay of signed relative-label banks."""
from itertools import product
from pathlib import Path
from random import Random
import json
HERE=Path(__file__).parent
P=3;d=4;q=P**d

DIG=[tuple((v//3**j)%3 for j in range(d))for v in range(q)]
def num(x):return sum((a%3)*3**j for j,a in enumerate(x))
ADD=[[num(tuple(x+y for x,y in zip(a,b)))for b in DIG]for a in DIG]
NEG=[num(tuple(-x for x in a))for a in DIG]
def sub(a,b):return ADD[a][NEG[b]]
def m(a,b):
 w=[0]*7
 for i,x in enumerate(DIG[a]):
  for j,y in enumerate(DIG[b]):w[i+j]+=x*y
 for j in (6,5,4):w[j-4]-=2*w[j];w[j-3]-=w[j]
 return num(w[:4])
MUL=[[m(a,b)for b in range(q)]for a in range(q)]
def pw(a,k):
 x=1
 while k:
  if k&1:x=MUL[x][a]
  k//=2;a=MUL[a][a]
 return x
def tr(a):
 v=0
 for j in range(d):v=ADD[v][pw(a,3**j)]
 assert v in (0,1,2)
 return v
def addv(L):
 r=0
 for a in L:r=ADD[r][a]
 return r
def inv_mat(M):
 k=len(M);A=[list(r)+[int(i==j)for j in range(k)]for i,r in enumerate(M)]
 for j in range(k):
  idx=next(i for i in range(j,k)if A[i][j]);A[idx],A[j]=A[j],A[idx]
  a=pw(A[j][j],q-2);A[j]=[MUL[a][x]for x in A[j]]
  for i in range(k):
   if i!=j:
    b=A[i][j];A[i]=[sub(v,MUL[b][w])for v,w in zip(A[i],A[j])]
 assert [r[:k]for r in A]==[[int(i==j)for j in range(k)]for i in range(k)]
 return [r[k:]for r in A]
def ma(*vs):return tuple(sum(s)%3 for s in zip(*vs))
NULL=(0,0,0,0)
def ms(a,b):return tuple((a*x)%3 for x in b)
def mm(a,b):return tuple((a[2*(i//2)]*b[i%2]+a[2*(i//2)+1]*b[i%2+2])%3 for i in range(4))
def dot(A,B):return ma(*(mm(a,b)for a,b in zip(A,B,strict=True)))
assert mm((0,1,0,0),(0,0,1,0))!=mm((0,0,1,0),(0,1,0,0))
def T(b,cols):return addv(v for j,v in enumerate(cols)if b>>j&1)

def run():
 L,ell=6,4;N,k=1<<L,1<<ell
 # Singular first map with exactly one collision among all binary labels.
 cols=(1,3,9,13)
 sections={};R=[]
 for b in range(k):
  i=T(b,cols)
  if i in sections:R.append(b)
  else:sections[i]=b
 assert len(R)==1 and len(R)<=k*(k-1)/(2*q)
 parts=[(cols,{b:i for i,b in sections.items()}),((1,3,9,27),{b:b%3 for b in R})]
 # Make the singleton label explicitly obey its linear map.
 C2,S2=parts[1];parts[1]=(C2,{b:T(b,C2)for b in S2})
 allB={b for _,D in parts for b in D};assert len(allB)==k
 # e=40 has ternary digits (1,1,1,1). Its orbit is size 1, trace normalized.
 exps=(0,40);D=[e for e,A in enumerate(DIG)if all(x in (0,1)for x in A)]
 z=next(i for i in range(2,q)if all(pw(i,(q-1)//p)!=1 for p in (2,5)))
 H0=tuple(pw(z,i)for i in range(len(D)))
 H1=tuple(pw(z,i)for i in range(len(D),2*len(D)))
 assert len(set(H0+H1))==2*len(D)
 V=[[pw(t,e)for e in D]for t in range(q)]
 I0,I1=[inv_mat([V[t]for t in H])for H in (H0,H1)]
 def routing(target,H,Vinv):
  wt=[]
  for j in range(len(H)):
   coef=addv(MUL[V[target][i]][Vinv[i][j]]for i in range(len(H)))
   wt.append(tr(coef)*pow(d,-1,3)%3)
  return wt
 expA=[[0 if u==0 else tr(pw(u,e))*pow(d*d,-1,3)%3 for e in exps]for u in range(q)]
 expB=[[0 if u==0 else tr(pw(u,(-e)%(q-1)))for e in exps]for u in range(q)]
 diagonal=0
 for _,cls in parts:
  for targets,H,I in [(set(cls.values())-set(H0),H0,I0),
                      (set(cls.values())&set(H0),H1,I1)]:
   for i,j,p,r in product(targets,targets,range(2),range(2)):
    a=[expA[sub(v,j)][p]*expB[sub(v,j)][r]%3 for v in range(q)]
    wt=routing(i,H,I)
    assert (sum(a[t]*m for t,m in zip(H,wt))-a[i])%3==int(i==j and p==r)
    diagonal+=1
 def gw(a):return sum((((a&v).bit_count()&1)<<j)for j,v in enumerate((1,2,4,8,7,14)))
 C=[gw(a)for a in range(k)];assert len(set(C))==k and all(c%k==i for i,c in enumerate(C))
 scaled=sum((2.0**r.bit_count())*2.0**(-C[r].bit_count())for r in range(1,k))
 assert scaled==sum(2.0**(-(C[r]>>ell).bit_count())for r in range(1,k))
 rng=Random(61238)
 A,B=[[[tuple(rng.randrange(3)for _ in range(4))for _ in exps]for _ in range(N)]for _ in range(2)]
 F,G=[[[ma(*(ms(coef[p],row[p])for p in range(len(exps))))for coef in tab]for row in DAT]
      for tab,DAT in [(expA,A),(expB,B)]]
 bank={};uses=0;good=bad=priv=0;out={};both=set()
 for t in range(N):
  W=[t&c for c in C]
  if len(set(W))!=k:
   for a in range(N):
    out[a,a^t]=dot(A[a],B[a^t]);bad+=1
   continue
  seen=set()
  for a in range(N):
   if a in seen:continue
   seen.update(a^w for w in W)
   for j,(Cs,cls) in enumerate(parts):
    labels={i:b for b,i in cls.items()}
    for h,(targets,H,I) in enumerate([(set(labels)-set(H0),H0,I0),
                                      (set(labels)&set(H0),H1,I1)]):
     if not targets:continue
     both.add((j,h))
     dat={}
     for v in set(H)|targets:
      right={i:F[a^W[labels[i]]][sub(v,i)] for i in targets}
      left={i:G[a^W[labels[i]]^t][sub(v,i)] for i in targets}
      priv+=1
      S=mm(ma(*right.values()),ma(*left.values()))
      corr=NULL
      for i,i2 in product(targets,repeat=2):
       if i==i2:continue
       b,b2=labels[i],labels[i2];x,y=a^W[b],a^W[b2]^t
       r=b^b2;D0=sub(i2,i);u=sub(v,i)
       assert not (x^y)&C[r]
       assert D0==addv(Cs[jj] if b2>>jj&1 else NEG[Cs[jj]] for jj in range(ell) if r>>jj&1)
       key=(x,y,j,r,D0,u)
       raw=F[x][u],G[y][sub(u,D0)]
       assert raw==(right[i],left[i2])
       if key in bank:assert bank[key][0]==raw
       else:bank[key]=raw,mm(*raw)
       corr=ma(corr,bank[key][1]);uses+=1
      dat[v]=ma(S,ms(2,corr))
     for i in targets:
      b=labels[i];key=(a^W[b],a^W[b]^t)
      wt=routing(i,H,I)
      assert key not in out
      out[key]=ma(ms(2,dat[i]),*(ms(v,dat[t0])for v,t0 in zip(wt,H)))
      good+=1
 assert len(out)==N*N and good and bad and len(bank)<uses
 assert all(out[x,y]==dot(A[x],B[y])for x,y in out)
 for j,(Cs,S) in enumerate(parts):
  for r in range(1,k):
   diffs={sub(S[b^r],S[b])for b in S if b^r in S}
   assert len(diffs)<=2**r.bit_count()
 return dict(q=q,k=k,outer_side=N,width=2,injective_class_sizes=[len(S)for _,S in parts],
             systematic_weighted_enumerator=scaled,diagonal_coefficients=diagonal,actual_helper_tape_classes=sorted(both),active_bank_keys=len(bank),
             physical_bank_uses=uses,private_products=priv,good_outputs=good,bad_outputs=bad,
             integrated_noncommutative_M2F3_outputs=len(out))
if __name__=='__main__':
 report=run();print(report,flush=True)
 (HERE/'ODD-PRIME-RELATIVE-LABEL-BANK-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
