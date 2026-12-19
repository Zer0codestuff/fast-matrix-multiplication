"""Given unconditional sharp quotient states, test omitted slots with one-extra-support slices."""
from collections import defaultdict,Counter
from functools import lru_cache
from pathlib import Path
import json,sys
from itertools import product
from binary312_trade_census import bits,load_all,N,exact,target
from audit_A255_global_fixedW_quotient_certificate import echelon,expand,quotient_col

def left_right(row):
 return tuple(echelon(sum(((q>>j)&1)<<i for i,q in enumerate(row))for j in range(7)).values()),tuple(echelon(row).values())

@lru_cache(maxsize=None)
def maps(E,F):
 e,f=echelon(E),echelon(F)
 return [quotient_col(x,e)for x in range(512)],[quotient_col(x,f)for x in range(128)]

def pmodes(a,b,E,F):
 A,B=maps(E,F);Q=[0]*9
 for x,y in zip(a,b,strict=True):
  for j in bits(A[x]):Q[j]^=B[y]
 return left_right(Q)

def run(source,out,r2,r3s):
 T=load_all()[0];assert exact(T)==target
 J=json.loads(source.read_text());known=set(J['protected']);W=[x[2]for x in T]
 start=((0,),(0,),0);S={start};remain=(set(range(313))-known);P=defaultdict(list)
 def record(E,F,K,a,b,active):
    l,r=pmodes(a,b,E,F);assert len(l)==len(r) and len(active)==7*len(l)
    L,R=frozenset(expand(E,l)),frozenset(expand(F,r))
    for j in active:P[j].append((L,R,(E,F),dict(left_span=E,right_span=F,dead=list(bits(K)),left=a,right=b,active=active,trigger=None)))
 for w in J['steps']:
    E,F,K=tuple(w['left_span']),tuple(w['right_span']),sum(1<<j for j in w['dead'])
    assert (E,F,K) in S
    a,b=w['contraction_left'],w['contraction_right'];U,V=tuple(w['modes_left']),tuple(w['modes_right'])
    Z=w['tight_slot_indices'];G=K|sum(1<<j for j in Z)
    EE,FF=expand(E,U),expand(F,V)
    S.update(((EE,F,G),(E,FF,G),(EE,FF,G)))
    record(E,F,K,a,b,Z)
 print('unconditional states',len(S),len(P),flush=True)
 C=[]
 # All rank-1 contraction signatures.
 for a in range(1,512):
    L=[0]*7
    for i,x in enumerate(W):
      z=0
      for j in bits(a):z^=(x>>(7*j))&127
      for j in bits(z):L[j]|=1<<i
    b=z=0
    for q in range(1,128):
      j=(q&-q).bit_length()-1;b^=1<<j;z^=L[j]
      C.append(((a,),(b,),z,z.bit_count()))
 for line in r2.read_text().splitlines():
    a,c,b,d,w,*u=map(int,line.split());M=sum(z<<(64*i) for i,z in enumerate(u))
    C.append(((b,d),(a,c),M,w))
 for path in r3s:
    for a,b,h in json.loads(path.read_text()):
      M=int(h,16);C.append((tuple(a),tuple(b),M,M.bit_count()))
 C.sort(key=lambda t:t[3]);rm=max(len(a)for a,b,M,w in C)
 @lru_cache(maxsize=256)
 def at_near(K):
    cap=K.bit_count()+7*rm+1;O=[]
    for a,b,M,w in C:
       if w>cap:break
       A=M&~K;n=A.bit_count()
       if n>1 and n%7==1 and n<=7*len(a)+1:O.append((a,b,A,n))
    return O
 pooled=defaultdict(list);count=0
 for ix,(E,F,K) in enumerate(sorted(S)):
    for a,b,A,n in at_near(K):
       l,r=pmodes(a,b,E,F)
       if n!=7*len(l)+1:continue
       assert len(l)==len(r)>0
       active=list(bits(A));forbidden=[x for x in active if x in remain]
       if not forbidden:continue
       C0=dict(left_span=E,right_span=F,dead=list(bits(K)),left=a,right=b,active=active,trigger='given by result row')
       allowed=(frozenset(expand(E,l)),frozenset(expand(F,r)),(E,F),C0)
       for x in forbidden:pooled[x].append(allowed)
       count+=1
    if ix%100==0:print(ix,len(S),'near',count,'targets',len(pooled),flush=True)
 result={}
 for x,L in pooled.items():
    by=defaultdict(list)
    for l,r,k,w in L:
      for j in w['active']:
        if j!=x:by[j].append((l,r,k,w))
    for j,Y in by.items():
       Z=Y+P[j]
       for h in (0,1):
          W0=None;why=[]
          for l,r,k,w in Z:
             before=W0;R=l if h==0 else r; W0=R if W0 is None else W0&R
             if W0!=before:why.append(w)
          for l,r,k,w in Z:
             if W0 <= set(k[h]):
                result[x]=dict(j=j,counter_mode=h,intersection=sorted(W0),witnesses=why,nonzero_after=w)
                break
          if x in result:break
       if x in result:break
 known.update(result)
 data=dict(state_count=len(S),near_slices=count,conditional_slots=len(pooled),discovered=len(result),known=len(known),forced_slot_ids=sorted(known),witnesses=result)
 print({k:v for k,v in data.items() if k!='witnesses'},flush=True)
 out.write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),list(map(Path,sys.argv[4:])))
