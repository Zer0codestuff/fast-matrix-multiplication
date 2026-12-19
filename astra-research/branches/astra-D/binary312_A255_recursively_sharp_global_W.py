"""Global fixed W masks: follow rank-tight quotient slices, allowing either-side projection."""
from collections import Counter
import json,sys
from functools import lru_cache
from pathlib import Path
from itertools import product
from binary312_trade_census import bits,load_all,N,exact,target

def span_extend(space,u):return tuple(sorted(set(space)|{v^u for v in space}))

@lru_cache(maxsize=None)
def reductions(U,n):return tuple(min(x^q for q in U) for x in range(n))

def independent(X):
 E={}
 for x in X:
  while x:
   h=x.bit_length()-1
   if h not in E:E[h]=x;break
   x^=E[h]
 return tuple(E.values())

def run():
  T=load_all()[0];assert exact(T)==target and len(T)==313
  nr,nc=9,7; remaining=7; M=(1<<nc)-1
  rank1=[]
  for a in range(1,1<<nr):
    L=[0]*nc
    for i,t in enumerate(T):
      v=0
      for r in bits(a):v^=(t[2]>>(r*nc))&M
      for j in bits(v):L[j]|=1<<i
    b=S0=0
    for q in range(1,1<<nc):
      e=(q&-q).bit_length()-1;b^=1<<e;S0^=L[e]
      rank1.append((a,b,S0))
  rank1.sort(key=lambda t:t[-1].bit_count())
  cand=[]
  for l in Path(sys.argv[1] if len(sys.argv)>1 else 'binary312_A255_rank2_contractions_axis2.txt').read_text().splitlines():
    a,c,b,d,w,*u=map(int,l.split())
    g=sum(z<<(64*i) for i,z in enumerate(u))
    # C++ did transpose; restored original W layout, 9 logical output k rows × 7 logical i cols.
    p=(b,d);q=(a,c)
    hl=sum(q[0]<<(7*i) for i in bits(p[0]))^sum(q[1]<<(7*i) for i in bits(p[1]))
    ref=sum(((x&hl).bit_count()%2)<<i for i,(*_,x) in enumerate(T))
    assert g==ref and g.bit_count()==w
    cand.append((p,q,g,w))
  cand.sort(key=lambda t:t[3])
  deep=[]
  for path0 in sys.argv[3:]:
    for (a0,b0,H) in json.loads(Path(path0).read_text()):
      p,q=tuple(a0),tuple(b0);G=int(H,16)
      deep.append((p,q,G,G.bit_count()))
  deep.sort(key=lambda t:t[3])
  R0=max((len(p) for p,q,G,w in deep),default=2)
  maxpop=7*R0
  print('rank1',len(rank1),'rank2 low-support',len(cand),'rank3 scout',len(deep),flush=True)
  start=((0,),(0,),0);S=[start];seen={start};out=[];pro=0
  @lru_cache(maxsize=256)
  def masked(old):
    pop=old.bit_count();A=[];B=[];C=[]
    for a,b,g in rank1:
      if g.bit_count()>pop+7:break
      G=g&~old;s=G.bit_count()
      if s<=7:A.append((a,b,G,s))
    for a,b,g,w0 in cand:
      if w0>pop+14:break
      G=g&~old;s=G.bit_count()
      if s<=14:B.append((a,b,G,s))
    for a,b,g,w0 in deep:
      if w0>pop+maxpop:break
      if w0>pop+7*len(a):continue
      G=g&~old;s=G.bit_count()
      if s>0 and s%7==0 and s<=7*len(a):C.append((a,b,G,s))
    return A,B,C
  for st,(u,v,old) in enumerate(S):
    if st and st%32==0:print('state',st,'of',len(S),'coverage',pro.bit_count(),flush=True)
    if st>=8192:break
    W=[];A1,B1,C1=masked(old)
    for a,b,G,s in A1:
      if a in u or b in v:continue
      assert s>=7
      if s==7:W.append(((a,),(b,),G,(a,),(b,)))
    Z=reductions(u,512);X=reductions(v,128)
    for (a,c),(b,d),G,s in B1:
      # Project right and left coefficient vectors; determine rank of a 2-term dyad sum independently.
      comps=[]
      for x,y in ((a,b),(c,d)):
        x=Z[x];y=X[y]
        if x and y:comps.append((x,y))
      if len(comps)==0:r=0
      elif len(comps)==1:r=1
      else:
        (x,y),(z,w)=comps
        if x==z and y==w:r=0
        elif x==z or y==w:r=1
        else:r=2
      if not r:continue
      assert s>=7*r
      if s==7*r and r==2:W.append(((a,c),(b,d),G,(a,c),(b,d)))
      # If projected rank2 becomes rank1, reduce the projected linear pair to rank1 directions.
      if s==7 and r==1:
        if len(comps)==1:(x,y),=comps
        elif x==z:y^=w
        else:x^=z
        W.append(((x,),(y,),G,(a,c),(b,d)))
    for a,b,G,s in C1:
      X0=[0]*9
      for a0,b0 in zip(a,b,strict=True):
        x,y=Z[a0],X[b0]
        if x and y:
          for c in bits(x):X0[c]^=y
      bv=independent(X0);r=len(bv);assert 7*r<=s
      if 7*r!=s:continue
      av=independent(sum(((y>>c)&1)<<i for i,y in enumerate(X0)) for c in range(7))
      assert len(av)==r
      W.append((av,bv,G,a,b))
    for a,b,G,orig_a,orig_b in W:
      pro|=G
      uu=u;vv=v
      for x in a:uu=span_extend(uu,x)
      for y in b:vv=span_extend(vv,y)
      for nu,nv in ((uu,v),(u,vv),(uu,vv)):
        Q=nu,nv,old|G
        if Q not in seen:seen.add(Q);S.append(Q)
      out.append(dict(dead=list(bits(old)),left_span=u,right_span=v,modes_left=a,modes_right=b,tight_slot_indices=list(bits(G)), contraction_left=orig_a, contraction_right=orig_b))
  data=dict(visited=st+1,complete=st+1>=len(S),states=len(seen),tight_occurrences=len(out),protected_count=pro.bit_count(),protected=list(bits(pro)),steps=out)
  print({k:v for k,v in data.items() if k!='steps'},flush=True)
  Path(sys.argv[2] if len(sys.argv)>2 else 'binary312_A255_recursively_sharp_global_W_result.json').write_text(json.dumps(data,indent=2)+'\n')

if __name__=='__main__':run()
