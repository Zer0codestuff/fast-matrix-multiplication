"""Actual E41 physical pair-kernel audit in anchored neighborhoods."""
from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction as F
import json,sys
from pathlib import Path
import verify_tensor as V

def bits(x):
 while x:
   b=x&-x;yield b.bit_length()-1;x^=b

def cols(u,v,nb):
 return {i*nb+j:a*b for (i,a),(j,b) in product(u,v)}

def dep(C,mod=0):
 E={};Z=[]
 for i,X0 in enumerate(C):
    R={j:(a%mod if mod else F(a)) for j,a in X0.items() if not mod or a%mod};K={i:1 if mod else F(1)}
    while R:
       q=min(R);a=R[q]
       if q in E:
          for W,D in zip((R,K),E[q]):
             for j,b in D.items():
                c=W.get(j,0)-a*b
                if mod:c%=mod
                if c:W[j]=c
                else:W.pop(j,None)
       else:
          inv=pow(a,-1,mod)if mod else 1/a
          M=lambda d:{j:(v*inv%mod if mod else v*inv)for j,v in d.items()}
          E[q]=(M(R),M(K));break
    else:Z.append(K)
 return len(E),Z

def run(path,prefix):
 d,T,ring,layout,sha=V.read(path);tags=[(g,tuple(P),r)for g,P,r in json.loads(Path(str(path).removesuffix('.txt.gz')+'-tags.json').read_text())]
 assert len(tags)==len(T)
 n=(d[-1]-1)//2;M=[(0,1,2,3,4,5),(0,1,2,3,4,5,n-1),(0,1,2,3,4,5,n),(0,1,2,3,4,5,n-1,n)]
 J=[]
 for Q in M:
    I=[i for i,(g,V0,r) in enumerate(tags) if all(j in Q for j in V0)]
    for h in range(3):
      a,b=(h+1)%3+1,(h+2)%3+1;w=d[b-1]*d[b%3];E={};null=[]
      for i,s in enumerate(I):
         u,v=T[s][a:b+1] if b==a+1 else (T[s][a],T[s][b])
         c=sum(1<<(w*x+y)for (x,p),(y,q) in product(u,v)if (p*q)%2);key=1<<i
         while c:
          k=c.bit_length()-1
          if k not in E:E[k]=(c,key);break
          q,r=E[k];c^=q;key^=r
         else:null.append(key)
      print(Q,h,'products',len(I),'rank2',len(E),'lowest null supports',sorted(x.bit_count()for x in null)[:30],flush=True)
      # Work only on union of short or structurally simple binary relations; a finite scout.
      tested=[];seen=set()
      for z in sorted(null,key=int.bit_count)[:80]:
         ids=tuple(I[j]for j in bits(z))
         if ids in seen:continue
         seen.add(ids);K=[cols(T[i][a],T[i][b],w)for i in ids]
         r,P=dep(K,65521)
         if r<len(ids):
            r1,W=dep(K)
            if r1<len(ids):
              print('EXACT PAIR WIN',Q,h,len(ids),r1,[tags[i]for i in ids],flush=True)
              Path(prefix+'_WIN.json').write_text(json.dumps(dict(shape=d,axis=h,ids=ids,tag=[tags[i]for i in ids],rel=[[(ids[j],str(c))for j,c in q.items()]for q in W]),indent=2)+'\n')
              return
         tested.append([len(ids),r])
      J.append(dict(labels=Q,axis=h,products=len(I),rank_mod2=len(E),short_support_tests=tested))
      Path(prefix+'_result.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),sys.argv[2])
