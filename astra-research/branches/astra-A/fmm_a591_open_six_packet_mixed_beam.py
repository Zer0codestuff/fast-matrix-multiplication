"""Exact 24→23 search around the only six-packet orbit not closed by actual global matrices."""
from pathlib import Path
from itertools import product
import argparse,subprocess,json,random
from fmm_a492_verified_mixed_bridge_seed_generator import coeff,V,xor

def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=80);P.add_argument('--samples',type=int,default=500);a=P.parse_args()
 d=json.loads(a.source.read_text())['records'];q=next(x for x in d if not x['rank24']);T=[(u,1<<i,w)for i,(u,v,w)in enumerate(q['factors'])];M=[(u<<(6*p),V(p,v),w<<(6*p))for p in range(4)for u,v,w in T];E=coeff(M,24,27,24);R=[M];rr=random.Random(591)
 for s in range(a.samples):
  if s%12:
   i,j=rr.sample(range(4),2);u,x,w=rr.choice(T);p,y,z=rr.choice(T);
   f=rr.choice(sorted({t[2]for t in T}-{w}));g=rr.choice(sorted({t[0]for t in T}-{p}));
   if s%3==0:f,g=rr.randint(1,15),rr.randint(1,15)
   ui,wi,fi=u<<(6*i),w<<(6*i),f<<(6*i);uj,wj,gj=p<<(6*j),z<<(6*j),g<<(6*j);aa,bb=V(i,x),V(j,y)
   S=[(ui^gj,aa,wi^fi^wj),(ui^uj^gj,bb,fi^wj),(ui^gj,aa^bb,fi^wj),(gj,aa,wi),(uj,bb,fi)];K={(ui,aa,wi),(uj,bb,wj)};Y=[z for z in M if z not in K]+S
  else:
   x=rr.choice(T)[1];ed=[(0,3),(1,3),(2,3)]if s%24==0 else [(0,1),(1,2),(2,3)];S=[];K=set()
   for e,(i,j) in enumerate(ed):
    J={i}
    for _ in range(3):
     for t,(q0,r) in enumerate(ed):
      if t!=e and (q0 in J or r in J):J.update((q0,r))
    v=xor(V(k,x)for k in J);u,w=[(u,w)for u,z,w in T if z==x][0];ui,wi=u<<(6*i),w<<(6*i);uj,wj=u<<(6*j),w<<(6*j)
    S.extend([(ui^uj,v,wi^wj),(ui,v,wj),(uj,v,wi)]);K.update([(ui,V(i,x),wi),(uj,V(j,x),wj)])
   assert len(K)==4;Y=[z for z in M if z not in K]+S
  assert coeff(Y,24,27,24)==E and len(Y) in [27,29];R.append(Y)
 f=a.out.with_suffix('.txt')
 with f.open('x')as fp:
  print(len(R),file=fp)
  for q in R:
   print(len(q),file=fp)
   for z in q:print(*z,file=fp)
 fn=a.out.with_suffix('.log')
 with f.open()as fp,fn.open('x')as out:
  c=subprocess.run(['tmp/fmm_a591_open_six_packet_mixed_beam',str(a.seconds),'591','120000','30'],stdin=fp,stdout=out,stderr=subprocess.STDOUT,timeout=a.seconds+8,check=True)
 L=fn.read_text().splitlines();W=[];H=[]
 for i,s in enumerate(L):
  if not s.startswith(('WIN ','RANK_MAX_MIXED ','NEW_MIXED ','POOL ')):continue
  k,l=s.split();n=int(l)
  if k=='POOL':
   if len(H)>=28:continue
  Z=[tuple(map(int,t.split()))for t in L[i+1:i+1+n]]
  assert coeff(Z,24,27,24)==E
  (H if k=='POOL'else W).append(dict(rank=n,kind=k,terms=Z))
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),packet=q if False else d[2],seed_count=len(R),outcome=[x for x in L if x.startswith(('DONE ','PROFILE '))],states=W,pool=H,scope='Genuine directed mixed starts at 27 or29 products by verified dependent three-bridge or independent tree identities. Saved states exactly re-expand; any rank23 is a real binary 24→23 patch. Timeout and bounded sampling are not exclusions.'),fp,indent=2);fp.write('\n')
 print([(x['rank'],x['kind'])for x in W],flush=True)
if __name__=='__main__':main()
