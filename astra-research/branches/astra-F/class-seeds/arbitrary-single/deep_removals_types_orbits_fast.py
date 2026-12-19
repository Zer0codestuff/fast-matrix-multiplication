#!/usr/bin/env python3
"""Resume the exact old C5 canonical census using an independent C++ canonicalizer."""
from deep_removals_types_orbits import *
import sys,subprocess

def main(n,name):
 S=read(name);source=H/f'deep_removals_{name}_n{n}_postcodim1_masks.txt'
 sig={};allm=[];c=Counter();timer=time.monotonic()
 with source.open() as f:
   for l in f:
      z,a,b,d=map(int,l.split());assert z not in sig;sig[z]=tuple(sorted((a,b,d)));allm.append(z)
 W,R=orbits(allm,name)
 base=H/f'deep_removals_types_{name}_n{n}_orbits';assert len(R)==12
 sample={}
 existing=base.with_suffix('.journal.jsonl')
 if existing.exists():
  for l in existing.open():
    try:z,x,y=json.loads(l)
    except json.JSONDecodeError:continue
    sample[z]=(tuple(map(tuple,x)),y)
 print('orbits',len(W),'masks',len(sig),'group',len(R),'independent overlap',len(sample),flush=True)
 A0={};E={};inv=H/f'deep_removals_{name}_n{n}_canonical_fast.in';out=inv.with_suffix('.out')
 if '--join' not in sys.argv:
  with inv.open('w') as f:
   print(n,file=f)
   for z,L in W:
    j=tuple(bits(z));assert len(j)==n and all(sig[k]==sig[z] for k in L)
    K=tuple(sorted(span_basis(S[k][m] for k in j) for m in range(3)))
    assert tuple(sorted(n-(len(x).bit_length()-1) for x in K))==sig[z]
    print(z,*[w for p in K for w in (len(p),*p)],file=f)
  print('generated input',round(time.monotonic()-timer,3),flush=True)
  with inv.open() as f,out.open('w') as g:
   subprocess.run([str(H/'deep_relations_canonical.run')],stdin=f,stdout=g,check=True)
  print('canonical done',round(time.monotonic()-timer,3),flush=True)
 with out.open() as f:
  for z,L in W:
   l=list(map(int,next(f).split()));p,t,*r=l;assert p==z
   B=[]
   for m in range(3):q=r[0];B.append(tuple(r[1:q+1]));r=r[q+1:]
   assert not r;B=tuple(B)
   if z in sample:assert sample[z]==(B,t);c['independent_agreed']+=1
   if B not in A0:
     A0[B]={'rank_type':[n-(len(x).bit_length()-1) for x in B],'relations':B,'terms':coord(B,n),'witness':(name,tuple(bits(z))),'masks':[]}
   A0[B]['masks'].extend(L);c['masks']+=len(L);c['tests']+=t
  assert not f.readline()
 assert c['masks']==len(sig) and c['independent_agreed']==len(sample)
 result=[A0[B] for B in sorted(A0)];c['types']=len(result)
 dst=H/f'deep_removals_types_{name}_n{n}_orbits_fast.json';dst.write_text(json.dumps(result,separators=(',',':'))+chr(10))
 print(name,n,dict(c),'shape_counts',Counter(tuple(b['rank_type']) for b in result),'wall',round(time.monotonic()-timer,3),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2])
