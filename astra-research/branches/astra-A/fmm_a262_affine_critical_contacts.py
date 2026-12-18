"""All rational parameters of the verified affine families with new exact factor contacts."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
from math import gcd,isqrt
import argparse,json,time

def roots(x,y,z):
 if not z:return [F(-x,y)] if y else []
 q=y*y-4*x*z
 if q<0:return []
 w=isqrt(q)
 if w*w!=q:return []
 return list({F(-y+w,2*z),F(-y-w,2*z)})
def affine(T,U):
 A=[T[k] for k in ('u','v','w')];D=[[tuple(y-x for x,y in zip(v,w)) for v,w in zip(T[k],U[k])] for k in ('u','v','w')];
 g=gcd(*(x for w in D for v in w for x in v));return A,[[tuple(x//g for x in v) for v in w] for w in D],g

def main():
 p=argparse.ArgumentParser();p.add_argument('lines',type=Path);p.add_argument('out',type=Path);p.add_argument('--keep',type=int,default=80);a=p.parse_args();Z=json.loads(a.lines.read_bytes());R=[];F0=[]
 for G in Z['lines']:
    if not G['exact_affine']:continue
    T,U=[json.loads(Path(G[s]).read_bytes()) for s in ('source','other')];A,D,g=affine(T,U);assert g==G['primitive_step_scale'];m=T['m'];H=defaultdict(list);constant=0;C=Counter()
    for k in range(3):
       for i,j in combinations(range(m),2):
          u,v=A[k][i],A[k][j];x,y=D[k][i],D[k][j];
          if not any(x) and not any(y):continue
          h=next(l for l,w in enumerate(zip(u,v,x,y)) if any(w));cand=None
          for l in range(len(u)):
             if l==h:continue
             z=(u[h]*v[l]-u[l]*v[h],u[h]*y[l]+x[h]*v[l]-u[l]*y[h]-x[l]*v[h],x[h]*y[l]-x[l]*y[h])
             if any(z):cand=roots(*z);break
          if cand is None:constant+=1;continue
          for t in cand:
             U0=[F(a)+t*b for a,b in zip(u,x)];V0=[F(a)+t*b for a,b in zip(v,y)];
             if not any(U0) or not any(V0):raise RuntimeError('zero factor contradicts exact rank projection sweep')
             h0=next(i for i,z in enumerate(U0) if z);v0=V0[h0]
             if v0 and all(a*v0==U0[h0]*b for a,b in zip(U0,V0)):H[t].append((k,i,j));C[k]+=1
    print(dict(source=G['source'],other=G['other'],critical=len(H),contacts=C,persistent_changed=constant),flush=True)
    Q=[]
    for t,O in sorted(H.items()):
       V=dict(parameter=str(t),integral_parameter=t.denominator==1,contacts=O);Q.append(V)
       if len(F0)>=a.keep:continue
       f=a.out.with_name(a.out.stem+f'-line{len(R)}-param{t.numerator}over{t.denominator}.json');
       X={k:[[int(q) if q.denominator==1 else str(q) for q in (F(r)+t*c for r,c in zip(x,y))] for x,y in zip(A[i],D[i])] for i,k in enumerate('uvw')}
       with f.open('x') as q:json.dump(dict(n=T['n'],m=T['m'],**X),q,separators=(',',':'));q.write('\n')
       V['scheme']=str(f);F0.append(str(f))
    R.append(dict(source=G['source'],other=G['other'],rank=T['m'],step=g,critical_classes=Q,persistent_changed_contacts=constant))
 with a.out.open('x') as q:json.dump(dict(lines=R,schemes=F0,scope='All rational new exact same-factor contacts by solving and independently checking degree<=2 wedge equations along each verified affine family. Persistent contacts enumerated separately.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
