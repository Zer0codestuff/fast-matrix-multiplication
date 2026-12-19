"""Exact independent termwise delta replay of the three product column aggregate."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import gzip,hashlib,json
from audit_E45_adaptive_physical_replay import norm,header,rec

B=Path('../astra-B')
S='29x33x33_m14932_Q_B-E51-pi-Gamma-column-aggregate'
def run():
 J=json.loads((B/(S+'-certificate.json')).read_text());Q=tuple(J['shape'])
 with gzip.open(B/J['original'],'rb')as f:
   a,r=header(f.readline());T=[rec(l)for l in f];assert a==Q and len(T)==r==J['source_rank']
 src=(B/J['original']).name.removesuffix('.txt.gz')
 rt=json.loads((B/(src+'-tags.json')).read_text())
 tt=json.loads((B/(S+'-tags.json')).read_text())
 def normalized(w,U):
  a=[]
  for u in U:
    c,V=norm(u);assert c;a.append(V);w*=c
  return w,a
 H={};gone=set();used=set();replayed=[]
 for Z in J['groups']:
   h=Z['h'];p=Z['pivot'];Z0={i:F(v)for i,tag,v in Z['support']}
   X0=set(Z0)
   assert rt[p]==Z['pivot_tag'] and p in X0 and Z0[p]
   assert not (X0&used);used|=X0
   assert all(rt[i]==tag and tag[0]=='column' and tag[1][0]==h and tag[2]==5 for i,tag,v in Z['support'])
   C=defaultdict(F)
   for i,z in Z0.items():
      for j,c in T[i][1][2]:C[j]+=z*c
   assert not any(C.values())
   w,Y=T[p];f,G=norm(Y[1]);W=w*f;gone.add(p)
   for i in X0-{p}:
     u,V=T[i];g,G0=norm(V[1]);assert G==G0
     R=defaultdict(F)
     for j,a in V[0]:R[j]+=u*g*a
     for j,a in Y[0]:R[j]-= (W*Z0[i]/Z0[p])*a
     R0=[(j,a)for j,a in R.items() if a];assert R0
     # Normalize independently all integer-cleared axes, transferring denominators to scalar.
     from math import lcm
     d=lcm(*(x.denominator for j,x in R0))
     H[i]=normalized(F(1,d),[[(j,int(a*d))for j,a in R0],G,V[2]])
   replayed.append(dict(h=h,pivot=p,coefficients=len(C),source_terms=len(X0)))
 assert len(gone)==r-J['rank']
 H0=hashlib.sha256();k=0
 with gzip.open(B/J['new'],'rb')as g:
  h=g.readline();H0.update(h);u,n=header(h);assert u==Q and n==J['rank']
  for i,t in enumerate(T):
   if i in gone:continue
   a=g.readline();assert a;H0.update(a);X=normalized(*rec(a))
   expect=H[i]if i in H else normalized(*t)
   assert X==expect,(i,k)
   assert tt[k]==rt[i];k+=1
  assert not g.read()
 assert k==J['rank'] and H0.hexdigest()==J['sha256_uncompressed']
 R= dict(shape=Q,original=r,new=k,all_rows_replayed=k,changed_rows=len(H),deleted=len(gone),groups=replayed,sha256_uncompressed=H0.hexdigest())
 Path('audit_B_E51_pi_gamma_column_aggregate_result.json').write_text(json.dumps(R,indent=2)+'\n');print(R,flush=True)
if __name__=='__main__':run()
