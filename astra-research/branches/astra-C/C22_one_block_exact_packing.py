"""Exact univariate common-left packing with whole Mid blocks in the safe window."""
from pathlib import Path
from itertools import product
import json,sys
from balanced_triangular_audit import polmul,coeff,full,mid

def place(a,b,c,T,p=1):
 s=a+b-1;H=a+s-1
 if T<a-1:return None
 W=[];finish=s
 for j in range(c):
  u=max(0,finish-j*T)
  if u>T-a+1 or j*T+u+H>c*T:continue
  W.append((j,u));finish=j*T+u+H
  if len(W)==p:return W
 return None

def exact(a,b,c,T,places,A,vec):
 s=a+b-1;H=a+s-1;p=len(places);X=[vec[j*b:(j+1)*b] for j in range(c+1)];Q=[vec[(c+1)*b+j*s:(c+1)*b+(j+1)*s] for j in range(p)];raw={j:(u,Q[i]) for i,(j,u) in enumerate(places)}
 E=[]
 for j in range(c):
  u,Z=raw.get(j,(0,[]));E.append([coeff(X[j],i)-coeff(X[j+1],i-T)+coeff(Z,i-u) for i in range(b+T)])
 W=[polmul(A,B) for B in E];tot=[sum(coeff(w,i-j*T) for j,w in enumerate(W)) for i in range(s+c*T)]
 QP={j:(u,tot[j*T+u:j*T+u+H]) for j,u in places};R=[tot[:s]]
 for j,w in enumerate(W):
  u,Z=QP.get(j,(0,[]));R.append([coeff(R[-1],i+T)-coeff(w,i+T)+coeff(Z,i+T-u) for i in range(s)])
 return [z for r in R for z in r]+[z for j,u in places for z in QP[j][1][a-1:s]]

def check(a,b,c,T,places):
 s=a+b-1;p=len(places);n=(c+1)*b+p*s;H=(c+1)*s+p*b;checked=0
 for ell,h in product(range(a),range(n)):
  A=[int(i==ell) for i in range(a)];X=[int(i==h) for i in range(n)]
  R=exact(a,b,c,T,places,A,X);V=[z for j in range(c+1) for z in full(A,X[j*b:(j+1)*b])]+[z for j in range(p) for z in mid(A,X[(c+1)*b+j*s:(c+1)*b+(j+1)*s])];assert R==V
  checked+=H
 return dict(a=a,b=b,c=c,T=T,Mids=p,checks=checked)
if __name__=='__main__':
 out=[]
 for a,b,c,p in product(range(1,5),range(1,6),range(2,7),range(1,4)):
  for T in range(1,3*(a+b)+10):
   z=place(a,b,c,T,p)
   if z:out.append(check(a,b,c,T,z));break
 summary=dict(cases=len(out),checks=sum(v['checks'] for v in out));print(summary)
 (Path(__file__).resolve().parent/'C-FMM-32-whole-Mid-packing-audit.json').write_text(json.dumps(dict(summary=summary,results=out),indent=2)+'\n')
