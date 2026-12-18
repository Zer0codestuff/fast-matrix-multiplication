"""One-variable exact common-left packing from disjoint guarded Q chunks."""
from pathlib import Path
from itertools import product
import json,sys
from balanced_triangular_audit import polmul,coeff,desired

def params(a,b,c,t):
 s=a+b-1;T=t+a-1;k=(s+t-1)//t
 return s,T,k,(c-k)*T>=s

def P(a,b,c,t,A,vec):
 s,T,k,ok=params(a,b,c,t);assert ok,(a,b,c,t,s,T,k)
 X=[vec[j*b:(j+1)*b] for j in range(c+1)];Q=vec[(c+1)*b:];Bits=[Q[j*t:(j+1)*t] for j in range(c)]
 assert len(Q)==s and len(A)==a
 E=[[coeff(X[j],i)-coeff(X[j+1],i-T)+coeff(Bits[j],i-s) for i in range(b+T)] for j in range(c)]
 W=[polmul(A,B) for B in E];lazy=[sum(coeff(w,i-j*T) for j,w in enumerate(W)) for i in range(s+c*T)]
 chunks=[lazy[s+j*T:s+(j+1)*T] if j<k else [0]*T for j in range(c)]
 Z=[lazy[:s]]
 for w,Qj in zip(W,chunks):Z.append([coeff(Z[-1],i+T)-coeff(w,i+T)+coeff(Qj,i+T-s) for i in range(s)])
 reconstructed=[sum(coeff(q,i-t*j) for j,q in enumerate(chunks[:k])) for i in range(a+s-1)]
 return [z for r in Z for z in r]+reconstructed[a-1:s]

def check(a,b,c,t):
 s,T,k,ok=params(a,b,c,t);assert ok
 N=(c+1)*b+s;out=0
 for ell,h in product(range(a),range(N)):
  A=[int(i==ell) for i in range(a)];X=[int(i==h) for i in range(N)]
  U=P(a,b,c,t,A,X);assert U==desired(A,X,a,b,c),(a,b,c,t,ell,h);out+=len(U)
 return dict(a=a,b=b,c=c,t=t,T=T,chunks=k,Brent=out)

if __name__=='__main__':
 out=[]
 for a,b,c in product(range(1,5),range(1,5),range(2,7)):
  for t in range(1,2*(a+b)+10):
   if params(a,b,c,t)[-1]:out.append(check(a,b,c,t));break
 summary=dict(cases=len(out),checks=sum(v['Brent'] for v in out));print(summary)
 (Path(__file__).resolve().parent/'C-FMM-32-spaced-packing-audit.json').write_text(json.dumps(dict(summary=summary,results=out),indent=2)+'\n')
