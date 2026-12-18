"""Reclaim public Mid coefficients, and independently audit remaining seam errors."""
from itertools import product
from pathlib import Path
import json
from balanced_triangular_audit import blk,desired,coeff,polmul

def audit(a,b,c,t):
 s=a+b-1;Y=blk(a,b,c,t);err0=err1=total=tail=prefix=seam=0;slots=set();
 for ell,h in product(range(a),range(s)):
  A=[int(i==ell) for i in range(a)];X=[0]*((c+1)*b+s);X[(c+1)*b+h]=1;U=Y(A,X);T=desired(A,X,a,b,c)
  for j,i in product(range(c+1),range(s)):
   P=i+j*t;l=P-b;pre=U[j*s+i]-T[j*s+i];
   assert pre==int(l==ell+h)*(int(P<s and h>=j*t)-int(P>=s and h<j*t));err0+=bool(pre)
   output=pre+int(s<=P<c*t and l<j*t and l==ell+h)
   if output:
    if P<s:assert h<a-1;prefix+=1
    elif P>=c*t:assert h>=b;tail+=1
    else:assert j*t-(a-1)<=h<j*t and i>=b;seam+=1
    err1+=1;slots.add(j)
   total+=1
 return dict(a=a,b=b,c=c,t=t,total=total,error_before=err0,error_after=err1,prefix=prefix,tail=tail,seam=seam,slots=sorted(slots))

if __name__=='__main__':
 out=[audit(a,b,c,t) for a in range(1,5) for b in range(1,5) for c in range(1,6) for t in range((a+2*b-2)//c+1,(a+2*b-2)//c+3)]
 summary={k:sum(r[k] for r in out) for k in ('total','error_before','error_after','prefix','tail','seam')};print(summary)
 (Path(__file__).resolve().parent/'C-FMM-32-seam-correction-audit.json').write_text(json.dumps(dict(summary=summary,results=out),indent=2)+'\n')
