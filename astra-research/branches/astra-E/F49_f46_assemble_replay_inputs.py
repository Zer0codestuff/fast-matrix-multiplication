"""Independent original-source reader and block scatter inputs for checking every F46 archive row."""
from pathlib import Path
from itertools import product
import sys,json
from sympy import Matrix
p=Path(__file__).parent;D=p.parent/'astra-D';sys.path.insert(0,str(D))
from audit_E_F03_common_factor import extract
J=json.loads((p/'F40-CROSS-GROUP-CHANNEL-46x92x82-f3770-add1.json').read_text());Z=min(J['results'],key=lambda t:t['rank']);R=json.loads((p/'46x86x57_m97233_Q_F46-tenfold-cross-group-channel-certificate.json').read_text());A,h=extract(J['source'],(2,4,7));P=[Matrix(x)for x in (*J['axes'],Z['gauge'])];I=list(g.inv()for g in P);q=(2,4,7);r=5
print(' '.join(map(str,(23,21,22,1,10,23))))
for m,mid in enumerate(R['groups']):
   i,j=mid['group'];assert [i,j]==J['groups'][m];aa=[];bb=[];cc=[]
   for s in (i,j):
      B=[Matrix(q[k],q[(k+1)%3],lambda a,b:A[s][k].get((a,b),0))for k in range(3)];w=next(n for n in B[0]if n);t=I[0]*B[0]*P[1]/w
      aa.append(t);bb.append(I[1]*B[1]*P[2]);cc.append(w*I[2]*B[2]*P[0])
   assert aa[0]==aa[1];L,H=Z['factorization'][m];k=mid['high_rank'];RR=[]
   for t in range(k):
      M=I[1]*Matrix(4,r,lambda i,j:L[i*r+j][t]);N=Matrix(r,2,lambda i,j:H[t][2*i+j])*P[0];RR.extend([M,N])
   f=p.parents[2]/mid['source'];assert f.exists();print(f,*mid['shape'],mid['count'],k)
   S=[aa[0],bb[0],cc[0],bb[1],cc[1],*RR];assert all(x.q==1 for U in S for x in U);print(' '.join(str(x)for U in S for x in U))
