"""Exact detection of transferred high charts that keep the original A/B clipping flags."""
import json,time,sys
from itertools import product
from collections import Counter
from sympy import Matrix
from flint import fmpq,fmpq_mat
from audit_D81_cross_group_exact_AB_flags import raw,C,J,D,E,T

P=E/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json';W=json.loads(P.read_text())
def F(M):return fmpq_mat([[fmpq(str(v))for v in x]for x in M.tolist()]) if M.rows and M.cols else fmpq_mat(M.rows,M.cols)
Z=[[F(x)for x in raw(i)]for i in range(len(T))];K=[]
for i,j in J['groups']:
    a,b,c=Z[i];d,e,f=Z[j];U=fmpq_mat([[b[i,k]for k in range(7)]+[e[i,k]for k in range(7)]for i in range(4)]);V=fmpq_mat([[c[i,k]for k in range(2)]for i in range(7)]+[[f[i,k]for k in range(2)]for i in range(7)])
    U0=U.transpose().rref();V0=V.rref();K.append((U0[0],U0[1],V0[0],V0[1]))
t0=time.time();Out=[];count=Counter();seen=set()
for z in W['results']:
    if not z['changes']:continue
    M=[];d0=[]
    for g,((L,R),r)in enumerate(zip(z['factorization'],z['new_ranks'],strict=True)):
        U,a,V,b=K[g];_,_,P0,Q0=range(4);LL=[];RR=[]
        for i in range(r):
            LL.extend([[fmpq(L[5*j+k][i])for j in range(4)]for k in range(5)])
            RR.extend([[fmpq(R[i][2*k+j])for j in range(2)]for k in range(5)])
        A=fmpq_mat([[U[i,j]for j in range(4)]for i in range(a)]+LL);B=fmpq_mat([[V[i,j]for j in range(2)]for i in range(b)]+RR);A,ra=A.rref();B,rb=B.rref()
        assert a<=ra and b<=rb
        d0.append((ra-a,rb-b));M.append([[[str(A[i,j])for j in range(4)]for i in range(ra)],[[str(B[i,j])for j in range(2)]for i in range(rb)]])
    sig=json.dumps(M,separators=(',',':'));O=sum(a+b for a,b in d0);count[O]+=1;seen.add(sig)
    Out.append(dict(basis=z['basis'],nominal=z['rank'],old=z['old'],new_ranks=z['new_ranks'],support_expansion=[(g,a,b)for g,(a,b)in enumerate(d0)if a or b],supports=M))
    if len(Out)%70==0:print(len(Out),len(seen),count,time.time()-t0,flush=True)
(D/'audit_D82_transfer_support_equivalence_result.json').write_text(json.dumps(dict(transferred=Out,distinct_AB_clipping_constraints=len(seen),dimension_increments=dict(count),seconds=time.time()-t0),separators=(',',':'))+'\n')
print(len(Out),len(seen),count,time.time()-t0,flush=True)
