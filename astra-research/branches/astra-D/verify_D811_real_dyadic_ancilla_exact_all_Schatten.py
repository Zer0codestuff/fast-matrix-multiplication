#!/usr/bin/env python3
"""Simplified optimal dyadic weighted Strassen cube and rationally matched ordinary dyadic tape."""
from scout_D808_all_power_Hessian_tensorization import B, X, Q, flat, product, lcm, json, np
from pathlib import Path
import gzip,hashlib
n=8
def mm(A,B):return tuple(sum(A[i*n+k]*B[k*n+j] for k in range(n)) for i,j in product(range(n),repeat=2))
def kr(*T):
 return tuple(T[0][2*(i>>2)+(j>>2)]*T[1][2*(i>>1&1)+(j>>1&1)]*T[2][2*(i&1)+(j&1)] for i,j in product(range(n),repeat=2))
def sc(p,A):return tuple(p*a for a in A)
def plus(*T):return tuple(sum(R) for R in zip(*T))
I2=tuple(flat(X[0])); X2=tuple(flat(X[7])); Z2=tuple(flat(X[9]))
I=kr(I2,I2,I2)
P=sc(Q(1,2),plus(I2,sc(-1,X2)))
R=sc(Q(1,2),plus(I2,Z2))
Ri=sc(Q(1,2),plus(I2,sc(-1,Z2)))
U=plus(I,kr(I2,P,plus(R,sc(-1,I2)))); Ui=plus(I,kr(I2,P,plus(Ri,sc(-1,I2))))
V=plus(I,kr(P,I2,plus(Ri,sc(-1,I2)))); Vi=plus(I,kr(P,I2,plus(R,sc(-1,I2))))
assert mm(U,Ui)==I and mm(V,Vi)==I
S0=(Q(1),Q(1,2),Q(1,2),Q(1));SI0=(Q(4,3),-Q(2,3),-Q(2,3),Q(4,3))
S=kr(S0,S0,S0);SI=kr(SI0,SI0,SI0)
def tr(M):return tuple(M[n*j+i] for i,j in product(range(n),repeat=2))
def ad(M):return mm(mm(SI,tr(M)),S)
assert ad(U)==Ui and ad(V)==Vi
def phi(T):return np.prod([sum(M[n*i+j]*adM[n*j+i] for i,j in product(range(n),repeat=2)) for M in T for adM in [ad(M)]])
def calc_coeff(T):
 den=[lcm(*(Q(v).denominator for T0 in T for v in T0[k])) for k in range(3)]
 vt=[np.array([[int(v*den[k]) for v in T0[k]] for T0 in T],dtype='int64') for k in range(3)]
 bound=len(T)
 for f in vt:bound*=int(np.abs(f).max())
 assert bound<2**63 and np.prod(np.array(den,dtype=object))<2**63
 L=(vt[0][:,:,None]*vt[1][:,None,:]).reshape(len(T),4096)
 ten=(L.T@vt[2]).reshape((64,64,64))
 G=np.zeros((64,64,64),dtype='int64')
 di=den[0]*den[1]*den[2]
 for a,b,c in product(range(8),repeat=3):G[a*8+b,b*8+c,c*8+a]=di
 assert np.array_equal(ten,G)
 return den,bound
T=[]
weighted=0
for i,j,k in product(range(7),repeat=3):
    A,B0,C=(kr(*(flat(B[t][z]) for t in (i,j,k))) for z in range(3))
    p=phi((A,B0,C))
    x,y=i in {1,4},j in {1,4}
    if x and y:
        assert mm(A,Ui)==A and mm(A,Vi)==A
        W=mm(plus(U,V,sc(-1,I)),B0)
        assert mm(ad(W),W)==sc(Q(15,16),mm(ad(B0),B0))
        nt=(A,W,C)
        p*=Q(15,16)
    elif x:nt=(mm(A,Ui),mm(U,B0),C)
    elif y:nt=(mm(A,Vi),mm(V,B0),C)
    else:nt=(A,B0,C)
    v=phi(nt); assert v==p
    weighted+=v
    T.append(nt)
assert weighted==Q(8000000,729)-4*(Q(64,27)**2)*Q(200,9)/16
weighted_den,weighted_bound=calc_coeff(T)
assert all(4%d==0 for d in weighted_den)
# Dyadic determinant-one common similarity with orthogonality metric close to S.
# det(P_balanced)^(−1/2) P_balanced has p00=(2/sqrt(3))^(1/2),
# p01=p00/2, p11=1/p00. A short exact dyadic shear word approximates it.
def m2(A,B):return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2))
def up(x):return Q(1),x,Q(0),Q(1)
def lo(x):return Q(1),Q(0),x,Q(1)
from functools import reduce
# Three shears approximate the nonzero diagonal scaling with rounded lower tails.
# U(a)L(b)U(c)L(d) gives diag entries α,1/α when c=−a/α,d=−α b, α=1+ab.
abcde=[up(Q(1,8)),lo(Q(5,8)),up(-Q(59,512)),lo(-Q(345,512)),up(Q(1,2))]
qG=reduce(m2,abcde)
det=qG[0]*qG[3]-qG[1]*qG[2]; assert det==1
qGi=qG[3],-qG[1],-qG[2],qG[0]
G=kr(qG,qG,qG);Gi=kr(qGi,qGi,qGi)
P2=[tuple(mm(mm(G,x),Gi) for x in t) for t in T]
fp=sum(np.prod([sum(w*w for w in y) for y in x]) for x in P2)
assert fp<Q(8000000,729)
assert all((Q(w).denominator & (Q(w).denominator-1))==0 for x in P2 for y in x for w in y)
def sv(T,tag):
 f='8x8x8_m343_dyadic_D811-'+tag+'.json.gz'
 raw=(json.dumps([[[str(v) for v in m]for m in x]for x in T],separators=(',',':'))+'\n').encode()
 with open(f,'wb') as h:
  with gzip.GzipFile(filename='',fileobj=h,mode='wb',mtime=0) as g:g.write(raw)
 return f,hashlib.sha256(raw).hexdigest()
rp=dict(terms=343,Brent_checks_dyadic_pullback=64**3,weighted_coefficient_int64_bound=weighted_bound,weighted_den=weighted_den,
        gram_ratio='15/16',Phi_weighted=str(weighted),Phi_weighted_approx=float(weighted),
        Phi_ordinary_dyadic=str(fp),Phi_ordinary_dyadic_approx=float(fp),
        weighted_archive=sv(T,'pullback'),ordinary_dyadic_archive=sv(P2,'ordinary'),
        ordinary_certified_exact_via_cyclic_similarity=[str(x) for x in qG])
Path('verify-D811-real-dyadic-ancilla-exact-all-Schatten.json').write_text(json.dumps(rp,indent=2)+'\n')
print(json.dumps(rp))
