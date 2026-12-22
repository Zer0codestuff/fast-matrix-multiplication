#!/usr/bin/env python3
"""Exact real rational 4x4/49 all finite Schatten-power descent: Frobenius replay."""
from scout_D808_all_power_Hessian_tensorization import B, X, Q, flat, product, lcm, json, np
from pathlib import Path
import gzip,hashlib
n=4
def mm(A,B):return tuple(sum(A[i*n+k]*B[k*n+j] for k in range(n)) for i,j in product(range(n),repeat=2))
def kr(A,B):return tuple(A[2*(i>>1)+(j>>1)]*B[2*(i&1)+(j&1)] for i,j in product(range(n),repeat=2))
def sc(p,A):return tuple(p*a for a in A)
def plus(*T):return tuple(sum(R) for R in zip(*T))
I2=tuple(flat(X[0])); X2=tuple(flat(X[7])); I=kr(I2,I2)
P=sc(Q(1,2),plus(I2,sc(-1,X2)))
P1=kr(P,I2);P2=kr(I2,P)
lam=Q(-1);mu=Q(33,32)
U=plus(I,sc(lam-1,P2)); Ui=plus(I,sc(1/lam-1,P2))
V=plus(I,sc(mu-1,P1)); Vi=plus(I,sc(1/mu-1,P1))
assert mm(U,Ui)==I and mm(V,Vi)==I
S0=(Q(1),Q(1,2),Q(1,2),Q(1));SI0=(Q(4,3),-Q(2,3),-Q(2,3),Q(4,3))
S=kr(S0,S0);SI=kr(SI0,SI0)
def tr(M):return tuple(M[n*j+i] for i,j in product(range(n),repeat=2))
def ad(M):return mm(mm(SI,tr(M)),S)
assert ad(U)==Ui
def phi(T):return np.prod([sum(M[n*i+j]*adM[n*j+i] for i,j in product(range(n),repeat=2)) for M in T for adM in [ad(M)]])
def calc_coeff(T):
 den=[lcm(*(Q(v).denominator for T0 in T for v in T0[k])) for k in range(3)]
 vt=[np.array([[int(v*den[k]) for v in T0[k]] for T0 in T],dtype='int64') for k in range(3)]
 bound=len(T)
 for f in vt:bound*=int(np.abs(f).max())
 assert bound<2**63 and np.prod(np.array(den,dtype=object))<2**63
 L=(vt[0][:,:,None]*vt[1][:,None,:]).reshape(len(T),256)
 ten=(L.T@vt[2]).reshape((16,16,16))
 G=np.zeros((16,16,16),dtype='int64')
 di=den[0]*den[1]*den[2]
 for a,b,c in product(range(4),repeat=3):G[a*4+b,b*4+c,c*4+a]=di
 assert np.array_equal(ten,G)
 return den,bound
T=[]
weighted=0
for i,j in product(range(7),repeat=2):
 A,B0,C=(kr(flat(B[i][z]),flat(B[j][z])) for z in range(3))
 x,y=i in {1,4},j in {1,4}
 if x and y:
    assert mm(A,Ui)==A and mm(A,Vi)==A
    W=mm(plus(U,V,sc(-1,I)),B0)
    assert mm(ad(W),W)==sc(1+((mu-1)*mu)/4,mm(ad(B0),B0))
    nt=(A,W,C)
    alone=mm(V,B0)
    assert mm(ad(alone),alone)==sc(1+(mu**2-1)/4,mm(ad(B0),B0))
 elif x:nt=(mm(A,Ui),mm(U,B0),C)
 elif y:nt=(mm(A,Vi),mm(V,B0),C)
 else:nt=(A,B0,C)
 assert all(any(M) for M in nt)
 weighted+=phi(nt)
 T.append(nt)
baseline=Q(40000,81)
w=Q(128,27)
kk=Q(14,3)
assert weighted==baseline+w*kk*(mu-1/mu)**2-w*w*(mu-1)/4
assert weighted<baseline
den,bound=calc_coeff(T)
G0=(Q(1),Q(1,2),Q(0),Q(13,15));Gi0=(Q(1),-Q(15,26),Q(0),Q(15,13))
G=kr(G0,G0);Gi=kr(Gi0,Gi0);assert mm(G,Gi)==I
TQ=[tuple(mm(mm(G,x),Gi) for x in t) for t in T]
fp=sum(np.prod([sum(w*w for w in y) for y in x]) for x in TQ)
assert fp<baseline
def sv(T,tag):
 f='4x4x4_m49_Q_D812-'+tag+'.json.gz'
 raw=(json.dumps([[[str(v) for v in m]for m in x]for x in T],separators=(',',':'))+'\n').encode()
 with open(f,'wb') as h:
  with gzip.GzipFile(filename='',fileobj=h,mode='wb',mtime=0) as g:g.write(raw)
 return f,hashlib.sha256(raw).hexdigest()
rp=dict(terms=49,Brent_checks_rational_pullback=16**3,weighted_coefficient_int64_bound=bound,weighted_den=den,
        Phi_weighted=str(weighted),Phi_weighted_approx=float(weighted),Phi_weighted_drop=str(baseline-weighted),
        Phi_ordinary_rational=str(fp),Phi_ordinary_rational_approx=float(fp),
        weighted_archive=sv(T,'pullback'),ordinary_rational_archive=sv(TQ,'ordinary'))
Path('verify-D812-real-rank49-reflection-descent.json').write_text(json.dumps(rp,indent=2)+'\n')
print(json.dumps(rp))
