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
F=plus(I2,sc(-1,P))
F1=kr(F,I2);F2=kr(I2,F)
lam=Q(-1);mu=Q(14,13)
U=plus(I,sc(lam-1,P2)); Ui=plus(I,sc(1/lam-1,P2))
V=plus(I,sc(mu-1,P1)); Vi=plus(I,sc(1/mu-1,P1))
R=plus(I,sc(lam-1,F2));Ri=plus(I,sc(1/lam-1,F2))
QG=plus(I,sc(mu-1,F1));QGi=plus(I,sc(1/mu-1,F1))
assert mm(U,Ui)==I and mm(V,Vi)==I and mm(R,Ri)==I and mm(QG,QGi)==I
S0=(Q(1),Q(1,2),Q(1,2),Q(1));SI0=(Q(4,3),-Q(2,3),-Q(2,3),Q(4,3))
S=kr(S0,S0);SI=kr(SI0,SI0)
def tr(M):return tuple(M[n*j+i] for i,j in product(range(n),repeat=2))
def ad(M):return mm(mm(SI,tr(M)),S)
assert ad(U)==Ui and ad(R)==Ri
def nrm(M):return sum(mm(ad(M),M)[i*n+i] for i in range(n))
def phi(T):return np.prod([nrm(M) for M in T])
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
    assert mm(A,Ui)==A and mm(A,Vi)==A and mm(Ri,C)==C and mm(QGi,C)==C
    W=plus(mm(mm(U,B0),R),mm(mm(V,B0),QG),sc(-1,B0))
    nt=(A,W,C)
    alone=mm(mm(V,B0),QG)
    assert nrm(alone)==(1+(mu**2-1)/4)**2*nrm(B0)
    rho=(1+(mu**2-1)/4)**2-Q(3,2)*(((mu+3)/4)**2-1)
    assert nrm(W)==rho*nrm(B0)
 elif x:nt=(mm(A,Ui),mm(mm(U,B0),R),mm(Ri,C))
 elif y:nt=(mm(A,Vi),mm(mm(V,B0),QG),mm(QGi,C))
 else:nt=(A,B0,C)
 assert all(any(M) for M in nt)
 weighted+=phi(nt)
 T.append(nt)
baseline=Q(40000,81)
w=Q(128,27)
# Independently evaluate the single local nonunitary gauge over exact Q.
v0=plus(I2,sc(mu-1,P));vi0=plus(I2,sc(1/mu-1,P))
q0=plus(I2,sc(mu-1,F));qi0=plus(I2,sc(1/mu-1,F))
def m2(A,B):return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2))
def n2(A):
 AA=m2(m2(S0,A),SI0)
 return sum(a*b for a,b in zip(A,AA))
seed=0
for A,BB,C in [tuple(flat(M)for M in row) for row in B]:
 seed+=n2(m2(A,vi0))*n2(m2(m2(v0,BB),q0))*n2(m2(qi0,C))
assert weighted==baseline+w*(seed-Q(200,9))-Q(3,2)*w*w*(((mu+3)/4)**2-1)
assert weighted<baseline
den,bound=calc_coeff(T)
G0=(Q(1),Q(1,2),Q(0),Q(13,15));Gi0=(Q(1),-Q(15,26),Q(0),Q(15,13))
G=kr(G0,G0);Gi=kr(Gi0,Gi0);assert mm(G,Gi)==I
TQ=[tuple(mm(mm(G,x),Gi) for x in t) for t in T]
fp=sum(np.prod([sum(w*w for w in y) for y in x]) for x in TQ)
assert fp<baseline
def sv(T,tag):
 f='4x4x4_m49_Q_D812B-'+tag+'.json.gz'
 raw=(json.dumps([[[str(v) for v in m]for m in x]for x in T],separators=(',',':'))+'\n').encode()
 with open(f,'wb') as h:
  with gzip.GzipFile(filename='',fileobj=h,mode='wb',mtime=0) as g:g.write(raw)
 return f,hashlib.sha256(raw).hexdigest()
rp=dict(terms=49,Brent_checks_rational_pullback=16**3,weighted_coefficient_int64_bound=bound,weighted_den=den,
        Phi_weighted=str(weighted),Phi_weighted_approx=float(weighted),Phi_weighted_drop=str(baseline-weighted),
        Phi_ordinary_rational=str(fp),Phi_ordinary_rational_approx=float(fp),
        weighted_archive=sv(T,'pullback'),ordinary_rational_archive=sv(TQ,'ordinary'))
Path('verify-D812B-real-rank49-double-reflection-descent.json').write_text(json.dumps(rp,indent=2)+'\n')
print(json.dumps(rp))
