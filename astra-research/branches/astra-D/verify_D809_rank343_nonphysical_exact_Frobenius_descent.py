#!/usr/bin/env python3
"""All 262,144 Brent coefficients + Frobenius sum, exact fixed rank343 rational chart."""
from scout_D808_all_power_Hessian_tensorization import B, X, Q, flat, product, lcm, json, np
from pathlib import Path
import gzip

n=8
def mm(A,B):return tuple(sum(A[i*n+k]*B[k*n+j] for k in range(n)) for i,j in product(range(n),repeat=2))
def kr(*T):
    out=[]
    for i,j in product(range(n),repeat=2):
        a,b,c=(2*(i>>2)+(j>>2),2*(i>>1&1)+(j>>1&1),2*(i&1)+(j&1))
        out.append(T[0][a]*T[1][b]*T[2][c])
    return tuple(out)
def sc(p,A):return tuple(p*a for a in A)
def plus(*T):return tuple(sum(R) for R in zip(*T))
I=tuple(map(int,[i==j for i,j in product(range(n),repeat=2)]))
I2=tuple(flat(X[0])); X2=tuple(flat(X[7])); Z2=tuple(flat(X[9]))
U=kr(I2,X2,Z2); V=kr(X2,I2,Z2); Z=kr(I2,I2,Z2)
F=kr(X2,I2,I2); G=kr(I2,X2,I2)
t=Q(1,3)
c=(1-3*t*t/4)/(1+3*t*t/4)
s=t/(1+3*t*t/4)
p=3*s*s
assert c*c+p==1 and p>0 and p<Q(1,2)
gU=plus(sc(c,I),sc(s,U)); gUi=plus(sc(c,I),sc(-s,U))
gV=plus(sc(c,I),sc(-s,V)); gVi=plus(sc(c,I),sc(s,V))
gZ=plus(sc(c,I),sc(s,Z)); gZi=plus(sc(c,I),sc(-s,Z))
GW=plus(mm(gZi,gU),mm(gZ,gV),sc(-1,I))
assert GW==plus(I,sc(p,plus(F,G,sc(-2,I))),sc(c*s,plus(U,sc(-1,V))))
S=(Q(1),Q(1,2),Q(1,2),Q(1));SI=(Q(4,3),-Q(2,3),-Q(2,3),Q(4,3))
SS=kr(S,S,S);SSI=kr(SI,SI,SI)
dot=lambda a,b:sum(c*d for c,d in zip(a,b))
def ns(A):return dot(A,mm(mm(SS,A),SSI))
def tr(A):return tuple(A[j*n+i] for i,j in product(range(n),repeat=2))
def psq(A):return mm(mm(mm(SSI,tr(A)),SS),A)
def Phi(A,B,C):return ns(A)*ns(B)*ns(C)
gramchecks=0
qB={}
qN={}
rr=Q(1)-p/2+p*p
terms=[]
cnt=[0]*4
picked={1,4}
for a,b,d in product(range(7),repeat=3):
    tra=tuple(kr(*(flat(B[t][k]) for t in (a,b,d))) for k in range(3))
    A,B0,C0=tra
    iss=(a in picked)+2*(b in picked)
    w=Phi(*tra);ct=w
    if iss==1:
        ff=(mm(A,gUi),mm(gU,B0),C0)
    elif iss==2:
        ff=(mm(A,gVi),mm(gV,B0),C0)
    elif iss==3:
        assert mm(A,gUi)==mm(A,gZi) and mm(A,gVi)==mm(A,gZ)
        ff=(A,mm(GW,B0),C0)
        assert psq(ff[1])==sc(rr,psq(B0))
        gramchecks+=1
        ct*=rr
    else:ff=tra
    f=Phi(*ff)
    assert f==ct,(a,b,d,w,f,ct,rr)
    cnt[iss]+=1
    qB[a,b,d]=w
    qN[a,b,d]=f
    terms.append(ff)
assert cnt==[175,70,70,28]
Bphi=sum(qB.values());Nphi=sum(qN.values())
assert Bphi==Q(8000000,729) and Bphi>Nphi
assert Bphi-Nphi==4*(Q(64,27)**2)*Q(200,9)*(p/2-p*p)
assert all(all(any(v) for v in x) for x in terms)
assert len({tuple(tuple(x) for x in q) for q in terms})==343

# Independent dense cleared-integer full tensor multiplication via safe int64.
# For these small denominators prove every entry has abs <= maxA*maxB*maxC*343.
den=[lcm(*(Q(v).denominator for T in terms for v in T[k])) for k in range(3)]
vt=[np.array([[int(v*den[k]) for v in T[k]] for T in terms],dtype='int64') for k in range(3)]
bound=343
for v in vt:bound*=int(np.abs(v).max())
assert bound < 2**63 and np.prod(np.array(den,dtype=object))<2**63
L=(vt[0][:,:,None]*vt[1][:,None,:]).reshape(343,4096)
ten=(L.T@vt[2]).reshape((64,64,64))
goal=np.zeros((64,64,64),dtype='int64')
di=den[0]*den[1]*den[2]
for a,b,c0 in product(range(8),repeat=3):goal[a*8+b,b*8+c0,c0*8+a]=di
assert np.array_equal(ten,goal)
raw=(json.dumps([[[str(v) for v in x] for x in r] for r in terms],separators=(',',':'))+'\n').encode()
import hashlib
fn='8x8x8_m343_Q_D809-exact-Frobenius-descent-factors.json.gz'
with open(fn,'wb') as of:
    with gzip.GzipFile(filename='',fileobj=of,mode='wb',mtime=0) as g:g.write(raw)
o=dict(matrix_dimensions=[8]*3,terms=343,weighted_B_Gram_identities=gramchecks,selected_labels=sorted(picked),cohort_counts=cnt,
       t=str(t),rotation_c=str(c),rotation_s=str(s),p=str(p),
       Phi_base=str(Bphi),Phi_result=str(Nphi),Phi_drop=str(Bphi-Nphi),relative_drop=str((Bphi-Nphi)/Bphi),
       approx_base=float(Bphi),approx_result=float(Nphi),
       coefficient_common_denominators=den,int64_bound=bound,Brent_coefficients_checked=64**3,Brent_bad=0,
       file=fn,uncompressed_sha256=hashlib.sha256(raw).hexdigest())
Path('verify-D809-rank343-exact-Frobenius-descent.json').write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(o))
