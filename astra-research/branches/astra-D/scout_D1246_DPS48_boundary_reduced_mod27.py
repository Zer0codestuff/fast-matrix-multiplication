#!/usr/bin/env python3
"""Check second p-adic compatibility for reduced orbit-pair chart modulo 27."""
from itertools import combinations

from pathlib import Path
src=Path('scout_D1238_DPS48_boundary_reduced_mod3_lifts.py').read_text()
exec(src[:src.index(chr(10)+'Z=Counter()')])
HITS=json.loads(Path('scout-D1238-DPS48-boundary-reduced-mod3-lifts.json').read_text())
def linear(A,b=None):
 A=A.copy();nr,nc=A.shape
 if b is not None:A=np.c_[A,b]
 row=0;freecols=[]; piv=[]
 for col in range(nc):
    cand=np.where(A[row:,col]!=0)[0]
    if not len(cand):freecols.append(col);continue
    h=int(cand[0])+row;A[[h,row]]=A[[row,h]]
    A[row]=(A[row]*A[row,col])%3
    x=A[:,col].copy();x[row]=0;A=(A-x[:,None]*A[row])%3
    piv.append(col);row+=1
 if b is not None and any(A[row:,-1]):return None
 d=len(freecols);K=np.zeros((nc,d),np.int64)
 for j,col in enumerate(freecols):K[col,j]=1
 K[piv,:]=-A[:row,freecols]%3
 if b is None:return K
 B=np.zeros(nc,np.int64);B[piv]=A[:row,-1]
 return B,K
Z=[]
seen=Counter()
for h in HITS:
 i=h['key'][0];seen[i]+=1
 if seen[i]>5:continue
 P=h['pivots'];X=np.array(h['coords'],np.int64)
 t=np.array([v.numerator*pow(v.denominator,-1,27)%27 for v in targets[i]])
 y=fmod(X,t,P,27);assert not any(y%3)
 J=[]
 for a in range(32):
    XL=X.copy();XL[a]+=9;v=fmod(XL,t,P,27)
    J.append(((v-y)%27)//9)
 M=np.stack(J,axis=1)
 ans=linear(M,-(y//3)%3);assert ans is not None
 particular,K=ans;L0=linear(M.T)
 X1=(X+3*particular)%27
 N=K.shape[1];assert N==10
 def obstruction(w):
    # All rows initially vanish modulo9 when w is a linear combination of kernel columns.
    pulse=fmod((X1+3*w)%27,t,P,27);assert not any(pulse%9)
    return ((pulse//9)@L0)%3
 b0=obstruction(np.zeros(32,np.int64))
 plus=[obstruction(K[:,j])for j in range(N)]
 lin=[]
 # Use integer representatives for affine lifting, without p-adic carry stripping.
 for j in range(N):lin.append(-(plus[j]-obstruction(2*K[:,j]))%3)
 quad=[(plus[j]-b0-lin[j])%3 for j in range(N)]
 pair=[]
 for j,k in combinations(range(N),2):
    pair.append((j,k,(obstruction(K[:,j]+K[:,k])-plus[j]-plus[k]+b0)%3))
 for z0 in range(17):
    vv=np.array([(z0*83//(3**j))%3 for j in range(N)],np.int64)
    cand=(b0+vv@np.array(lin)+(vv*vv)@np.array(quad))%3
    for j,k,x in pair:cand=(cand+vv[j]*vv[k]*x)%3
    assert np.array_equal(cand,obstruction(K@vv))
 P0=np.array(list(product(range(3),repeat=N)),np.int64)
 n0=len(P0)
 for j in range(L0.shape[1]):
    S=(b0[j]+P0@np.array(lin)[:,j]+(P0*P0)@np.array(quad)[:,j])%3
    for b,c,w in pair:
       if w[j]:S=(S+P0[:,b]*P0[:,c]*w[j])%3
    P0=P0[S==0]
    if not len(P0):break
 print(i,seen[i],n0,len(P0),flush=True)
 for z in P0[:8]:
    D1=(X1+3*K@z)%27
    v=fmod(D1,t,P,27);assert not any(v%9)
    vv,_=linear(M,-(v//9)%3)
    D2=(D1+9*vv)%27
    assert not any(fmod(D2,t,P,27))
    Z.append(dict(key=h['key'],pivots=P,coords=list(map(int,D2)),from_mod3=list(map(int,X)),number_of_first_lifts=len(P0)))
p=Path('scout-D1246-DPS48-boundary-reduced-mod27.json')
s=json.dumps(Z,indent=2)+'\n';p.write_text(s);print(sha256(s.encode()).hexdigest(),'solutions',len(Z),flush=True)
