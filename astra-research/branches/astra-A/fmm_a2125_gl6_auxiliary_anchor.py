#!/usr/bin/env python3
'''Two independent GL6 isotopies on auxiliary input only. Heuristic anchor search.'''
from pathlib import Path
from itertools import product
from collections import Counter
import argparse,json,random,time
from fmm_a1984_KauersWood_667_restriction import data,verify,transpose
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2124_width8_two_bank_parent import vbits
from fmm_a2104_quad_five_singleton_exact import rank


def rank1(x):
    z=[x>>(6*i)&63 for i in range(6)];t=set(z)-{0}
    if len(t)!=1:return None
    u=t.pop();return sum((a!=0)<<i for i,a in enumerate(z)),u

def smask(z):
    v=[0]
    for i in z:v += [x^i for x in v]
    return v

def image(x,s,t):return x^(s if (x&t).bit_count()%2 else 0)

def gl(rng):
    S=[]
    while len(S)<6:
        x=rng.randrange(1,64)
        if rank(S+[x])>len(S):S.append(x)
    return S

def lift_int(column):
    M=[[column[j]>>i&1 for j in range(6)]for i in range(6)];ops=[]
    for i in range(6):
        k=next(k for k in range(i,6)if M[k][i]);
        if k!=i:M[i],M[k]=M[k],M[i];ops.append((0,i,k))
        for k in range(6):
            if k!=i and M[k][i]:M[k]=[x^y for x,y in zip(M[k],M[i])];ops.append((1,i,k))
    I=[[int(i==j)for j in range(6)]for i in range(6)];V=[r.copy()for r in I];W=[r.copy()for r in I]
    for t,i,k in ops[::-1]:
        if t==0:V[i],V[k]=V[k],V[i];W=[r[:i]+[r[k]]+r[i+1:k]+[r[i]]+r[k+1:] if i<k else r for r in W]
        else:
            sign=min((-1,1),key=lambda sign:sum(abs(x+sign*y)for x,y in zip(V[k],V[i])))
            V[k]=[x+sign*y for x,y in zip(V[k],V[i])]
            for j in range(6):W[j][i]-=sign*W[j][k]
    assert all(vbits([V[i][j]for i in range(6)])==column[j]for j in range(6))
    assert all(sum(V[i][r]*W[r][j]for r in range(6))==int(i==j)for i,j in product(range(6),repeat=2))
    return V,W

def conjugate(T,row,col):
    S,Si=lift_int(row);Q,Qi=lift_int(col);O=[]
    # A factors transform by S A Q^T; opposite gauges use inverses.
    for A,B,W in T:
        T0=[[sum(S[i][k]*A[6*k+j]for k in range(6))for j in range(6)]for i in range(6)]
        U=[sum(T0[i][k]*Q[j][k]for k in range(6))for i,j in product(range(6),repeat=2)]
        V=[sum(Qi[k][i]*B[2*k+j]for k in range(6))for i,j in product(range(6),range(2))]
        Z=[sum(Si[k][j]*W[6*i+k]for k in range(6))for i,j in product(range(2),range(6))]
        O.append((U,V,Z))
    return O

def walk(E,H,rng,deadline,limit=900):
    E=[(x,y,w)for (x,y),w in E.items()];B=[{y for u,y in H if u==x}for x in range(64)]
    allm=[(s,t)for s,t in product(range(1,64),repeat=2)if (s&t).bit_count()%2==0]
    def score(V):return sum(w for x,y,w in V if y in B[x])
    best=-1;ans=None;A=list(E)
    for i in range(limit):
        if time.monotonic()>deadline:break
        if i%20==0 or ans is None:r,c=(gl(rng)for j in range(2))
        else:
            r,c=[list(t)for t in ans]
            for j in range(2 if i%3 else 4):
                s,t=allm[rng.randrange(len(allm))];a=r if j%2 else c
                a[:]=[image(x,s,t)for x in a]
        R,C=smask(r),smask(c);V=[(R[x],C[y],w)for x,y,w in E];n=score(V)
        for k in range(12):
            d=-999;pick=None
            for s,t in rng.sample(allm, min(200,len(allm))):
                for h in range(2):
                    x0=sum(w for x,y,w in V if (image(y,s,t) if h else y) in B[x if h else image(x,s,t)])
                    if x0>=d and (x0>d or rng.randrange(3)==0):d=x0;pick=h,s,t
            if d<n or d==n and k>=5:break
            h,s,t=pick;q=r if h==0 else c;q[:]=[image(x,s,t)for x in q];n=d
            V=[(x,image(y,s,t),w)if h else (image(x,s,t),y,w)for x,y,w in V]
        if n>best:best=n;ans=(r.copy(),c.copy());print('anchor rank-one overlap',n,'restart',i,flush=True)
    return best,ans

def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=75);p.add_argument('--seeds',type=int,default=2);Q=p.parse_args();rng=random.Random(2125)
    src='FMM-A2124-Lille-KauersMoosbauer-266-56-LRP.bz2';F,o,sha=data(src,(2,6,6));G=[(B,transpose(C,2,6),A)for A,B,C in F];EE=Counter(v for A,D,W in G if (v:=rank1(vbits(A))))
    print('aux rank1',sum(EE.values()),'unique',len(EE),flush=True);O=[]
    for i,(p,U) in zip(range(Q.seeds),load()):
        U=[[[int(x.get(k,0))for k in range(36)]for x in t]for t in U]
        B={vbits(A)for A,D,W in U}; H={z for x in B if (z:=rank1(x))};w,M=walk(EE,H,rng,time.monotonic()+Q.seconds)
        AA=conjugate(G,*M);assert verify([(U,V,transpose(W,2,6))for U,V,W in AA],(6,6,2))==0
        R=[[a,[b[6*x+y]if y<6 else 0 for x,y in product(range(6),range(8))],w+[0]*12]for a,b,w in U]+[[a,[b[2*x+y-6]if y>=6 else 0 for x,y in product(range(6),range(8))],[0]*36+w]for a,b,w in AA]
        assert verify([(a,b,transpose(w,8,6))for a,b,w in R],(6,6,8))==0
        name=f'FMM-A2125-668-r209-GL-anchors{i}.txt'
        with Path(name).open('x')as file:
            file.write('6 6 8 209\n')
            for h in range(3):file.write(' '.join(str(x)for t in R for x in t[h])+'\n')
        z=dict(source=p,path=name,rank1_anchors=w,anchors=sum(vbits(A)in B for A,D,W in AA),maxabs=max(abs(x)for t in R for v in t for x in v),maps=M)
        O.append(z);print('full anchor verified',z,flush=True)
    Path('FMM-A2125-GL-auxiliary-anchors-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
