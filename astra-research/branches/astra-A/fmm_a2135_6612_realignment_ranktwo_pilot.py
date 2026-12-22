#!/usr/bin/env python3
'''Entire rank-one P,Q nilpotent-union masks on specified aligned 6612 splits.'''
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import argparse,json,time,random
from fmm_a1984_KauersWood_667_restriction import data
from fmm_a2045_KW_double_kernel_668 import enc,opt
from fmm_a2125_gl6_auxiliary_anchor import rank1
from fmm_a2027_KW_nonuniform_sections import dyad,tensor
from fmm_a2122_668_flag_soft_projection import write


def matrix_bank(V,J):return sum(((V[12*i+j]&1)<<(6*i+k))for i in range(6)for k,j in enumerate(J))

def rowcomb(t):
    z=[0]
    for i in range(6):z.extend(x^(t>>(6*i)&63)for x in z[:])
    return z

def mm1(x,y,z):
    p=0
    for i in range(6):
        if x>>i&1:p^=(z>>(6*i))&63
    return dyad(y,p)


def zero_masks(Q):
    L=[[0]*64 for z in range(64)]
    base=0
    for k,(A,B)in enumerate(Q):
        v0=1<<k
        if not A:
            base|=v0
            for u,p in enumerate(rowcomb(B)):
                if u and p==0:L[0][u]|=v0
        else:
            z=rank1(A)
            if z is None:continue
            v,w=z
            for u,p in enumerate(rowcomb(B)):
                if u and p==w:L[v][u]|=v0
    O={(base,True):[(0,0)]}
    for v,u in product(range(1,64),repeat=2):
        m=L[v][u]|L[0][u];q=(m,(u&v).bit_count()%2==0)
        O.setdefault(q,[]).append((v,u))
    return O


def project(F,U,V):
    a,b=U;c,d=V;assert not a or not c or (a&b).bit_count()%2==0 or (c&d).bit_count()%2==0
    R=[]
    for A,B0,B1,C0,C1 in F:
        u=A;z=0
        if a and c:
            nextrow=0
            for i in range(6):
                if a>>i&1:nextrow^=(A>>(6*i))&63
            if (nextrow&c).bit_count()%2:u^=dyad(b,d)
        v=B0^mm1(d,c,B1);w=C0^mm1(b,a,C1)
        if u and v and w:R.append([u,v,w])
    return R

def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q=p.parse_args();u=time.monotonic();rng=random.Random(2135)
    src='FMM-A2135-Lille-6612-280-LRP.bz2';F,orient,sha=data(src,(6,6,12));assert len(F)==280
    target={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
    # Align the split in both 2x2 outer column blocks. The last three
    # choices interleave different three-column cuts on the two blocks.
    G=[]
    for I in combinations(range(6),3):
        J=I+tuple(6+i for i in I); K=tuple(i for i in range(12)if i not in J);G.append((J,K))
    for I,J in zip([(0,1,2),(0,2,4),(1,3,5)],[(3,4,5),(1,3,5),(0,2,4)]):
        v=I+tuple(i+6 for i in J);G.append((v,tuple(i for i in range(12)if i not in v)))
    best=999;best_raw=999;R=[]
    for j,(J,K) in enumerate(G):
        if time.monotonic()-u>Q.seconds:break
        V=[(enc(a),matrix_bank(b,J),matrix_bank(b,K),matrix_bank(c,J),matrix_bank(c,K))for a,b,c in F]
        X=zero_masks([(b0,b1)for a,b0,b1,c0,c1 in V]);Y=zero_masks([(c0,c1)for a,b0,b1,c0,c1 in V]);base=len(project(V,(0,0),(0,0)))
        raw=[];b0=999
        for x,y in product(X,Y):
            if not (x[1] or y[1]):continue
            d=len(F)-(x[0]|y[0]).bit_count();b0=min(d,b0);raw.append((d,x,y))
        raw.sort(key=lambda t:t[0]);print('split',j,'baseline',base,'raw exact mask optimum',b0,'classes',len(X),len(Y),flush=True)
        if b0>190:continue
        traces=[]
        for r,x,y in raw[:min(12,len(raw))]:
            if r>min(b0+2,best_raw+4):continue
            best_raw=min(best_raw,r)
            samples=[(Y[y][0],X[x][0])]
            for k in range(1,3):samples.append((rng.choice(Y[y]),rng.choice(X[x])))
            for a,b in dict.fromkeys(samples):
                T=project(V,a,b);assert len(T)==r and tensor(T,6,6,6)==target
                for h in range(3):
                    T0,R0=opt([list(t)for t in T],h)
                    if T0 is not None and len(T0)<len(T):T=T0
                nn=len(T);z=dict(raw=r,P=a,Qtrans=b,after=nn);traces.append(z)
                if nn<best:
                    best=nn;print('verified',best,z,flush=True);write(T,best,f'FMM-A2135-6612-{Q.tag}-r{nn}-verified-F2.txt')
        R.append(dict(J=J,K=K,max_raw=b0,baseline=base,classes=(len(X),len(Y)),verified=traces))
    print('6612 pilot best',best,'splits total collected',len(R),flush=True);Path(f'FMM-A2135-6612-{Q.tag}-ranktwo-result.json').write_text(json.dumps(dict(source=src,sha=sha,best=best,results=R),indent=2)+'\n')
if __name__=='__main__':main()
