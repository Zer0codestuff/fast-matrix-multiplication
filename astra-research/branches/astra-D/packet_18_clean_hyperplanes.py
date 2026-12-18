"""Find an integral dual row in the original nine-dimensional rational pair space."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from fractions import Fraction as Q
import math,json,random
import numpy as np
from sympy import Matrix
from packet_18_new_pairspan_secant import P
from packet_18_new_pairspan_secant import smith,score,echelon,reduced,mod,matprimitive
from packet_18_saturated_segre_lifts import projective

def main():
    Z=P.ZZ;n,m=Z.shape[2],Z.shape[0]
    D=json.load(open('packet_18_original_pairspan_points_result.json'))['candidate_spaces'][0]['all_rankone_points']
    L=list(dict.fromkeys([matprimitive(Matrix(n,m,list(map(Q,p)))) for p in D]))
    R=[np.array([int(a) for a in v],dtype=np.int64) for v in L]
    K,F,C=smith(np.array(R).T.tolist())
    A=Matrix(F);_,pv=A.rref();pv=list(pv);I=A[:,pv].inv()
    coord=Matrix(R)[:,pv]*I;assert coord*A==Matrix(R)
    V=np.array(coord,dtype=np.int64);assert np.array_equal(V@np.array(F,dtype=np.int64),np.array(R))
    T=Matrix(Z.transpose(1,2,0).reshape(Z.shape[1],-1))
    T0=T[:,pv]*I;U=np.array(T0,dtype=np.int64);assert Matrix(U)*A==T
    r=len(K);assert r==9
    d0=[x for x in projective(r) if np.all((U@np.array(x)%3)==0)];print('directions',d0,'points',len(L),flush=True)
    s=np.array([p for p in product(range(-1,2),repeat=r-1)],dtype=np.int64)
    hist=Counter();digest=set();real=[];res=[]
    rng=random.Random(274)
    for seed in d0:
        ix=seed.index(1)
        s0=np.insert(s,ix,0,axis=1)
        q=np.array(seed,dtype=np.int64);q[q==2]=-1
        H=s0*3+q
        X=H@V.T
        for a,b in zip(H,X):
            supp=np.flatnonzero(b==0);z=len(supp)
            if z<8:continue
            R0=echelon(V[supp]%mod);hist[len(R0)]+=1
            if len(R0)!=8:continue
            h=tuple(int(x) for x in a)
            if h in digest:continue
            digest.add(h)
            w=U@a;assert np.all(w%3==0)
            w=w//3
            if not np.any(w):continue # outside factor absent, would give rank8
            g=math.gcd(*(int(x) for x in w))
            if not g:continue
            cands=[j for j,t in enumerate(b) if t and g%int(t)==0]
            print('qualified hyperplane',h,'support',len(supp),'opts',len(cands),flush=True)
            real.append(dict(normal=h,rankone_points_in_plane=supp.tolist(),clean_options=cands))
            if not cands:continue
            for z in range(60):
                basis=list(map(int,supp));R0={}
                if z:rng.shuffle(basis)
                j0=[]
                for t in basis:
                    y=reduced(V[t]%mod,R0);v=np.flatnonzero(y)
                    if len(v):
                        i=int(v[0]);R0[i]=y*pow(int(y[i]),-1,mod)%mod;j0.append(t)
                        if len(j0)==8:break
                for j1 in cands:
                    t=[*j0,j1];B0=Matrix(V[t]);M0=Matrix(U)*B0.inv()/3
                    vv=score([tuple(Q(x) for x in M0[:,i]) for i in range(r)])
                    if vv[-1]:continue
                    assert vv[0]<=8
                    o=dict(score=vv,normal=h,AC=[list(map(str,L[i])) for i in t],B=[[str(a) for a in M0[:,i]] for i in range(r)])
                    Path('packet_18_clean_hyperplanes_winner.json').write_text(json.dumps(o,indent=2)+'\n')
                    print('WIN',vv,flush=True)
                    return
    Path('packet_18_clean_hyperplanes_result.json').write_text(json.dumps(dict(dirs=d0,support_hist=dict(hist),real=real),indent=2)+'\n')
    print('out',hist,'rank8',len(real),flush=True)
if __name__=='__main__':main()
