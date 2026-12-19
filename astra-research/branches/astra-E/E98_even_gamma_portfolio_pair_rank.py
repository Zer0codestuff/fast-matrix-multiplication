"""Uniform-in-anchor one-mode rank certificate for even gamma specializations."""
from pathlib import Path
from collections import defaultdict
from functools import lru_cache as memo
from fractions import Fraction as F
from itertools import product
from time import perf_counter
from math import prod
import numpy as np
from flint import nmod_mat
import sys,json
from E44_even_formal_gamma_witness import data
from five_cut_transport import construct
BASE=Path(__file__).parent
P=65521;MASK=(1<<64)-1
def run(d,only):
    n=2*d;U,L,R=data(n);T=[]
    @memo(60000)
    def conv(V,den):
        c=pow(den,-1,P)
        W=defaultdict(int)
        for i,x in V:
            if i>=0:W[i]+=x*c
        return tuple(sorted((i,x%P)for i,x in W.items()if x%P))
    def ga(i,j):
        X=L.signed_entry
        return (X(0,i,i)+X(1,i,j)+X(2,j,i)+X(3,j,j))/3
    D0=ga(0,1)
    profiles=[(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(2,3)]
    def norm(t,V,b):
        if t=='cube':V=min(V[i:]+V[:i]for i in range(3))
        return t,V,b
    def coeff(A):
        return A.numerators.get(-1,0)*pow(A.denominator,-1,P)%P
    H0=next(i for i,((t,V,b),W) in enumerate(R)if t=='center' and coeff(W[0]))
    def scout(target):
        B=ga(*target)-D0
        X=tuple(sorted((i,int(x)*pow(B.denominator,-1,P)%P)for i,x in B.numerators.items()))
        A=[];tags=[];der=[];drop=[];killA=[]
        for i,((t,V,b),F0) in enumerate(R):
           G=[]
           for j in (1,2):
              H=F0[j];W=tuple(sorted(H.numerators.items()));z=coeff(H)
              Y=dict(conv(W,H.denominator));s0=(2-d if V[j]==d else 1)if t=='cube'else 1
              if j==2 and z:
                 for k,w in X:Y[k]=(Y.get(k,0)+z*w)%P
              s1=pow(s0%P,-1,P);T1=tuple(sorted((i,w*s1%P)for i,w in Y.items()if w%P))
              if not T1:break
              G.append(T1)
           if len(G)<2:drop.append((t,V,b));continue
           tags.append((t,V,b));A.append(tuple(G))
           s0=(2-d if V[0]==d else 1)if t=='cube'else 1
           der.append(coeff(F0[0])*pow(s0%P,-1,P)%P)
           if t=='edge' and b in (4,11):killA.append(len(tags)-1);assert der[-1]
           if i==H0:pivot=len(tags)-1
        assert der[pivot] and len(drop)==4
        keep0=sorted({0,1,*target}); allf=[*keep0,d];remain=[i for i in range(d)if i not in keep0];nf=len(allf)
        LL={norm(t,V,b):i for i,(t,V,b)in enumerate(tags)}
        assert len(LL)==len(tags)
        for M in (remain[1::-1]+remain[2:],remain[1:]+remain[:1]):
            g=dict(zip(remain,M))
            def cp(i):return i//d*d+g.get(i%d,i%d)
            def perm(i):return cp(i//n)*n+cp(i%n)
            for i,(t,V,b)in enumerate(tags):
                j=LL[norm(t,tuple(g.get(l,l)for l in V),b)]
                assert der[i]==der[j]
                assert all(tuple(sorted((perm0,c)for k,c in ae for perm0 in [perm(k)]))==be for ae,be in zip(A[i],A[j]))
        def group(marks,j0):
            K=allf+remain;F1={q:i for i,q in enumerate(K)}
            x=nf+marks
            def collapse(V):
                s={}
                return tuple(a if a<x else s.setdefault(a,x+len(s)) for a in V),len(s)
            def tag(t,V,b):
                V=tuple(F1[i]for i in V)
                C=[collapse(V[j:]+V[:j])for j in range(3)]if t=='cube'else[collapse(V)]
                y,k=min(C); a=sum(q==y for q,m0 in C);sp=prod(len(remain)-marks-u for u in range(k))
                assert sp%a==0
                return(t,y,b),sp//a
            G=defaultdict(list)
            for i,(t,V,b) in enumerate(tags):
                if j0 and i==pivot:continue
                a,b0=tag(t,V,b);G[a].append((i,b0))
            H=len(G)+320
            @memo(None)
            def pos(i):
                j,k=divmod(i,n)
                return (j//d,k//d,F1[j%d],F1[k%d])
            @memo(400000)
            def key(i,j):
                a,b,q,r=pos(i);c,e,s,t=pos(j);V,k=collapse((q,r,s,t))
                f=prod(len(remain)-marks-i for i in range(k))
                h=sum((2*v+o)*(128**i)for i,(o,v)in enumerate(zip((a,b,c,e),V)))
                return h,pow(f,-1,P)
            @memo(None)
            def hsh(h):
                g=(h+0x9E3779B97F4A7C15)&MASK;g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
                return g%H,((g>>21)%(P-1))+1, ((g>>10)^g)%H,((g>>33)%(P-1))+1
            L0=np.zeros((H,len(G)),dtype=np.int64);S=defaultdict(int);stamp=perf_counter()
            for k,(g,B0) in enumerate(sorted(G.items())):
                i,z=B0[0];assert len(B0)==z
                V,W=A[i];Q=defaultdict(int)
                for u,v in V:
                    for x,y in W:Q[key(u,x)]+=v*y
                for (u,m),v in Q.items():
                    v=v*m*z%P
                    if not v:continue
                    if not j0:S[u]=(S[u]+v*der[i])%P
                    else:
                        q,r,s,t=hsh(u);L0[q,k]=(L0[q,k]+v*r)%P;L0[s,k]=(L0[s,k]+v*t)%P
            if not j0:
                assert not any(S.values());return len(S)
            Z=nmod_mat(L0.tolist(),P);r=Z.rank()
            print('profile',target,'marks',marks,'cols',len(G),'rank',r,'secs',perf_counter()-stamp,flush=True)
            return len(G),r
        # Gamma derivative checked in its complete unmarked quotient then lifted
        # by equivariance. Three marked rank proves independence of all columns
        # except the known nonzero center pivot.
        s=group(0,False);z=group(3,True)
        return dict(profile=target,vanishing=drop,native_pair_terms=len(tags),pivot=tags[pivot],derivative_rows=s,marked3=z)
    J=[]
    for i,t in enumerate(profiles):
       if i not in only:continue
       J.append(scout(t));(BASE/f'E98-EVEN-GAMMA-PAIR-d{d}-{"".join(map(str,only))}.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2]))if len(sys.argv)>2 else tuple(range(7)))
