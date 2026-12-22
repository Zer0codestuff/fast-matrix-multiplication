"""Find scalar blocks by matching exact rank-one contractions in two rectangular modes."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import sympy as sp
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1240_pole_packet_ranks import koszul,commutator

def contractions(T,d,h,kmax=4):
 a,b=(h+1)%3,(h+2)%3
 M=[{}for _ in range(d[h])]
 for t,c in T.items():M[t[h]][(t[a],t[b])]=int(c) if c.q==1 else c
 for k in range(1,min(d[h],kmax)+1):
    for I in it.combinations(range(d[h]),k):
        for signs in it.product([1,-1],repeat=k-1):
            s=(1,*signs);V={}
            for i,z in zip(I,s):
                for key,num in M[i].items():
                    val=V.get(key,0)+z*num
                    if val:V[key]=val
                    else:V.pop(key,None)
            if not V:continue
            R=sorted({i for i,j in V});C=sorted({j for i,j in V})
            if len(V)!=len(R)*len(C):continue
            p,q=R[0],C[0];w=V[p,q]
            if any(w*V[i,j]!=V[i,q]*V[p,j]for i,j in V):continue
            yield {h:dict(zip(I,s)),a:{i:sp.Rational(V[i,q])/w for i in R},b:{j:sp.Rational(V[p,j])for j in C}}

def find(T,d):
 C=[list(contractions(T,d,h))for h in range(3)]
 for a in range(3):
    b,c=(a+1)%3,(a+2)%3
    L=co.defaultdict(list)
    for U in C[b]:
        v=U[a];w=next(iter(v.values()))
        L[tuple((i,z/w)for i,z in v.items())].append(U)
    for V in C[c]:
        v=V[a];w=next(iter(v.values()));k=tuple((i,z/w)for i,z in v.items())
        for U in L[k]:
            w=sum(z*U[c].get(i,0)for i,z in V[c].items())
            if not w:continue
            t=V[b];p=sum(z*t.get(i,0)for i,z in U[b].items())
            assert p and all(w*z==p*v.get(i,0)for i,z in U[a].items())
            A={a:{i:z/p for i,z in U[a].items()},b:t,c:U[c]}
            yield A,[b,U[b]],[c,V[c]]

def main():
 H=json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text());R=[]
 for idx in (3,12):
    O=next(r for r in H if r['index']==idx);T=readtensor(O['compact_tensor']);d=O['shape'];S=[];C=list(find(T,d))
    print(idx,'compatible pins',len(C),flush=True)
    for _ in range(5):
        if not C:break
        A,B,F=C[0];Z=dict(T)
        for t in it.product(*(A[h]for h in range(3))):
            z=Z.get(t,0)-sp.prod(A[h][t[h]]for h in range(3))
            if z:Z[t]=z
            else:Z.pop(t,None)
        W,J=reductions(Z);e=list(map(len,J));assert e!=d
        r,_=commutator({t:Q(v)for t,v in W.items()},e,25)
        K=[]
        for h in range(3):
            for p in range(1,min(e[h],4)):
                rr,v=koszul({t:Q(v)for t,v in W.items()},e,h,p);r=max(r,rr);K.append([h,p,rr,v])
        print(idx,'after',len(S)+1,e,'LB after split',r,'orig',r+len(S)+1,flush=True)
        S.append(dict(factors={h:{i:str(z)for i,z in v.items()}for h,v in A.items()},rows=[B,F],projection=J,shape=e,lower=r,koszul=K,residual=[[t,str(z)]for t,z in W.items()]))
        T,d=W,e;C=list(find(T,d))
    R.append(dict(idx=idx,pins=S))
 with Path('FMM-A1360-rectangular-native-scalar-splits-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
