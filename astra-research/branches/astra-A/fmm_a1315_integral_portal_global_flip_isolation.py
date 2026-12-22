"""Integer unit minors prove global fixed-packet flip isolation over all fields."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,gzip,json,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1302_native_germ_packet_direct_sum_pilot import blocks
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
def ints(U):
    assert all(v.denominator==1 for v in U.values())
    return {i:int(v)for i,v in U.items()if v}
def elim(A):
    A={i:D.copy()for i,D in A.items()};P=[]
    while A:
        I=co.defaultdict(set)
        for j,C in A.items():
            for i in C:I[i].add(j)
        R0=[((len(D)-1)*(len(I[i])-1),len(D),i,j)for j,D in A.items()for i,x in D.items()if abs(x)==1]
        if not R0:break
        _,_,i,j=min(R0);D=A.pop(j);x=D[i]
        for k in I[i]-{j}:
            C=A[k];z=C.get(i,0)*x;m.add(C,D,-z)
        P.append([i,j,x])
    return P,{j:C for j,C in A.items()if C}
def koszul(S,B,R,h):
    a,b=(h+1)%3,(h+2)%3
    T=co.defaultdict(int)
    for i in B:
        W=S[i]
        for X,Y,Z in it.product(range(3),repeat=3):
            T[X,Y,Z]+=W[h].get(R[h][X],0)*W[a].get(R[a][Y],0)*W[b].get(R[b][Z],0)
    K={j:{}for j in range(9)};P={i:j for j,i in enumerate(it.combinations(range(3),2))}
    for (x,y,z),t in T.items():
        if t:
            for i in range(3):
                if i!=x:m.add(K[3*i+y],{3*P[tuple(sorted([i,x]))]+z:int(t)},1 if x<i else -1)
    return K
def main():
    S=m.evaluation(m.A['base']);_=[ints(U)for F in S for U in F]
    L,_=m.labels(S);P=blocks(L,set(range(48)))
    H=[];W=[];C=co.Counter()
    for I in P:
        A=[];pp=[];R=[]
        for h in range(3):
            p,k=elim({i:ints(S[i][h])for i in I});assert not k,(I,h,k)
            A.append([j for i,j,c in p]);R.append([i for i,j,c in p]);pp.append(p)
        n=max(map(len,A));F=[]
        if n<len(I):
            assert len(I)==4 and all(len(U)==3 for U in A)
            for h in range(3):
                p,k=elim(koszul(S,I,R,h));F.append((h,p))
                if len(p)>=7:n=4;break
        assert n==len(I),(I,F)
        H.append(dict(I=I,bases=A,ranks=pp,koszul=F));W.append(A)
    C['packet_spans']=3*len(P);C['rank4_packets']=sum(len(I)==4 for I in P)
    X=[];G=[]
    for h in range(3):
        J=[A[h]for A in W]
        for a,b in it.combinations(range(len(J)),2):
            D={i:ints(S[i][h])for i in [*J[a],*J[b]]}
            p,k=elim(D);assert not k and len(p)==len(D),(h,a,b,k)
            X.append([h,a,b,p]);C['marginal_disjointness']+=1
        a,b=(h+1)%3,(h+2)%3;Z=[(i,j)for B in W for i,j in it.product(B[a],B[b])]
        D={k:ints(outer(S[i][a],S[j][b]))for k,(i,j)in enumerate(Z)}
        p,k=elim(D);assert not k and len(p)==len(D),(h,k)
        G.append([h,Z,p]);C['grid']+=1
    print(dict(C),'grid widths',[len(Z)for h,Z,p in G],flush=True)
    with gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','xt')as file:
        json.dump(dict(packet_basis=H,disjoint=X,grid=G,counts=C),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
