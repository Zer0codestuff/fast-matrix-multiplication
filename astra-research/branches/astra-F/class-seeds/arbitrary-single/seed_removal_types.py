#!/usr/bin/env python3
"""Census of small nonindependent removal subcollections in five rank-47 seeds."""
from diagonal_one_extra import *
from itertools import permutations

def circuits(a,k):
    P=defaultdict(list)
    for i,j in combinations(range(len(a)),2):P[a[i]^a[j]].append((i,j))
    Q={3:{tuple(sorted((b,i,j))) for b in range(len(a)) for i,j in P[a[b]] if b not in (i,j)}}
    if k>=4:Q[4]={tuple(sorted(x+y)) for W in P.values() for x,y in combinations(W,2) if len(set(x+y))==4}
    if k>=5:Q[5]={tuple(sorted((i,j,l)+X)) for i,j,l in combinations(range(len(a)),3) for X in P[a[i]^a[j]^a[l]] if len(set((i,j,l)+X))==5}
    if k>=6:
        TT=defaultdict(list)
        for i,j,z in combinations(range(len(a)),3):TT[a[i]^a[j]^a[z]].append((i,j,z))
        Q[6]={tuple(sorted(x+y)) for W in TT.values() for x,y in combinations(W,2) if len(set(x+y))==6}
    return Q
def span_basis(A):
    B={};N=[]
    for i,a in enumerate(A):
        z=1<<i
        while a:
            j=a.bit_length()-1
            if j not in B:B[j]=(a,z);break
            x,y=B[j];a^=x;z^=y
        if not a:N.append(z)
    W={0}
    for b in N:W|={x^b for x in W}
    return tuple(sorted(W))
def coord(N,K):
    DM=[]
    for v in N:
        X=[];B={}
        for i in range(K):
            w=1<<i
            for z in v[1:]:
                q=z.bit_length()-1
                if w>>q&1:w^=z
            while w:
                q=w.bit_length()-1
                if q not in B:B[q]=(w,1<<len(B));X.append(1<<(len(B)-1));break
                p,r=B[q];w^=p
            else:
                x=0;z=1<<i
                for v0 in v[1:]:
                    q=v0.bit_length()-1
                    if z>>q&1:z^=v0
                while z:
                    p,r=B[z.bit_length()-1];z^=p;x^=r
                X.append(x)
        assert span_basis(X)==v
        DM.append(X)
    return list(zip(*DM))
def main(K):
    P=list(permutations(range(K)))
    G=[[sum((a>>j&1)<<i for i,j in enumerate(p)) for a in range(1<<K)] for p in P]
    O={};types={};J={}
    def canon(D):
        D=tuple(sorted(D))
        if D not in O:
            V={tuple(sorted(tuple(sorted(g[z] for z in w)) for w in D)) for g in G}
            C=min(V)
            for x in V:O[x]=C
        return O[D]
    for n in (sys.argv[2:] or ('AT47','KM47','C3','C4','C5')):
        S=read(n);Q=set()
        for m in range(3):
            C=circuits([t[m] for t in S],K)
            for k,L in C.items():
                for x in L:
                    for Y in combinations([i for i in range(47) if i not in x],K-k):Q.add(tuple(sorted(x+Y)))
        E=Counter()
        for q in Q:
            W=tuple(span_basis([S[i][m] for i in q]) for m in range(3));c=canon(W);E[c]+=1
            if c not in types:
                D=[K-(len(w).bit_length()-1) for w in c]
                types[c]={'rank_type':D,'relations':c,'terms':coord(c,K),'witness':(n,q)}
        J[n]=E
        print(n,'exceptional',len(Q),'types',len(E),'rank histogram',
              dict(Counter({r:sum(v for c,v in E.items() if tuple(types[c]['rank_type'])==r) for r in {tuple(types[c]['rank_type']) for c in E}})),flush=True)
    U=[]
    for c,x in sorted(types.items()):
        x['counts']={n:W[c] for n,W in J.items()}
        U.append(x)
    (H/f'seed_removed_{K}_types.json').write_text(json.dumps(U,separators=(',',':'))+'\n')
    print(K,'type count',len(U),flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
