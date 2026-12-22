"""Independent finite-field implementation; checks geometry/prices, not B tape."""
from collections import Counter
from itertools import product

class FF:
    def __init__(self, lo):
        n=len(lo); self.q=q=3**n
        D=[[(a//3**j)%3 for j in range(n)] for a in range(q)]
        items=range(q)
        def pack(d): return sum((c%3)*3**j for j,c in enumerate(d))
        def vmul(a,b):
            full=[0]*(2*n-1)
            for i,j in product(range(n),repeat=2): full[i+j]+=D[a][i]*D[b][j]
            for i in range(2*n-2,n-1,-1):
                for j,u in enumerate(lo): full[i-n+j]-=full[i]*u
            return pack(full[:n])
        self.A=[[pack([i+j for i,j in zip(D[a],D[b])]) for b in items] for a in items]
        self.M=[[vmul(a,b) for b in items] for a in items]
        for a in items: assert len(set(self.M[a]))==(q if a else 1)
        self.neg=[next(b for b in items if self.A[a][b]==0) for a in items]
        self.inv=[0]+[self.M[a].index(1) for a in range(1,q)]
    def powers(self,p):
        res=[]
        for a in range(self.q):
            o=1
            for _ in range(p): o=self.M[o][a]
            res.append(o)
        return res

def norm_test(F,k,all_offsets):
    q=F.q;r=int(q**0.5); assert r*r==q
    A,M,neg=F.A,F.M,F.neg
    conj=F.powers(r); f=[neg[x] for x in conj]
    v0=[a for a in range(q) if conj[a]==a]
    V=list(range(3)) if k==3 else v0
    assert len(V)==k and all(A[a][b] in V for a,b in product(V,repeat=2))
    directions=[s for s in range(1,q) if M[conj[s]][s]==1 and s<neg[s]]
    assert len(directions)*2==r+1
    punctured={s:{M[f[s]][l] for l in V if l} for s in directions}
    assert len(set().union(*punctured.values()))==len(directions)*(k-1)
    D={neg[M[2][M[l][l]]] for l in V if l}
    assert 0 not in D and len(D)==(k-1)//2
    physical=bytearray(q**3)
    dense=bytearray(q**4) if all_offsets else None
    translations=range(q) if all_offsets else range(1)
    pool_triples=set()
    used_types=set()
    total_groups=0
    for t in range(q):
        s=directions[(2*t+1)%len(directions)]
        used_types.update(A[t][h] for h in punctured[s])
        c=M[f[s]][F.inv[s]]
        seen=set()
        for a0 in range(q):
            if a0 in seen:continue
            aa=[A[a0][M[s][l]] for l in V]
            assert len(set(aa))==k and not set(aa)&seen
            seen.update(aa)
            xx=[A[t][f[a]] for a in aa]
            assert len(set(xx))==k
            n=A[xx[0]][neg[M[c][aa[0]]]]
            assert all(x==A[M[c][a]][n] for a,x in zip(aa,xx))
            # Quotient tests imply every beta translation; still enumerate
            # all q physical intercepts for disjointness.
            b0=[neg[A[M[n][a]][M[2][M[c][M[a][a]]]]] for a in aa]
            for i,j in product(range(k),repeat=2):
                typ=A[xx[j]][neg[f[aa[i]]]]
                cross=A[M[A[aa[j]][neg[aa[i]]]][xx[j]]][A[b0[j]][neg[b0[i]]]]
                if i==j:
                    assert typ==t and cross==0
                else:
                    assert typ in used_types and cross in D
                    pool_triples.add((aa[i],xx[j],cross))
            for beta in range(q):
                bb=[A[beta][b] for b in b0]
                total_groups+=1
                for a,b,x in zip(aa,bb,xx):
                    key=(a*q+b)*q+x
                    assert not physical[key]
                    physical[key]=1
                    if all_offsets:
                        for tau in translations:
                            y=A[A[M[a][x]][b]][tau]
                            dkey=key*q+y
                            assert not dense[dkey]
                            dense[dkey]=1
        assert len(seen)==q
    assert sum(physical)==q**3 and total_groups*k==q**3
    if all_offsets: assert sum(dense)==q**4
    assert len(pool_triples)*q<=q*q*len(used_types)*len(D)
    print(f"q={q} k={k}: roots={r+1}, exact partition {sum(physical)} outputs, groups {total_groups}; "
          f"|D|={len(D)}, |S|={len(used_types)}, selected bank {len(pool_triples)*q}, "
          f"dense partition {sum(dense) if all_offsets else 'not requested'}")

def dense_grid():
    F=FF((2,2,0));R=F.q;k=3
    A,M,neg=F.A,F.M,F.neg
    G=list(product(range(R),repeat=k-1))
    add=lambda a,b:tuple(A[i][j] for i,j in zip(a,b))
    sub=lambda a,b:add(a,tuple(neg[x] for x in b))
    scale=lambda a,l:tuple(M[x][l] for x in a)
    S={g for g in G if 0 in g}
    assert len(S)==53
    lookup={g:i for i,g in enumerate(G)}
    out=bytearray(len(G)**2)
    for t in G:
        s=tuple(M[neg[x]][F.inv[j]] for j,x in enumerate(t,1)) if any(t) else (0,1)
        assert any(s) and all(add(t,scale(s,l)) in S for l in (1,2))
        used=set()
        for a in G:
            if a in used:continue
            group=[add(a,scale(s,l)) for l in range(k)]
            assert not used.intersection(group);used.update(group)
            for b,c in product(group,repeat=2):
                col=add(c,t)
                if b==c:
                    i=lookup[b]*len(G)+lookup[col]
                    assert not out[i];out[i]=1
                else: assert sub(col,b) in S
        assert len(used)==len(G)
    n=len(G);N=sum(out)
    assert N==n*n
    print(f"Dense R={R}, n0={n}: exact partition {N}; bank {2*n*len(S)}; total {N*(k+1)//k+2*n*len(S)}")

norm_test(FF((1,0)),3,True)
norm_test(FF((2,1,0,0)),3,False)
norm_test(FF((2,1,0,0)),9,False)
dense_grid()
