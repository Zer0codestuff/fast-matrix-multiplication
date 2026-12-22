"""Exact finite replays of the two private linear stages, not bank routing."""
from itertools import product
from random import Random
from pathlib import Path
import json
from replay_fixed_binary_packing_descent import BinaryField

HERE=Path(__file__).parent

def parity_basis(g):
    P={}
    for v in g:
        z=v
        while z:
            b=z.bit_length()-1
            if b not in P:
                P[b]=z;break
            z^=P[b]
    return len(P)

def outer_fixture():
    L,ell=8,4
    N,q=1<<L,1<<ell
    g=[3,7,3,14,9,15,12,2]
    C=[sum((((z&u).bit_count()&1)<<j)for j,u in enumerate(g))for z in range(q)]
    assert len(set(C))==q
    classes={}
    for t in range(N):
        P=[];H=[];J=[]
        for j,u in enumerate(g):
            test=parity_basis([g[i]for i in P]+[u])
            if test==len(P):
                J.append(j)
            elif t>>j&1:
                P.append(j);H.append(j)
            else:
                H.append(j)
        if len(P)==ell:
            p=tuple(P)
            f=sum((t>>j&1)<<j for j in H)
            if p not in classes:classes[p]=[f,J,[]]
            x,y,T=classes[p];assert x==f and y==J;T.append(t)
    rng=Random(7087112)
    U=[[[rng.randrange(16)for _ in range(q)]for _ in range(N)]for _ in range(2)]
    targets=[set(rng.sample(range(q),7))]
    targets.append(set(range(q))-targets[0])
    coverage=set();pairs=0;entries=0;scatterops=0;butterflyops=0
    for P,(f,J,T) in classes.items():
        mask=sum(1<<j for j in P)
        assert f&mask==mask
        proj={c&mask:z for z,c in enumerate(C)};assert len(proj)==q
        fv=[sum(((i>>k&1)<<j)for k,j in enumerate(J))for i in range(1<<len(J))]
        sel={u:i for i,u in enumerate(fv)}
        assert set(T)=={f^u for u in fv}
        assert not coverage.intersection(T);coverage.update(T)
        free_mask=sum(1<<j for j in J);fixed_mask=(N-1)^free_mask
        for s,b in product(range(2),repeat=2):
            W=[[0]*N for t in fv]
            for x in range(N):
                z=proj[(x^(mask if b else 0))&mask]
                if z not in targets[s]:continue
                for cword,c in enumerate(C):
                    v=c^(N-1 if b else 0)
                    dest=x^(f&v);idx=sel[free_mask&v]
                    W[idx][dest]^=U[b][x][cword];scatterops+=1
            for k,j in enumerate(J):
                new=[[0]*N for t in fv]
                for idx in range(len(fv)):
                    bit=idx>>k&1
                    h=idx^(bit<<k)
                    for x in range(N):
                        new[idx][x]=W[h][x]^W[h^(1<<k)][x^(bit<<j)];butterflyops+=1
                W=new
            for i,t in enumerate(f^u for u in fv):
                for x in range(N):
                    want=0
                    for z,c in enumerate(C):
                        y=x^(t&(c^(N-1 if b else 0)))
                        b_label=proj[(y^(mask if b else 0))&mask]
                        if b_label in targets[s]:
                            want^=U[b][y][z]
                    assert W[i][x]==want
                    entries+=1
    assert coverage=={t for t in range(N)if len({t&c for c in C})==q}
    return dict(outer_bits=L,code_dimension=ell,nonempty_pivot_subcubes=len(classes),
                covered_good_differences=len(coverage),entrywise_both_side_tape_checks=entries,
                scatter_XORs=scatterops,butterfly_XORs=butterflyops)

def geometric_fixture():
    ell=9;q=1<<ell
    F=BinaryField(ell,0b1000010001)
    rng=Random(9881)
    # Nonconsecutive synthetic sparse exponent set, for the linear routine itself.
    D=[0]+sorted(rng.sample(range(1,q-1),36));d=len(D)
    z=next(u for u in range(2,q) if all(F.pow(u,(q-1)//p)!=1 for p in (7,73)))
    def eval_poly(p,t):
        out=0
        for k in reversed(p):out=F.mul(out,t)^k
        return out
    def conv(a,b,truncate=None):
        out=[0]*(len(a)+len(b)-1 if truncate is None else truncate)
        for i,k in enumerate(a):
            for j,h in enumerate(b):
                if i+j<len(out):out[i+j]^=F.mul(k,h)
        return out
    X=[F.pow(z,e)for e in D]
    inv=[F.pow(x,q-2)for x in X]
    P=[1]
    for x in X:P=conv(P,[1,x])
    count=0
    assert not set(F.pow(z,i)for i in range(d)).intersection(
        F.pow(z,i)for i in range(d,2*d))
    for h in (0,d,2*d):
        for trial in range(7):
            v=[rng.randrange(q)for _ in range(d)]
            m=[]
            for i in range(d):
                y=0
                for e,x in enumerate(X):y^=F.mul(v[e],F.pow(x,h+i))
                m.append(y)
            U=conv(P,m,d)
            recovered=[]
            for e in range(d):
                den=F.pow(X[e],h)
                for j in range(d):
                    if j!=e:den=F.mul(den,1^F.mul(X[j],inv[e]))
                assert den
                recovered.append(F.mul(eval_poly(U,inv[e]),F.pow(den,q-2)))
                count+=1
            assert recovered==v
    return dict(q=q,sparse_cols=d,interval_solves=21,coefficients_recovered=count)
def main():
    report=dict(outer=outer_fixture(),interpolation=geometric_fixture())
    print(report,flush=True)
    (HERE/'TRACE-LANE-FAST-PRIVATE-LINEAR-STAGES-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
