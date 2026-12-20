"""Look for small exact replacements using a one-dimensional paired escape."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-cut',type=int,default=5)
p.add_argument('--states',type=int,default=6);p.add_argument('--limit',type=int,default=48);opt=p.parse_args()
t0=time.monotonic();rng=random.Random(878601)
s=Path('fmm_a947_rational_packet_dictionary_support.py').read_text()
s=s[s.index("F=json.load"):s.index('ax=opt.axis')]
exec(s,globals()) # exact pair dictionary, norm, expand, fulltest.
def grow(B,v):
    a=list(v)
    for i,b in B:
        t=a[i]
        if t:
            for j in range(i,len(a)):a[j]-=t*b[j]
    k=next((k for k,x in enumerate(a)if x),None)
    if k is None:return False
    t=a[k];B.append((k,[x/t for x in a]));B.sort(key=lambda q:q[0]);return True
def reduce(B,v):
    a=list(v)
    for i,b in B:
        t=a[i]
        if t:
            for j in range(i,len(a)):a[j]-=t*b[j]
    return a
def rebuild(T,seed,D,Y,K,J,B,A,u,v,ax):
    k=len(J);target=[[K[i][t]for i in J]+[Q(0)]*(len(Y[0])-19)for t in range(len(K[0]))]
    U=[[Y[j][i]for i in J]+Y[j][19:]for j in A]
    M=flint.fmpq_mat([[str(q)for q in row]for row in U]).transpose()
    P=next((I for I in itertools.combinations(range(M.nrows()),len(A))
            if flint.fmpq_mat([[M[i,j]for j in range(len(A))]for i in I]).det()),None)
    if P is None:return None
    W=flint.fmpq_mat([[M[i,j]for j in range(len(A))]for i in P]).solve(
          flint.fmpq_mat([[str(g[i])for g in target]for i in P]))
    for i,g in enumerate(target):
        if any(sum(Q(str(M[j,l]))*Q(str(W[l,i]))for l in range(len(A)))!=y for j,y in enumerate(g)):return None
    N=list(T)
    for q,j in enumerate(seed):
        if q in J:continue
        Z=[None]*3;Z[u],Z[v]=D[j]
        Z[ax]=tuple(K[q][i]-sum(Y[z][q]*Q(str(W[t,i]))for t,z in enumerate(A))for i in range(len(K[q])))
        if any(Z[ax]):N.append(tuple(Z))
    for k,j in enumerate(A):
        Z=[None]*3;Z[u],Z[v]=D[j]
        Z[ax]=tuple(Q(str(W[k,i]))for i in range(W.ncols()))
        if any(Z[ax]):N.append(tuple(Z))
    return N
out=[]
for ix,R in enumerate(F):
    if time.monotonic()-t0>=opt.seconds:break
    T=[]
    for P in R['verified'][:opt.limit]:
        V=[]
        for t in P:
            A=[tuple(map(Q,r))for r in t[:3]];A[2]=tuple(Q(t[3])*x for x in A[2]);V.append(tuple(A))
        T.append(V)
    target=expand(T[0])
    S0=[T[0]];pool=[z for z in T[1:]if len(z)==19];rng.shuffle(pool);S0+=pool[:opt.states-1]
    stats=collections.Counter()
    for ax in range(3):
        if time.monotonic()-t0>=opt.seconds:break
        u,v=[k for k in range(3)if k!=ax]
        def pair(t):return norm(t[u])[0],norm(t[v])[0]
        D=list(dict.fromkeys(pair(t)for P in T for t in P));Dpos={k:i for i,k in enumerate(D)}
        d=len(D[0][1]);X=[{i*d+j:r*c for i,r in enumerate(z)if r for j,c in enumerate(w)if c}for z,w in D]
        B,Q0=exact(X);dim=len(B)
        for P in S0:
            if time.monotonic()-t0>=opt.seconds:break
            seed=[Dpos[pair(t)]for t in P]
            if len(set(seed))!=19:continue
            R0=[[q.get(i,Q(0))for i in range(dim)]for q in Q0]
            Q1=[R0[j]for j in seed]
            B0=[]
            if not all(grow(B0,x)for x in Q1):continue
            for x in R0:
                if grow(B0,x):Q1.append(x)
            C=flint.fmpq_mat([[str(x)for x in q]for q in Q1]).transpose()
            V=C.inv()*flint.fmpq_mat([[str(x)for x in q]for q in R0]).transpose()
            Y=[[Q(str(V[i,j]))for i in range(dim)]for j in range(len(D))]
            K=[[norm(t[u])[1]*norm(t[v])[1]*x for x in t[ax]]for t in P]
            Z=list(zip(*K))
            for k in range(2,opt.max_cut+1):
                for J in itertools.combinations(range(19),k):
                    if time.monotonic()-t0>=opt.seconds:break
                    Q2=[]
                    for z in Z:grow(Q2,[z[j]for j in J])
                    if len(Q2) not in (k-2,k-1):continue
                    stats['cuts']+=1
                    G=collections.defaultdict(list);B1=collections.defaultdict(list)
                    found=None
                    for i,y in enumerate(Y):
                        a0=[y[j]for j in J]
                        a1=reduce(Q2,a0);v1=a1+y[19:]
                        p,g=norm(v1);key=p if g else None
                        if key is not None and len(Q2)==k-1:continue
                        if grow(B1[key],a0+[g]):
                            G[key].append(i)
                            if len(G[key])>=len(Q2) and key is None:
                                found=G[key];break
                    if not found and len(Q2)==k-2:
                        for q,V0 in G.items():
                            if q is None:continue
                            W=B1[q][:]
                            A0=V0[:]
                            for j in G.get(None,[]):
                                if grow(W,[Y[j][i]for i in J]+[Q(0)]):A0.append(j)
                            if len(W)==k-1:found=A0;break
                    if found:
                        ans=rebuild([],seed,D,Y,K,J,B,found,u,v,ax)
                        if ans is None:
                            stats['false_bucket']+=1;continue
                        assert len(ans)<=18 and expand(ans)==target
                        win=fulltest(ans,R)
                        print('VERIFIED',win,'packet',ix,'axis',ax,'cut',J,flush=True)
                        break
                if win:break
            if win:break
        if win:break
    out.append(dict(packet=ix,helpers=R['helpers'],stats=dict(stats)))
    print(ix,R['helpers'],dict(stats),flush=True)
    if win:break
with Path('FMM-A949-rational-anchored-bucket-search.json').open('x')as file:
    json.dump(dict(results=out,witness=win),file,indent=2);file.write('\n')
