"""Recompute exact geometry and export arbitrary-threshold integer cover."""
import argparse,collections,itertools,json,math
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=3);p.add_argument('--tag',required=True);p.add_argument('--include-A987',action='store_true');p.add_argument('--offset',type=int,default=0);a=p.parse_args()
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
G=json.load(open('FMM-A981-strong-learning-plucker-native-propagation-offset0.json'))
if a.include_A987:
    more=json.load(open('FMM-A987-continuing-two-external-learning-offset1.json'))
    for E in more:
        P0=next(q for q in G if q['helpers']==E['helpers'])
        P0['excluded']+=E['excluded']
D={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
H={tuple(z['helpers']):z for z in json.load(open('FMM-A974-two-external-occupancy-axis1-offset0.json'))}
B=[]
for s in ('full','A981-residue','A983-full','A987-residue'):
    f=Path(f'FMM-A982-independent-two-external-pencil-face-verification-{s}.json')
    if f.exists():B.extend(json.load(open(f)))
for f in Path('.').glob('FMM-A992-independent-pencil-saturation-verification-A987-residue*.json'):
    B.extend(json.load(open(f)))
V={(tuple(z['helpers']),tuple(z['profile']))for z in B if z['verified']}
def stack(C,d0):
    return sp.Matrix.hstack(*C)if C else sp.zeros(d0,0)
def verify(E):
    helpers=tuple(E['helpers']);Z=D[helpers];O=H[helpers];ax=Z['axis'];u,v=[k for k in range(3)if k!=ax]
    J=I+list(helpers);A=[sp.Matrix([F[k][i]for i in J]) for k in 'uvw']
    A=[x[:,list(x.rref()[1])]for x in A]
    L=[tuple(x)for x in Z['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    ids=[];multip=[]
    for w in A[ax].tolist():
        g=math.gcd(*w)*(1 if next(x for x in w if x)>0 else -1)
        ids.append(S[tuple(int(x)//g for x in w)]);multip.append(g)
    ds=(A[u].cols,A[v].cols)
    S={};N={};M0={};masks=[];ranks=[]
    for i,c in enumerate(Z['cuts']):
        b=dict(zip(c['J'],c['y']))
        f=sp.Matrix([b.get(j,0)for j in range(n)])
        assert sp.Matrix(L).gauss_jordan_solve(f)[0].rows==A[ax].cols
        P=A[u].T*sp.Matrix.diag(*(multip[i]*f[j]for i,j in enumerate(ids)))*A[v]
        assert P.rank()==c['rank'];masks.append(sum(1<<j for j in c['J']));ranks.append(c['rank'])
        for side,Q in enumerate((P,P.T)):
            S[i,side]=stack(Q.columnspace(),Q.rows)
            N[i,side]=stack(Q.T.nullspace(),Q.rows)
    def common(J,s):
        J=tuple(sorted(set(J)));k=(J,s)
        if k not in M0:
            C=stack([N[j,s]for j in J],ds[s])
            M0[k]=stack(C.T.nullspace(),ds[s])
        return M0[k]
    def deficit(m,i):
        return ranks[i]-sum(m[j]for j in Z['cuts'][i]['J'])
    c=[[(m,r-2)]for m,r in zip(masks,ranks)if r>2]
    for q in O['traces']:
        J=q['cuts'];d=q['deficits'];s=q['side'];P=q['reason'];m=q['model']
        assert all(deficit(m,j)==v for j,v in zip(J,d))
        if P=='tight':
            assert all(x==2 for x in d)and common(J,s).cols<2
        elif P=='tight-plus':
            assert d[-1]==1 and all(x==2 for x in d[:-1])
            C=common(J[:-1],s);X=S[J[-1],s]
            assert C.cols+X.cols-C.row_join(X).rank()<1
        elif P in ('disjoint-three','disjoint-two'):
            assert sum(d)>2
            assert stack([S[i,s]for i in J],ds[s]).rank()==sum(S[i,s].cols for i in J)
        else:raise RuntimeError('unverified type '+P)
        c.append([(masks[j],ranks[j]-v+1)for j,v in zip(J,d)])
    full=(1<<n)-1;wcache={}
    for q in E['excluded']:
        s=q['side'];P=q['reason'];m=q['profile']
        if P=='plucker':
            J=q['cuts'];d=q['deficits'];rows=[]
            for j,k in zip(J,d):
                assert deficit(m,j)==k
                z=(j,k,s)
                if z not in wcache:
                    X=N[j,s]
                    J0=list(itertools.combinations(range(ds[s]),2));R=[]
                    if k==1:
                        for f,g in itertools.combinations(range(X.cols),2):
                            R.append([X[i,f]*X[h,g]-X[h,f]*X[i,g]for i,h in J0])
                    elif k==2:
                        for f,g in itertools.product(range(X.cols),range(ds[s])):
                            R.append([int(h==g)*X[i,f]-int(i==g)*X[h,f]for i,h in J0])
                    else:raise ValueError(k)
                    wcache[z]=[[int(x.p)*pow(int(x.q),-1,103)%103 for x in row]for row in R]
                rows.extend(wcache[z])
            assert flint.nmod_mat(rows,103).rank()==ds[s]*(ds[s]-1)//2
            c.append([(masks[j],ranks[j]-k+1)for j,k in zip(J,d)])
        elif P=='native-dimension':
            K=q['saturated'];j=q['group']
            assert all(deficit(m,i)==2 and (j==n or masks[i]>>j&1)for i in K)
            r=common(K,s).cols
            assert r==q['dimension'] and r<(m[j]if j<n else 2)
            L0=[(masks[i],ranks[i]-1)for i in K]
            if j<n:L0.append((full^(1<<j),16-r))
            c.append(L0)
        elif P=='native-projection':
            t=q['test'];X=q['groups'];K=q['saturated']
            for j,T in zip(X,K):
                assert all(deficit(m,i)==2 and (j==n or masks[i]>>j&1)for i in T)
                assert j==n or (masks[t]>>j)&1
            X0=stack([common(T,s)for T in K],ds[s]);Y0=S[t,s]
            r=X0.rank()+Y0.cols-X0.row_join(Y0).rank()
            cost=sum(m[i]for i in Z['cuts'][t]['J']if i not in X)+(0 if n in X else 2)
            assert r==q['actual'] and ranks[t]-cost==q['need']>r
            L0=[(masks[i],ranks[i]-1)for i in sorted(set(itertools.chain(*K)))]
            L0.append((masks[t]&~sum(1<<j for j in X if j<n),ranks[t]-r-(0 if n in X else 2)))
            c.append(L0)
        else:raise RuntimeError(P)
    for h,m in sorted(V):
        if h==helpers and sum(m)==16:c.append([(1<<j,k+1)for j,k in enumerate(m)])
    # A zero support with positive threshold is always false and may be removed.
    C=sorted(set(tuple(sorted(set((M,t)for M,t in g if M)))for g in c if all(t>0 for M,t in g)))
    print(helpers,'rank rows',len(ranks),'validated clauses',len(C),flush=True)
    return helpers,n,C
cases=[verify(E)for E in G[a.offset:a.offset+a.limit]]
with Path(f'FMM-A985-two-external-cover-input-{a.tag}.txt').open('x')as file:
    print(len(cases),file=file)
    for h,n,C in cases:
        print(n,len(C),*h,file=file)
        for g in C:print(len(g),*(p for item in g for p in item),file=file)
