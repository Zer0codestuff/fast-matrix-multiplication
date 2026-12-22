#!/usr/bin/env python3
"""All-sector arithmetic projective constraints for critical ten packets."""
from itertools import combinations
from collections import Counter
pre=Path('verify_D1131_DPS48_ten_galois_projective_obstruction.py').read_text() if False else open('verify_D1131_DPS48_ten_galois_projective_obstruction.py').read()
exec(pre.split('V=[]')[0])
exec(pre[pre.index('def strq'):pre.index('Rows=')])
A0=[]
for a in range(3):
 VV=[]
 l,r=(list(map(list,zip(*S))),list(map(list,zip(*A)))) if a<2 else (A,S)
 for h in range(48):
    X=[[mm(mm(l,[[(int(z),0)for z in row]for row in M]),r)for M in U]for U in G[a,h]]
    H=[]
    for i,j in product(range(2),repeat=2):
        B0=[[M[i][j]for M in row]for row in X]
        v=next(v for v in B0 if any(pn(z)for z in v))
        H.append([one(z)for z in v])
    VV.append(H)
 A0.append(VV)
def codet(X):
    ind=list(rf([list(t)for t in zip(*X)]))
    p=list(rf([X[k]for k in ind]))
    assert len(p)==len(ind)
    A=matrix([[X[k][j]for k in ind]for j in p]).inv()
    Y=A.matmul(matrix([[X[k][j]for k in range(len(X))]for j in p])).to_list()
    assert matrix([X[k]for k in ind]).transpose().matmul(matrix(Y)).to_list()==[list(t)for t in zip(*X)]
    return ind,Y
R=[]
for l in Path('D1141-eleven-sector-partitions.out').read_text().splitlines():
 m,a,r,*v=l.split();m=int(m);a=int(a);assert r=='7'
 R.append(dict(K=[j for j in range(48)if m>>j&1],mode=a,assignments=[tuple(map(int,d.split(',')))for d in v]))
D=[];out=Counter()
for x in R:
 K=x['K'];X=[]
 for a in [x['mode']]:
    sig=lambda j:tuple(next(s for s in range(4)if o[s]>>j&1)for o in x['assignments'])
    gr={}
    for j,k in enumerate(K):gr.setdefault(sig(j),[]).append(k)
    gs=list(gr.items())
    assert (a!=2 and len(x['assignments'])==4**len(gs)) or (a==2 and len(gs)==1 and len(x['assignments'])==2)
    zz=[]
    for sig0,g in gs:
        active=sorted(set(sig0))
        assert active==[0,1,2,3] if a!=2 else len(active)==2 and sum(active)==3
        Q=[codet([A0[a][k][s]for k in g])for s in range(4)]
        ranks=[len(Q[s][0])for s in active];assert len(set(ranks))==1
        eq=[]
        for i,j in combinations(active,2):
            ii,ji=Q[i][0],Q[j][0]
            ok,z=(False,dict(matroid_basis=(ii,ji))) if ii!=ji else cyclic_ratio(Q[i],Q[j])
            eq.append((i,j,ok,z))
        out[a,len(g),ranks[0],sum(ok for i,j,ok,z in eq)]+=1
        zz.append(dict(g=g,rank=ranks[0],eq=eq))
    assert sum(z['rank']for z in zz)==7
    X.append(zz)
 D.append(dict(K=K,mode=x['mode'],modes=X, arithmetic_blocked=any(all(not ok for i,j,ok,z in eq if i+j==3)for eq in (d['eq']for d in X[0]))))
 print(K, [[(len(z['g']),z['rank'],[(i,j)for i,j,ok,_ in z['eq']if ok])for z in d]for d in X],flush=True)
B0=dict(pair_targets=sum(len(z['eq']) for d in D for zs in d['modes'] for z in zs),hist=[(k,v)for k,v in sorted(out.items())],results=D)
s=json.dumps(B0,separators=(',',':'))+'\n'
Path('verify-D1144-DPS48-eleven-all-sector-projectivities.json').write_text(s)
print(B0['hist'],Counter(x['arithmetic_blocked']for x in D),sha256(s.encode()).hexdigest())
