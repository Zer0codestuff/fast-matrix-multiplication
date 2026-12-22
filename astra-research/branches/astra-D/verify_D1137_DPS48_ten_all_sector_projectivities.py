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
R=json.loads(Path('scout-D1129-DPS48-ten-minimum-sector-profiles.json').read_text())
D=[];out=Counter()
for x in R:
 K=x['K'];X=[]
 for a in range(3):
    sig=lambda j:tuple(next(s for s in range(4)if o[s]>>j&1)for o in x['assignments'][a])
    gr={}
    for j,k in enumerate(K):gr.setdefault(sig(j),[]).append(k)
    gs=list(gr.values())
    assert len(x['assignments'][a])==4**len(gs)
    zz=[]
    for g in gs:
        Q=[codet([A0[a][k][s]for k in g])for s in range(4)]
        ranks=[len(w[0])for w in Q];assert len(set(ranks))==1
        eq=[]
        for i,j in combinations(range(4),2):
            ii,ji=Q[i][0],Q[j][0]
            ok,z=(False,dict(matroid_basis=(ii,ji))) if ii!=ji else cyclic_ratio(Q[i],Q[j])
            eq.append((i,j,ok,z))
        out[a,len(g),ranks[0],sum(ok for i,j,ok,z in eq)]+=1
        zz.append(dict(g=g,rank=ranks[0],eq=eq))
    assert sum(z['rank']for z in zz)==7
    X.append(zz)
 D.append(dict(K=K,modes=X))
 print(K, [[(len(z['g']),z['rank'],[(i,j)for i,j,ok,_ in z['eq']if ok])for z in d]for d in X],flush=True)
B0=dict(pair_targets=sum(len(zs)*6 for d in D for zs in d['modes']),hist=[(k,v)for k,v in sorted(out.items())],results=D)
s=json.dumps(B0,separators=(',',':'))+'\n'
Path('verify-D1137-DPS48-ten-all-sector-projectivities.json').write_text(s)
print(B0['hist'],sha256(s.encode()).hexdigest())
