"""Re-derive small packet ranks and exact peel charges over Q for all 72 covers."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
def read(n):
 return [[{i:Q(z)for i,z in W}for W in T]for T in json.loads(Path(n).read_text())['formula']]
def get(V,i,h):return [V[i][h].get(j,0)for j in range(36)]
def data(V,J):
 X={}
 for i in J:
    for (a,x),(b,y),(c,z)in it.product(*(U.items()for U in V[i])):
       X[a,b,c]=X.get((a,b,c),0)+x*y*z
 return {j:r for j,r in X.items()if r}
def flat(H,h):
 a,b=(h+1)%3,(h+2)%3; R=co.defaultdict(lambda:[0]*36)
 for p,v in H.items():R[p[a],p[b]][p[h]]=v
 return M(list(R.values())).rank()if R else 0
def rr(T):return [next(i for i,v in enumerate(R)if v)for R in T.rref()[0].tolist()[:T.rank()]]
def compact(H):
 S=[]
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;R=co.defaultdict(lambda:[0]*36)
    for p,v in H.items():R[p[a],p[b]][p[h]]=v
    S.append(rr(M(list(R.values()))))
 return S
def cert(X,n):
 I=compact(X);d=list(map(len,I))
 if max(d)>=n:return {'flat':d}
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;k=min(d[a],d[b])
    for U in it.combinations(I[a],k):
     for V in it.combinations(I[b],k):
        Z=[M([[X.get(tuple(t if g==h else i if g==a else j for g in range(3)),0)for j in V]for i in U])for t in I[h]]
        for x in range(1,5):
            R=sum((x**j*A for j,A in enumerate(Z)),M(k,k))
            if not R.det():continue
            R=R.inv();A=[T*R for T in Z]
            F=[list(map(int,e))for e in __import__('sympy').eye(len(A)).tolist()]+[[k**j for j in range(len(A))]for k in range(2,7)]
            B0=[sum((m*T for m,T in zip(v,A)),M(k,k))for v in F]
            for i,j in it.combinations(range(len(B0)),2):
               q=(B0[i]*B0[j]-B0[j]*B0[i]).rank()
               if k+(q+1)//2>=n:return {'shape':d,'h':h,'U':U,'V':V,'reference_moment':x,'pair':[F[i],F[j]],'commutator_rank':q}
 raise AssertionError((n,d))
def main():
 S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 G=json.loads(Path('FMM-A1726-reciprocal-seed-one-plus-frontier-result.json').read_text())
 D=json.loads(Path('FMM-A1728-reciprocal14-exact-strassen-tail-replay-result.json').read_text())['physical']
 rank=lambda h,J:M([get(S,i,h)for i in J]).rank()if J else 0
 for I in P:
    assert max(flat(data(S,I),h)for h in range(3))==len(I)
 O={tuple(A['packets']):A for A in G['peels']}
 counts=co.Counter();result=[]
 for I,L in G['closures']:
    K=[list(P[i])for i in I];Z=tuple(sorted(it.chain.from_iterable(K)));steps=[]
    # Same deterministic global scalar criterion, alternate engine exact rank increments.
    while Z:
       p=[rank(h,Z)for h in range(3)]
       i=next((i for i in Z if sum(rank(h,tuple(j for j in Z if j!=i))<p[h]for h in range(3))>=2),None)
       if i is not None:
          Z=tuple(j for j in Z if j!=i)
          K=[[j for j in I if j!=i]for I in K];K=[U for U in K if U]
          steps.append('scalar');continue
       k0=next((I for I in K if all(rank(h,I)+rank(h,[j for j in Z if j not in I])==p[h]for h in range(3))),None)
       if k0 is None:break
       V=data(S,k0);assert len(k0)<=3 and max(flat(V,h)for h in range(3))==len(k0)
       K.remove(k0);Z=tuple(j for j in Z if j not in k0);steps.append('direct')
    if not Z:
       assert tuple(I)not in O;counts['empty']+=1
       continue
    assert tuple(Z)==tuple(O[tuple(I)]['literal'])
    n=len(Z)
    if n==14:
       assert any(tuple(z['indices'])==Z for z in D)
       counts['A1729']+=1;continue
    q=cert(data(S,Z),n);result.append(dict(Z=Z,certificate=q));counts[str(n)]+=1
 print('independently replayed exact counts',dict(counts),flush=True)
 with Path('FMM-A1733-reciprocal-one-plus-exact-rank-replay-result.json').open('x')as file:json.dump(dict(tally=counts,marginal_packets=len(P),small=result),file,indent=2)
if __name__=='__main__':main()
