"""Re-derive three physical charges and interrogate the projected contact in all six cases."""
from pathlib import Path
import itertools as it,json
from flint import fmpq as Q,fmpq_mat as M
def data(f):
 O=json.loads(Path(f).read_text())['formula']
 return [[[Q(dict(W).get(j,'0'))for j in range(36)]for W in X]for X in O]
def get(V,i,h):return V[i][h]
def tp(V):
 H={}
 for X in V:
    G=[[(i,v)for i,v in enumerate(W)if v]for W in X]
    for (i,u),(j,v),(k,w) in it.product(*G):H[i,j,k]=H.get((i,j,k),0)+u*v*w
 return {j:r for j,r in H.items()if r}
def rank(A):
 return M(A).rank()if A else 0
def spans(A,v):
 return rank([*A,v])==rank(A)
V=data('FMM-A1457-full-r153-core-variant-0.json')
assert len(V)==153
B=[list(dict.fromkeys(tuple(A[h]) for A in V[132:]))for h in range(3)]
B=[M([list(u)for u in X]).rref()[0].tolist()[:13]for X in B]
assert [rank(U)for U in B]==[13]*3
S=['FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1538-inner-sequential-v2-3-r153.json','FMM-A1542-isolated-expansion-0-r153.json']
W=[data(f)[132:]for f in S]
CT=tp(V[132:])
assert all(tp(F)==CT for F in W)
def search(I,K=((),(),()),hist=()):
 E=[[get(V,i,h)for i in K[h]]for h in range(3)]
 D=[B[h]+E[h]for h in range(3)]
 assert [rank(A)for A in D]==[13+len(a)for a in K]
 if any(spans(E[h],get(V,i,h))for i in I for h in range(3)):return
 if len(I)<=1:
    yield I,K,hist,D,E
    return
 for i in I:
    J=tuple(j for j in I if j!=i)
    for h in range(3):
       if spans(D[h]+[get(V,j,h)for j in J],get(V,i,h)):continue
       for g in range(3):
          if g==h or spans(D[g],get(V,i,g)):continue
          L=tuple((*K[t],i)if t==g else K[t]for t in range(3))
          yield from search(J,L,(*hist,(i,h,g)))
R=[]
J=json.loads(Path('FMM-A1703-outer-anchor-clean-pin-walk-result.json').read_text())
for N in J[-1]['cases']:
 if N['walk']is not None:continue
 I=tuple(N['I']);D=[]
 for A,K,H,Marg,Ext in search(I):
    assert len(A)==1
    i=A[0];F=V[i]
    out=[h for h in range(3)if not spans(Marg[h],F[h])]
    assert len(out)==1
    h=out[0]
    hits=[]
    for f,X in zip(S,W):
       for j,U in enumerate(X):
          if all(spans([*Ext[g],U[g]],F[g])for g in range(3)if g!=h):hits.append([f,j])
    # Choose the canonical projection sending C's exact marginal to itself and quotient K.
    # An external factor is not assigned any arbitrary inner lift until a contact is certified.
    D.append(dict(path=H,left=i,out=h,hits=hits))
 assert D and all(len(U['path'])==3 for U in D)
 H=[U for U in D if U['hits']]
 print(I,'three-pin walks',len(D),'with verified quotient contact',len(H),flush=True)
 if H:print(H[0],flush=True)
 R.append(dict(I=I,walks=D))
with Path('FMM-A1706-six-exceptions-projected-contact-and-walks-result.json').open('x')as file:json.dump(R,file,indent=2)
