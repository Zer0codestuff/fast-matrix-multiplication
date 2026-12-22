"""Different, independent polynomial/bit replay of width 12 and F2 quotient 10."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,json
from flint import fmpq_mat
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1789_binary_paired_quotient_planes import cfg
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
def wedge(Y,d,h):
 u,v=(h+1)%3,(h+2)%3;n=d[h]
 K={p:i for i,p in enumerate(it.combinations(range(n),2))}
 W=[[Q(0)]*(d[u]*n)for _ in range(len(K)*d[v])]
 for x,z in Y.items():
    i,j,k=x[h],x[u],x[v]
    for s in range(n):
       if s!=i:W[K[tuple(sorted((i,s)))]*d[v]+k][s*d[u]+j]+=z*(1 if i<s else -1)
 return fmpq_mat([[str(z)for z in R]for R in W]).rref()[1]
def matbits(Q):return sum(1<<i for i,z in Q.items()if z.numerator%2 and z.denominator%2)
def binary(K,n,m):
 B=[]
 for Z in K:
    W=matbits(Z)
    for X in B:W=min(W,W^X)
    if W:B.append(W);B.sort(reverse=True)
 D=co.defaultdict(list)
 for u,v in it.product(range(1,1<<n),range(1,1<<m)):
    y=sum(v<<(m*i)for i in range(n)if u>>i&1)
    z=y
    for X in B:z=min(z,z^X)
    D[z].append(y)
 L=sorted(k for k in D if k)
 # For two independently represented cosets, the residual span is one of
 # exactly these lines over F2; no sparse caching assumptions.
 C=co.Counter();xx=[0,0,0];nn=0;maxrank=0
 rank=lambda a:len(elim(a))
 c0=len(D[0])
 for p in L:xx[1]=max(xx[1],rank(D[0]+D[p]))
 for p,q in it.combinations(L,2):
    r=p^q
    if r in D and r<q:continue
    V=D[0]+D[p]+D[q]+D.get(r,[]);xx[2]=max(xx[2],len(V));nn+=1
    C[len(V)]+=1
    if len(V)>maxrank:maxrank=max(maxrank,rank(V))
 xx[0]=rank(D[0])
 assert xx[0]<7 and xx[1]<8 and maxrank<9
 return dict(quotient_dim=len(B),zero_coset_size=c0,coset_hist=dict(co.Counter(map(len,D.values()))),planes=nn,max=xx,maxrank=maxrank,plane_hist=dict(C))
def elim(A):
 B=[]
 for z in A:
    for x in B:z=min(z,z^x)
    if z:B.append(z);B.sort(reverse=True)
 return B
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 W=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text())
 R=[]
 for z,p in zip(E,W):
    assert z['I']==p['I']
    I=[i for i in p['full_I']if i not in z['I']]
    h=z['axis'];u,v=z['ordered']
    a={i:Q(q)for i,q in enumerate(z['within_a'])if Q(q)}
    J0=tensor([S[i]for i in p['full_I']]);T,d=compact(J0);e=wedge(T,d,d.index(5))
    Q0=pivots([a]);V=[[residue(U,Q0)if k==h else U for k,U in enumerate(S[i])]for i in I]
    W0,dd=compact(tensor([A for A in V if all(A)]));f=wedge(W0,dd,dd.index(4))
    assert e==41 and f==25
    K,M,b,c,n,m=cfg(S,I,h,a,u,v)
    assert all(u.denominator%2 for X in K for u in X.values())
    H=binary(K,n,m);assert H['quotient_dim']==7
    print(z['I'],e,f,H,flush=True)
    R.append(dict(I=z['I'],exact_wedge12=e,exact_wedge10quotient=f,binary=H))
 with Path('FMM-A1790-exact-boundary-wedge-and-binary-replay-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
