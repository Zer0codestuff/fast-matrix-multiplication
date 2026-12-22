"""Full F2 test of one two-pole collision + seven regular products.
A tangent slice space lives in rank-one dyads plus one tangent matrix."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1789_binary_paired_quotient_planes import cfg,bits,add,drop,dyad
def elimination(V):
 E={}
 for u in V:add(E,u)
 return E
def test(K,n,m):
 B=elimination(map(bits,K));assert len(B)==7
 F=co.defaultdict(list);D0={}
 for u,v in it.product(range(1,1<<n),range(1,1<<m)):
    y=dyad(u,v,m);F[drop(B,y)].append(y);D0[y]=(u,v)
 Z=F[0];L=sorted(x for x in F if x)
 T={}
 for y,(u,v)in D0.items():
    T[y]=list(elimination([dyad(1<<j,v,m)for j in range(n)]+[dyad(u,1<<k,m)for k in range(m)]).values())
 C=co.Counter();witness=[]
 for p,q in it.combinations(L,2):
    r=p^q
    if r in F and r<q:continue
    V=Z+F[p]+F[q]+F.get(r,[])
    if len(V)<8:continue
    W=elimination(V)
    if len(W)!=8:continue
    C['critical_planes']+=1
    E=elimination([*B.values(),V[-1],*V])
    assert len(E)==9 and all(drop(E,s)==0 for s in B.values())
    for y in V:
       # To be in K, a linear combination of pivot tangent generators is
       # in the kernel of projection by E. Compare dimensions mod W and E.
       s=len(elimination([drop(E,t)for t in T[y]]))
       b=len(elimination([drop(W,t)for t in T[y]]))
       C['tangent_ports_checked']+=1
       if b>s:
          C['positive_tangent_ports']+=1
          if len(witness)<20:witness.append(dict(cosets=[p,q,r],dyad=D0[y],b=b,s=s))
 print(dict(C),'examples',witness[:2],flush=True)
 return dict(tally=C,witness=witness)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 W=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text());R=[]
 for A,B in zip(E,W):
    I=[i for i in B['full_I']if i not in A['I']];a={i:Q(q)for i,q in enumerate(A['within_a'])if Q(q)}
    K,M,b,c,n,m=cfg(S,I,A['axis'],a,*A['ordered'])
    x=test(K,n,m);R.append(dict(I=A['I'],**x))
 with Path('FMM-A1800-binary-single-tangent-plus-seven-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
