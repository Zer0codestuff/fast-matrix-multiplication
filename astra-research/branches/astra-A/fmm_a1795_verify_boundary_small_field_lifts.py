"""Verify good reduction of the physical two-exterior ports and all quotient rows."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,json
from flint import nmod_mat as M
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1789_binary_paired_quotient_planes import cfg
from fmm_a1791_ternary_pair_plane_profiles import gf3,add,reduce,dyad,proj,projective
def r(V,p):
 if not V:return 0
 return M([[int(x.numerator)*pow(int(x.denominator),-1,p)%p for x in U]for U in V],p).rank()
def dense(V):
 return [V.get(i,Q(0))for i in range(36)]
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 W=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text())
 R=[]
 for z,F in zip(E,W):
    I=[i for i in F['full_I']if i not in z['I']];h=z['axis'];i,j=z['ordered']
    a={i:Q(q)for i,q in enumerate(z['within_a'])if Q(q)}
    K,M0,b,c,n,m=cfg(S,I,h,a,i,j)
    for p in (2,3):
       # Choose the old B on which i is inside and j outside.
       B=[k for k in range(3)if k!=h]
       u=next(k for k in B if r([dense(S[t][k])for t in I+[i]],p)==r([dense(S[t][k])for t in I],p))
       v=next(k for k in B if k!=u)
       assert [r([dense(S[t][k])for t in I],p) for k in (h,u,v)]==[8,6,4]
       assert r([dense(S[t][u])for t in I+[j]],p)==7 and r([dense(S[t][v])for t in I+[i]],p)==5
       assert r([dense(S[t][v])for t in I+[j]],p)==4 and r([dense(S[t][h])for t in I+[i,j]],p)==9
       assert r([dense(S[t][h])for t in I]+[dense(a)],p)==8 and r([dense(a)],p)==1
       assert r([[X.get(l,Q(0))for l in range(n*m)]for X in K],p)==7
    A={}
    for X in K:add(A,gf3(X,n*m))
    P=co.defaultdict(list)
    for b0,c0 in it.product(projective(n),projective(m)):
       w=dyad(b0,c0,m);P[proj(reduce(A,w))].append(w)
    B=P[(0,0)]
    R0={}
    for X in B:add(R0,X)
    q0=len(R0);q1=q0
    for v,U in P.items():
       if v==(0,0):continue
       R0={}
       for X in (*B,*U):add(R0,X)
       q1=max(q1,len(R0))
    assert q0<7 and q1<8
    print(z['I'],'good mod 2/3','F3 quotient dimensions 0/1 rank max',q0,q1,flush=True)
    R.append(dict(I=z['I'],odd_zero=q0,odd_one=q1))
 with Path('FMM-A1795-boundary-small-field-lifts-verified-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
