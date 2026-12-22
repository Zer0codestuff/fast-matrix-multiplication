"""Odd-characteristic analogue: quotient profiles with a high multiplicity point."""
from pathlib import Path
import collections as co,itertools as it,time,json
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1789_binary_paired_quotient_planes import cfg
from fmm_a1759_sharp_rational_two_plus_frontier import add3,sub3,bit3
def dotbit(A,B,m):
 x=y=0
 for i in range(A.bit_length()):
    q=1<<i
    if A&q:x|=B<< (i*m)
 return x
def proj(V):
 if not (V[0]|V[1]):return (0,0)
 k=(V[0]|V[1])&-(V[0]|V[1])
 return V if V[0]&k else V[::-1]
def reduce(P,V):
 for k,U in P.items():
    if V[0]&k:V=sub3(V,U)
    elif V[1]&k:V=add3(V,U)
 return V
def add(P,V):
 V=reduce(P,V)
 if not (V[0]|V[1]):return
 k=(V[0]|V[1])&-(V[0]|V[1])
 P[k]=V if V[0]&k else V[::-1]
def gf3(V,N):return bit3([V.get(i,Q(0))for i in range(N)])
def projective(n):
 for V in it.product(range(3),repeat=n):
    if next((a for a in V if a),0)!=1:continue
    yield bit3(list(map(Q,V)))
def dyad(a,b,d):
 x=dotbit(a[0],b[0],d)|dotbit(a[1],b[1],d)
 y=dotbit(a[0],b[1],d)|dotbit(a[1],b[0],d)
 return (x,y)
def calc(K,n,d):
 P={}
 for X in K:add(P,gf3(X,n*d))
 assert len(P)==7
 F=co.defaultdict(list)
 for a,b in it.product(projective(n),projective(d)):
    V=dyad(a,b,d);q=proj(reduce(P,V));F[q].append(V)
 bag0=F[(0,0)]
 D=sorted(k for k in F if k!=(0,0))
 C=co.Counter();high=[k for k in D if len(F[k])>1]
 assert len(bag0)+4<9 # at least one coset multiplicity >1 is necessary
 print('profile start',len(bag0),len(D),len(high),dict(co.Counter(map(len,F.values()))),flush=True)
 start=time.monotonic();wins=[];maxprofile=0;cells=set()
 for p in high:
    for q in D:
       if p==q:continue
       r=proj(add3(p,q));s=proj(sub3(p,q));I=[p,q,r,s]
       if any(z<p and len(F.get(z,()))>1 for z in I if z!=p):continue
       if any(z<q and z in F for z in I if z!=p):continue
       C['lines']+=1
       n=len(bag0)+sum(len(F.get(z,()))for z in I)
       if n<9:continue
       C['ample_occupancy']+=1;G={}
       for V in bag0:add(G,V)
       for z in I:
          for V in F.get(z,()):add(G,V)
       maxprofile=max(maxprofile,len(G))
       if len(G)==9:
          C['rank_nine']+=1
          if len(wins)<20:wins.append(dict(cosets=I,rankone=[*bag0,*(V for z in I for V in F.get(z,()))]))
    if time.monotonic()-start>96:
       C['partial']=1;break
 return dict(zero=len(bag0),cosets=len(D),high=len(high),profile=dict(co.Counter(map(len,F.values()))),tally=C,maxrank=maxprofile,wins=wins)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 W=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text())
 R=[]
 for j in (0,3):
    z=E[j];p=W[j];I=[i for i in p['full_I']if i not in z['I']]
    a={i:Q(q)for i,q in enumerate(z['within_a'])if Q(q)}
    K,M,b,c,n,m=cfg(S,I,z['axis'],a,*z['ordered'])
    O=calc(K,n,m);R.append(dict(I=z['I'],note='two non-equivalent displayed frames',**O))
    print(z['I'],{k:v for k,v in O.items()if k!='wins'},flush=True)
    if O['tally'].get('partial'):break
 with Path('FMM-A1791-ternary-pair-plane-profiles-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
