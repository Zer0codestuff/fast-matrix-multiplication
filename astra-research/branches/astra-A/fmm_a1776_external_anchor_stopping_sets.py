"""Enumerate exact external anchor stopping sets ≤3 relative to the rank30 core."""
from pathlib import Path
import collections as co,itertools as it,math,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1759_sharp_rational_two_plus_frontier import bit3,independent3
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def frame():
 _,S=read('FMM-A1538-inner-sequential-v2-3-r153.json')
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 I=set(sum(H,[]));E=[j for j in range(len(S))if j not in I];assert len(E)==123
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 W=[[residue(S[j][h],P[h])for j in E]for h in range(3)]
 return S,sorted(I),E,W
def modulo(W,p):
 D=[]
 for w in W:
    A=math.lcm(*(x.denominator for x in w.values()))
    v={k:int(x*A)for k,x in w.items()}
    g=math.gcd(*(v.values()));D.append({k:x//g for k,x in v.items()}if v else {})
 M=max(abs(v)for U in D for v in U.values())
 return D,M
def mask(Q0,B,Y,J):
 S=[]
 for k,i in enumerate(J):
    if not Q0[i]:S.append(k)
 G=co.defaultdict(list)
 for k,i in enumerate(J):
    if Q0[i]:G[Q0[i]].append(k)
 for I in G.values():
    if len(I)>1:S+=I
 if len(G)==len(J)==3:
    v=[B[i]for i in J]
    if not independent3(v,[],3):
       _,dd=dependencies([Y[i]for i in J])
       if dd:
          assert len(dd)==1 and len(dd[0])==3
          return 7
 return sum(1<<k for k in S)
def main():
 S,I,E,V=frame()
 Q0=[[(m.ray(W)if W else ())for W in X]for X in V]
 V1=[modulo(W,3)[0]for W in V]
 B=[[bit3([Q(W.get(i,0))for i in range(36)])for W in X]for X in V1]
 C=[];allsets=[]
 for z in (2,3):
    R=[];H=co.Counter()
    for J in it.combinations(range(len(E)),z):
       a=mask(Q0[0],B[0],V1[0],J);b=mask(Q0[1],B[1],V1[1],J)
       if (a|b)!=(1<<z)-1:continue # a slot must be in at least one of the first two non-coloop sets
       c=mask(Q0[2],B[2],V1[2],J)
       if ((a&b)|(a&c)|(b&c))!=(1<<z)-1:continue
       K=[E[i]for i in J];R.append([K,[a,b,c]])
       H['nonpeel']+=1
       if not any(set(X).issubset(K)for X in allsets):H['minimal_nonpeel']+=1
    print(z,dict(H),R[:12],flush=True);C.append(dict(k=z,counts=H,sets=R))
    allsets += [K for K,U in R]
 with Path('FMM-A1776-external-anchor-stopping-sets-result.json').open('x')as file:json.dump(dict(active=I,external=E,tally=C),file,indent=2)
if __name__=='__main__':main()
