"""Prescreen direct local replacements using the six exact four-anchor packets."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1245_portal_jet_rank_cleanup import tensor
def bit(D):
 assert all(z.denominator==1 for z in D.values())
 return sum(1<<j for j,z in D.items()if z.numerator&1)
def pack(S):
 V=[[bit(u)for u in X]for X in S]
 D=[[sum(1<<(36*i+j)for i,j in it.product(ids(X[(h+1)%3]),ids(X[(h+2)%3]))) for h in range(3)]for X in V]
 return V,D
def ids(x):
 while x:
    t=x&-x;yield t.bit_length()-1;x^=t
def rank(V):
 P={}
 for a0 in V:
    a=a0
    while a:
       j=a.bit_length()-1
       if j not in P:P[j]=a;break
       a^=P[j]
 return len(P)
def flat(V,D,II,h):
 P={};L={}
 for i in II:
    a,b=D[i][h],V[i][h]
    while a:
      j=a.bit_length()-1
      if j not in P:P[j]=a;L[j]=b;break
      L[j]^=b;a^=P[j]
 return rank(L.values())
def exact_flat(Z):
 P=[co.defaultdict(dict)for _ in range(3)]
 for (i,j,k),v in tensor(Z).items():
    P[0][i][j,k]=v;P[1][j][k,i]=v;P[2][k][i,j]=v
 return [len(pivots(list(W.values())))for W in P]
def main():
 P=['FMM-A1457-full-r153-core-variant-0.json','FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1538-inner-sequential-v2-3-r153.json','FMM-A1542-isolated-expansion-0-r153.json']
 A=json.loads(Path('FMM-A1706-six-exceptions-projected-contact-and-walks-result.json').read_text())
 D=[]
 for fn in P:
    _,S=read(fn);assert len(S)==153
    V,W=pack(S);R=[];T=co.Counter();cnt=co.Counter()
    for Z in A:
      I=tuple(Z['I'])
      for k in (0,1,2,3):
       for H in it.combinations(range(132,153),k):
          J=I+H;N=len(J)
          if any(flat(V,W,J,h)==N for h in range(3)):continue
          T[k]+=1
          X=[S[i]for i in J]
          r=exact_flat(X)
          if max(r)==N:continue
          cnt[k]+=1;R.append(dict(I=I,H=H,dims=r))
    print(fn,'F2 survives',dict(T),'Q survives',dict(cnt),flush=True)
    D.append(dict(file=fn,mod2=dict(T),Q=dict(cnt),cases=R))
 with Path('FMM-A1707-six-four-anchor-small-joint-packages-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
