"""Independent finite-field replay of the full 9×7×5 tangent exclusions."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def eliminate(A):
 P=[]
 for x in A:
    for y in P:x=min(x,x^y)
    if x:P.append(x);P.sort(reverse=True)
 return P
def norm(P,x):
 for y in P:x=min(x,x^y)
 return x
def dyad(a,b):return sum(b<<(i*5)for i in range(7)if (a>>i)&1)
def pack(W):
 out=0
 for (i,j),q in W.items():
    assert q.denominator%2;i0=i*5+j
    if q.numerator%2:out|=1<<i0
 return out
def main():
 S,_,_,_=frame();D=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text());R=[]
 for A in D:
    F=tensor([S[i]for i in A['full_I']])
    I=marginal_pivots(F)
    p,q,r=[next(h for h in range(3)if len(I[h])==k)for k in (9,7,5)]
    U=[dict(zip(X,range(len(X))))for X in I];Z=[{}for _ in range(9)]
    for T,y in F.items():
       if all(T[h]in U[h]for h in range(3)):Z[U[p][T[p]]][U[q][T[q]],U[r][T[r]]]=y
    S0=eliminate(map(pack,Z));assert len(S0)==9
    M=co.defaultdict(list);UV={}
    for u,v in it.product(range(1,128),range(1,32)):
       x=dyad(u,v);UV[x]=(u,v);M[norm(S0,x)].append(x)
    N=M[0]
    assert len(N)==4
    J=sorted(v for v in M if v)
    C=co.Counter();cases=[]
    for p0 in (v for v in J if len(M[v])>1):
       for q0 in J:
          if p0==q0:continue
          z=p0^q0
          L=sorted((p0,q0,z))
          if p0!=next(v for v in L if len(M.get(v,()))>1):continue
          if q0!=next(v for v in L if v!=p0 and v in M):continue
          V=N+M[p0]+M[q0]+M.get(z,[])
          if len(V)<9:continue
          W=eliminate(V)
          assert len(W)<=9
          if len(W)<9:continue
          K=eliminate(S0+W);assert len(K)==11
          C['critical']+=1
          for v in V:
             C['ports']+=1
             a,b=UV[v]
             T=eliminate([dyad(1<<j,b)for j in range(7)]+[dyad(a,1<<j)for j in range(5)])
             diff=len(eliminate([norm(W,x)for x in T]))-len(eliminate([norm(K,x)for x in T]))
             assert diff<=1
             if not diff:continue
             # Solve K-residues with provenance in the actual tangent.
             E={}
             for x in T:
                y=norm(K,x);w=x
                while y:
                   t=y.bit_length()-1
                   if t not in E:E[t]=(y,w);break
                   z,a0=E[t];y^=z;w^=a0
             for u in range(1,128):
                if u==a or (u^a)<u:continue
                for c in range(1,32):
                   if c==b or (c^b)<c:continue
                   q=dyad(u,b)^dyad(a,c)
                   if norm(K,q)or not norm(W,q):continue
                   C['midports']+=1
                   Q0=eliminate(W+[q]);x=dyad(u,c);y=norm(K,x)
                   while y:
                      t=y.bit_length()-1
                      if t not in E:break
                      z,a0=E[t];y^=z;x^=a0
                   if not y:
                      C['corner_in_span']+=1
                      assert not norm(Q0,x)
          cases.append([p0,q0,z])
    assert max(len(eliminate(N+M[v]))for v in J)==7
    assert C['critical']==44 and C['ports']==446
    print(A['I'],dict(C),flush=True);R.append(dict(I=A['I'],counts=C,critical_lines=cases))
 with Path('FMM-A1810-independent-curvature-port-replay-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
