"""Exact four-anchor stopping profiles; projective incidence detects circuits.
Independent F5 discovery verifies F3 combinatorics. Native rank checks follow.
"""
from pathlib import Path
import collections as co,itertools as it,math,subprocess,json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1776_external_anchor_stopping_sets import frame

def projective(H,p):
 def n(v):
  i=next((x for x in v if x),0)
  return tuple(x*pow(i,-1,p)%p for x in v) if i else ()
 W=[tuple(x%p for x in v)for v in H];F={n(v):i for i,v in enumerate(W)}
 assert len(F)==len(W) and ()not in F
 pair=co.defaultdict(list);T=set();N=len(W)
 for a,b in it.combinations(range(N),2):
  for e in range(1,p):
   v=n(tuple((x+e*y)%p for x,y in zip(W[a],W[b])))
   assert v
   pair[v].append((a,b))
   if v in F:
    c=F[v]
    assert c not in (a,b)
    T.add(tuple(sorted((a,b,c))))
 four={tuple(sorted(q+r))for P in pair.values()for q,r in it.combinations(P,2)if len(set(q+r))==4}
 four.update(tuple(sorted(q+(j,)))for q in T for j in range(N)if j not in q)
 return T,four

def circuits(V,p):
 R=co.defaultdict(list);C={n:set()for n in range(1,5)}
 for i,v in enumerate(V):
  if not v:C[1].add((i,));continue
  l=math.lcm(*(x.denominator for x in v.values()))
  w=[int(v.get(j,0)*l)for j in range(36)]
  g=math.gcd(*w)*next(1 if z>0 else -1 for z in w if z)
  R[tuple(x//g for x in w)].append(i)
 H=list(R);L=list(R.values());T,F=projective(H,p)
 U={I for I in T if M([list(H[i])for i in I]).rank()==2}
 V={I for I in F if not any(j in U for j in it.combinations(I,3)) and M([list(H[i])for i in I]).rank()==3}
 C[2]={J for S in L for J in it.combinations(S,2)}
 C[3]={tuple(sorted(j))for I in U for j in it.product(*(L[i]for i in I))}
 C[4]={tuple(sorted(j))for I in V for j in it.product(*(L[i]for i in I))}
 return C, [len(T),len(F)]

def main():
 S,I,E,V=frame()
 Q1=[circuits(v,3)for v in V];Q2=[circuits(v,5)for v in V]
 assert [r[0]for r in Q1]==[r[0]for r in Q2]
 text=''.join(' '.join(map(str,(h,k,*I)))+'\n'for h,(C,_)in enumerate(Q1)for k,L in C.items()for I in sorted(L))
 P=subprocess.run(['./fmm_a1954_four_anchor_frontier'],input=text,check=True,capture_output=True,text=True)
 print(P.stderr,flush=True)
 V=[[{j:Q(str(x))for j,x in w.items()}for w in G]for G in V]
 R=co.defaultdict(list)
 for row in P.stdout.splitlines():
  k,*Z=map(int,row.split());J=Z[:k];M0=Z[k:]
  for h,mask in enumerate(M0):
   width=M([[V[h][i].get(j,0)for j in range(36)]for i in J]).rank()
   assert mask==sum(1<<l for l,i in enumerate(J)if width==M([[V[h][t].get(j,0)for j in range(36)]for t in J if t!=i]).rank())
  R[k].append(dict(I=[E[i]for i in J],bad=M0))
 A=json.loads(Path('FMM-A1776-external-anchor-stopping-sets-result.json').read_text())['tally']
 for w in A:
  n=w['k'];assert w['sets']==[[r['I'],r['bad']]for r in R[n]]
 print('circ:',[[len(C[k])for k in range(1,5)]for C,_ in Q1],flush=True)
 with Path('FMM-A1954-four-anchor-frontier-result.json').open('x')as file:
  json.dump(dict(censuses=P.stderr,exact_circuits=[[len(C[k])for k in range(1,5)]for C,_ in Q1],F3=[r[1]for r in Q1],F5=[r[1]for r in Q2],stops=R),file,indent=2)
if __name__=='__main__':main()
