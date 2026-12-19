"""Exact simultaneous-diagonalization scout on each E83 packet."""
import json
from pathlib import Path
from itertools import combinations
from random import Random
from flint import fmpq,fmpq_mat
from E80_smirnov_336_exact_flip import native
P=Path(__file__).parent
def run():
  shp,T,_=native(22)
  # This is needed for the determinant-identically-zero case: the packet itself
  # must have both B and C flattenings full, not only the listed factor vectors.
  pair_ranks=[]
  for a,b in combinations((1,2,3),2):
     pair_ranks.append(fmpq_mat([[x*y for x in t[a]for y in t[b]]for t in T]).rank())
  assert pair_ranks==[40]*3
  C=json.loads((P/'E83-smirnov-336-exact-short-circuits.json').read_text())['all_mode_deficient_subsets']
  rng=Random(62011)
  rows=[]
  for t in C:
    ids=t['ids'];r=len(ids)-1
    assert t['span'][1]==t['span'][2]==r
    H=[]
    for j in (2,3):
       # Work in r original coordinates independent when restricted to the factor span.
       db=[tuple(T[l][j][h] for l in ids)for h in range(len(T[0][j]))]
       w=[]
       for v in db:
          if fmpq_mat(w+[v]).rank()>len(w):w.append(v)
          if len(w)==r:break
       H.append(w)
    B,C=H
    keep=[tuple(j for j in range(len(ids)) if fmpq_mat([[v[k]for k in range(len(ids))if k!=j]for v in N]).det())for N in H]
    if not set(keep[0])&set(keep[1]):
       rows.append(dict(**t,status='exact rank critical, determinant identically zero',independent_omissions=keep));continue
    L=[fmpq_mat([[sum(fmpq(str(T[u][0]))*T[u][1][i]*b[j]*c[j]for j,u in enumerate(ids))for c in C]for b in B])
       for i in range(len(T[0][1]))]
    L=[x for x in L if x != fmpq_mat(r,r)]
    S=None
    for z in range(len(L)+40):
       a=[int(j==z)for j in range(len(L))]if z<len(L)else[rng.randrange(-4,5)for _ in L]
       S=sum((w*q for w,q in zip(L,a) if q),fmpq_mat(r,r))
       if S.det():break
    else:
       rows.append(dict(**t,status='no invertible slice found'));continue
    D=[c*S.inv()for c in L]
    for i,j in combinations(range(len(L)),2):
       K=D[i]*D[j]-D[j]*D[i]
       if K != fmpq_mat(r,r):
          for a0,b0 in [(u,v)for u in range(r)for v in range(r)]:
             if K[a0,b0]:break
          rows.append(dict(**t,status='exact rank critical',commutator=[i,j,a0,b0,str(K[a0,b0])]))
          break
    else: rows.append(dict(**t,status='commuting - check joint diagonalizability'))
  J={}
  for v in rows:J[v['status']]=J.get(v['status'],0)+1
  (P/'E85-SMIRNOV-336-PACKETS-EXACT.json').write_text(json.dumps(dict(pair_ranks=pair_ranks,histogram=J,results=rows),indent=2)+'\n')
  print(J)
if __name__=='__main__':run()
