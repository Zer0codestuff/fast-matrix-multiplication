"""A2001. Complete Q test for 22 products from fixed opposite dyad unions.
Modular filter uses only envelope multiplicity with full selected flag rank.
All modular-dependent tuples and all surviving envelopes are tested exactly.
"""
from pathlib import Path
import collections as co,itertools as it,math,subprocess,json
from fractions import Fraction as Q
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1237_portal_native_shears import ray,brent,dump_tape
P=1009
def main():
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'))
 A,B=([[decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new'))
 W=tensor(A);assert W==tensor(B);S,*_=frame();R=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3
  C=co.defaultdict(dict)
  for t,z in W.items():C[t[h]][36*t[a]+t[b]]=z
  Rc=pivots(C.values());w=len(Rc);s=22-w
  pool={};blocks=co.defaultdict(list)
  for f in A+B:blocks[ray(f[h])].append(f)
  for L in blocks.values():
   for f,g in it.product(L,repeat=2):
    u,v=f[a],g[b];q=ray(outer(u,v))
    if q not in pool:pool[q]=(u,v)
  U=list(pool);D=[dict(q)for q in U]
  N=[residue(x,Rc)for x in D];K=co.defaultdict(list);J0=[]
  for i,q in enumerate(N):
   if q:K[ray(q)].append(i)
   else:J0.append(i)
  K0=[dict(z)for z in K];ct=list(map(len,K.values()))
  F=list(pivots(K0));r=len(F);assert r>s
  def mod(z):assert z.denominator%P;return z.numerator*pow(z.denominator,-1,P)%P
  # The restriction to these quotient-pivot coordinates is injective on
  # the whole rational quotient dictionary span.
  text=f'{r} {len(K0)} {s} {w+s} {len(J0)}\n'+''.join(' '.join(map(str,[ct[i],*(mod(dict(v).get(j,Q(0)))for j in F)]))+'\n'for i,v in enumerate(K0))
  P0=subprocess.run(['./fmm_a2001_KW23_quotient_flags'],input=text,check=True,capture_output=True,text=True)
  c=co.Counter();hit=None
  for line in P0.stdout.splitlines():
   ambiguity,*I=map(int,line.split());c['exact_examined']+=1;c['mod_ambiguity']+=ambiguity
   G=pivots(K0[i]for i in I)
   if len(G)!=s:c['dependent_Q']+=1;continue
   alive=[i for i,q in enumerate(N)if not residue(q,G)]
   if len(alive)<22:c['too_few_Q']+=1;continue
   R0=pivots(D[i]for i in alive)
   if any(residue(x,R0)for x in C.values()):c['subset_span_fails']+=1;continue
   assert len(R0)<=22
   Z0=[outer(*pool[U[i]])for i in alive]
   O=[None]*len(alive)
   for j,L in C.items():
    c1=coordinate_target(Z0,L);assert c1 is not None
    for i,z in c1.items():
     if O[i]is None:O[i]={}
     O[i][j]=z
   V=[]
   for i,z in zip(alive,O):
    if not z:continue
    V0=[None]*3;V0[h]=z;V0[a],V0[b]=pool[U[i]]
    V.append(V0)
   assert len(V)<=22 and tensor(V)==W
   T=[f for j,f in enumerate(S)if j not in set(Z['moved_old'])]+V
   assert len(T)<=152 and brent(T)==46656
   hit=dict(axis=h,rank=len(T),core=len(V),flag_support=I)
   dump_tape(f'FMM-A2001-KW-true-six-square-r{len(T)}.json',T,hit.copy())
   print('VERIFIED',hit,flush=True)
   break
  q=dict(axis=h,target=w,dictionary=len(D),quotient=r,flags=len(K0),target_extra=s,
         cxx=P0.stderr.strip(),exact=c,answer=hit)
  R.append(q);print(q,flush=True)
  if hit:break
 with Path('FMM-A2001-KW23-exact-dictionary-frontier-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
