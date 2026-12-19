"""Find a full rank11 rectangular binary algorithm containing a previously absent dyad orbit."""
from pathlib import Path
from itertools import product,combinations
import argparse,subprocess,json
from fmm_a489_three_bridge_all_native_pair_cards_sat import Cnf
from fmm_a500_exact_macro_grade_dictionary_cover import or2
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a550_rank10_exceptional_factors_and_tight_support import atleast
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def main():
 P=argparse.ArgumentParser();P.add_argument('out',type=Path);P.add_argument('orbit',choices=['orthogonal-rankone','left-two-right-one']);P.add_argument('--seconds',type=int,default=60);a=P.parse_args()
 D=[4,6,6];T=[(1<<(2*i+t),1<<(3*i+j),1<<(2*j+t))for i,j,t in product(range(2),range(3),range(2))]
 b0=(1,2)if a.orbit=='orthogonal-rankone'else(9,1)
 S=Cnf();F=[[[S.var()for _ in range(m)]for m in D]for _ in range(10)]
 Z=[[bool(b0[0]>>j&1)for j in range(4)],[S.var()for _ in range(6)],[bool(b0[1]>>j&1)for j in range(6)]]
 for z in F+[Z]:
  for w in z:S.cl(*w)
 for k in range(9):
  X=F[k][0]+F[k][2];Y=F[k+1][0]+F[k+1][2];lt=False
  for x,y in zip(X,Y):lt=or2(S,S.AND(S.neg(x),y),S.AND(S.neg(S.xor([x,y])),lt))
  S.cl(lt)
 for z in F:S.cl(*(S.xor([u,v])for u,v in zip(z[0]+z[2],Z[0]+Z[2])))
 F.append(Z)
 E=coeff(T,*D)
 for i,p in product(range(4),range(6)):
  A=[S.AND(U[i],W[p])for U,V,W in F]
  for j in range(6):S.zero([bool(E[p]>>(6*i+j)&1)]+[S.AND(x,z[1][j])for x,z in zip(A,F)])
 for d in range(3):
  i,j=[x for x in range(3)if x!=d]
  for f in range(1,1<<D[d]):
   A=[0]*D[i]
   for z in T:
    if (f&z[d]).bit_count()%2:
     for o in ix(z[i]):A[o]^=z[j]
   B=[sum(((row>>o)&1)<<k for k,row in enumerate(A))for o in range(D[j])]
   q=rank(A);assert q and q==rank(B)
   Y=[S.xor(z[d][b]for b in ix(f))for z in F]
   S.cl(atleast(S,Y,q));enough=atleast(S,Y,q+1)
   for e,L in [(i,B),(j,A)]:
    annih=[]
    for alpha in range(1,1<<D[e]):
     if all(not((alpha&z).bit_count()%2)for z in L)and rank(annih+[alpha])>len(annih):annih.append(alpha)
    assert len(annih)==D[e]-q
    for alpha in annih:
     for z,y in zip(F,Y):S.cl(enough,S.neg(y),S.neg(S.xor(z[e][b]for b in ix(alpha))))
 f=a.out.with_suffix('.xcnf');S.write(f);status='incomplete';log='';res=None
 try:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--verb','0',str(f)],capture_output=True,text=True,timeout=a.seconds+7);log=r.stdout+r.stderr;status={10:'sat',20:'unsat'}.get(r.returncode,status)
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 a.out.with_suffix('.log').open('x').write(log)
 if status=='sat':
  W={int(t)for L in log.splitlines()if L.startswith('v ')for t in L.split()[1:]};res=[tuple(sum((v if type(v)==bool else v in W)<<i for i,v in enumerate(y))for y in z)for z in F]
  assert all(all(x)for x in res)and coeff(res,*D)==E and (res[-1][0],res[-1][2])==b0
 data=dict(orbit=a.orbit,status=status,anchor=b0,witness=res,variables=S.n,clauses=len(S.c),xor_clauses=len(S.x))
 with a.out.open('x')as fp:json.dump(data,fp,indent=2);fp.write('\n')
 print(data,flush=True)
if __name__=='__main__':main()
