"""Rank13 feasibility for one deleted output direction of type rank1/2/3 in the 3×2×3 core."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,collections
from fmm_a489_three_bridge_all_native_pair_cards_sat import Cnf
from fmm_a500_exact_macro_grade_dictionary_cover import atmost,or2
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a486_macro_native_bridge_overlap_algebra import quotient

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def ands(S,L):
 z=True
 for w in L:z=S.AND(z,w)
 return z

def ors(S,L):
 z=False
 for w in L:z=or2(S,z,w)
 return z

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--out-rank',type=int,choices=[1,2,3],required=True);p.add_argument('--seconds',type=int,default=80);p.add_argument('--slice-level',type=int,choices=[0,1,2],default=1);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(z)for z in d['cores'][3]['canonical_slots']];x=sum(1<<(4*i)for i in range(a.out_rank));dims=[6,8,6];M=[(1<<(2*i+k),quotient(1<<(3*i+j),x),1<<(2*j+k))for i,j,k in product(range(3),range(3),range(2))];
 def coeff(Q):return xor(sum(1<<(48*i+6*j+k)for i,j,k in product(ix(u),ix(v),ix(w)))for u,v,w in Q)
 E=coeff(M);assert E==coeff([(u,quotient(v,x),w)for u,v,w in T]);S=Cnf();F=[[[S.var()for _ in range(m)]for m in dims]for _ in range(13)];
 for U,V,W in F:
  for z in (U,V,W):S.cl(*z)
 for i in range(12):
  # Strict total ordering on WU dyads (factor pair independently labeled, valid since known quotient rank≥13).
  A=F[i][0]+F[i][2];B=F[i+1][0]+F[i+1][2];gt=False;eq=True
  for u,v in reversed(list(zip(A,B))):
   gt=or2(S,gt,ands(S,[eq,S.neg(u),v]));eq=S.AND(eq,S.neg(S.xor([u,v])));
  S.cl(gt)
 for i,k in product(range(6),repeat=2):
  A=[S.AND(U[i],W[k])for U,V,W in F];
  for j in range(8):
   B=[S.AND(t,X[1][j])for t,X in zip(A,F)];S.zero([bool(E>>(48*i+6*j+k)&1)]+B)
 # Extend with the two rank-one atoms for the deleted elementary output, then apply certified native escape distance.
 Native={(u,w)for u,v,w in T}|{(40,63)};pivot=x.bit_length()-1;j0=pivot//3;i0=pivot%3;assert i0==j0;fixed=[(1<<(2*i0+k),1<<(2*j0+k))for k in range(2)];extoutside=2-sum(q in Native for q in fixed);need=8-extoutside;out=[]
 for U,V,W in F:
  r=[ands(S,[v if u>>i&1 else S.neg(v) for i,v in enumerate(U)]+[v if w>>i&1 else S.neg(v)for i,v in enumerate(W)])for u,w in Native];out.append(S.neg(ors(S,r)))
 atmost(S,[S.neg(z)for z in out],13-need)
 if a.slice_level:
  for k in range(3):
   i,j=[x for x in range(3)if x!=k];
   for s in range(1,1<<dims[k]):
    B=[0]*dims[i];
    for t in M:
     if (t[k]&s).bit_count()%2:
      for p in ix(t[i]):B[p]^=t[j]
    r=rank(B)
    if r< (4 if a.slice_level==1 else 2):continue
    A=[S.xor(X[k][p]for p in ix(s))for X in F];atmost(S,[S.neg(z)for z in A],len(F)-r)
 f=a.out.with_suffix('.xcnf');S.write(f);status='incomplete';log='';res=None
 try:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--verb','0',str(f)],capture_output=True,text=True,timeout=a.seconds+7);log=r.stdout+r.stderr;status={10:'sat',20:'unsat'}.get(r.returncode,status)
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 with a.out.with_suffix('.log').open('x')as fp:fp.write(log)
 if status=='sat':
  W={int(t)for L in log.splitlines()if L.startswith('v ')for t in L.split()[1:]};res=[tuple(sum((v in W)<<i for i,v in enumerate(y))for y in z)for z in F];assert all(all(x)for x in res) and coeff(res)==E
  pivot=x.bit_length()-1;
  def inv(q):return (q&((1<<pivot)-1))|((q>>pivot)<<(pivot+1))
  R=[(u,inv(v),w)for u,v,w in res]+[(u,x,w)for u,w in fixed];
  # Recover the exact rank15 full tensor by choosing the elementary-output functional used for the projection.
  # The quotient's pivot is the last diagonal coordinate in x; missing matrix is that elementary slice.
  assert sum(1 for u,v,w in R if (u,w)not in Native)>=8
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),output_rank=a.out_rank,output=x,variables=S.n,clauses=len(S.c),xor_clauses=len(S.x),slice_level=a.slice_level,status=status,scheme=res,scope='Full factor SAT for exactly 13 terms on the 6×8×6 quotient; independent pair ordering, true support contraction-rank bounds, and native-escape constraint by extending with the two fixed elementary slice products. Exact rank13 positives re-expand, timeouts not exclusions.'),fp,indent=2);fp.write('\n')
 print(a.out_rank,status,S.n,len(S.c),len(S.x),flush=True)
if __name__=='__main__':main()
