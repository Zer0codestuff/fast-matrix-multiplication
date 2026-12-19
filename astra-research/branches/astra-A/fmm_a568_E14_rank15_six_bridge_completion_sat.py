"""Full rank≤6 test for cross slices modulo the exact split nine-term pair span in E14."""
from itertools import product
from pathlib import Path
import argparse,subprocess,json,time
from fmm_a489_three_bridge_all_native_pair_cards_sat import Cnf
from fmm_a500_exact_macro_grade_dictionary_cover import or2,atmost
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal

def xor(xs):
 c=0
 for x in xs:c^=x
 return c
def word(u,w):return sum(u<<(6*j)for j in ix(w))
def span(B):
 Z={0}
 for x in B:Z|={x^y for y in Z}
 return Z

def main():
 P=argparse.ArgumentParser();P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=80);P.add_argument('--equal-dot',action='store_true');P.add_argument('--equal-bridge',action='store_true');P.add_argument('--depend',type=int,choices=[0,2],nargs='+');P.add_argument('--distinct-V',action='store_true');P.add_argument('--commutator-gap',action='store_true');P.add_argument('--depend2',type=int,choices=[0,2]);a=P.parse_args()
 L=[1,32,3855,17408,43690,49152,60942]
 def emb(z):return sum(((z>>(4*p))&15)<<(2+6*(p+2))for p in range(4))
 B=eliminate([emb(s)for s in L]+[word(1,1),word(2,2)]);D=span(B.values());assert len(B)==9
 C=[word(1,4)^word(2,8),word(1,16)^word(2,32),word(4,1)^word(8,2),word(16,1)^word(32,2)];Q=[normal(1<<p,B)for p in range(36)];T=[normal(x,B)for x in C]
 S=Cnf();F=[([S.var()for _ in range(6)],[S.var()for _ in range(4)],[S.var()for _ in range(6)])for k in range(6)]
 for z in F:
  for x in z:S.cl(*x)
 for k in range(5):
  A=F[k][0]+F[k][2]+F[k][1];B1=F[k+1][0]+F[k+1][2]+F[k+1][1];lt=False
  for x,y in zip(A,B1):lt=or2(S,S.AND(S.neg(x),y),S.AND(S.neg(S.xor([x,y])),lt))
  S.cl(lt)
 if a.distinct_V:
  for k in range(5):S.cl(*(S.xor([x,y])for x,y in zip(F[k][1],F[k+1][1])))
 if a.depend is not None:
  for axis in a.depend:
   flags=[]
   for t in range(1,64):
    q=True
    for j in range(6):q=S.AND(q,S.neg(S.xor(F[i][axis][j]for i in ix(t))))
    flags.append(q)
   S.cl(*flags)
 if a.depend2 is not None:
  flags=[]
  for t in range(1,64):
   q=True
   for j in range(6):q=S.AND(q,S.neg(S.xor(F[i][a.depend2][j]for i in ix(t))))
   flags.append(q)
  atmost(S,[S.neg(q)for q in flags],len(flags)-2)
 if a.commutator_gap:
  def depends(t,axis):
   q=True
   for j in range(len(F[0][axis])):q=S.AND(q,S.neg(S.xor(F[i][axis][j]for i in ix(t))))
   return q
  X={k:{t:depends(t,k)for t in range(1,64)if t.bit_count()>=2}for k in (0,2)}; flags=[]
  for k in (0,2):
   for t,p in X[k].items():
    if t.bit_count()>3:continue
    q=False
    for s,x in X[2-k].items():
     if s&t:q=or2(S,q,x)
    if t.bit_count()==3:q=S.AND(q,depends(t,1))
    flags.append(S.AND(p,q))
  S.cl(*flags)
 if a.equal_bridge:
  same=[]
  for k in range(5):
   q=True
   for x,y in zip(F[k][1],F[k+1][1]):q=S.AND(q,S.neg(S.xor([x,y])))
   same.append(q)
  S.cl(*same)
 G=[]
 for u,v,w in F:
  W=[S.AND(u[p],w[q])for q,p in product(range(6),repeat=2)]
  G.append({g:S.xor(W[p]for p,r in enumerate(Q)if r>>g&1)for g in range(36)if g not in B})
 for g in G[0]:
  for p,t in enumerate(T):S.zero([bool(t>>g&1)]+[S.AND(K[g],w[1][p])for K,w in zip(G,F)])
 if a.equal_dot:
  vals=[S.xor([S.AND(u[0],w[0]),S.AND(u[1],w[1])])for u,v,w in F]
  for j in range(4):S.zero([S.AND(d,z[1][j])for d,z in zip(vals,F)])
 # A putative rank15 recipe has independent WU columns; all bridge grades mod the existing nine columns are independent.
 for x in range(1,64):S.cl(*(S.xor(G[i][g]for i in ix(x))for g in G[0]))
 # Output directions of rank15 quotient by any 3-plane: at most four removed (A554); total six gives at least two active.
 for f in range(1,16):atmost(S,[S.neg(S.xor(v[p]for p in ix(f)))for u,v,w in F],4)
 f=a.out.with_suffix('.xcnf');S.write(f);status='incomplete';log='';res=None
 try:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--verb','0',str(f)],capture_output=True,text=True,timeout=a.seconds+7);log=r.stdout+r.stderr;status={10:'sat',20:'unsat'}.get(r.returncode,status)
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 a.out.with_suffix('.log').open('x').write(log)
 if status=='sat':
  W={int(t)for L in log.splitlines()if L.startswith('v ')for t in L.split()[1:]};res=[tuple(sum((v in W)<<i for i,v in enumerate(y))for y in z)for z in F]
  assert all(all(x)for x in res)
  assert rank([normal(word(u,w),B)for u,v,w in res])==6
  assert [normal(xor(word(u,w)for u,v,w in res if v>>j&1)^z,B)for j,z in enumerate(C)]==[0]*4
 data=dict(status=status,equal_dot=a.equal_dot,equal_bridge=a.equal_bridge,dependency_axis=a.depend,distinct_V=a.distinct_V,commutator_gap=a.commutator_gap,dependency2_axis=a.depend2,variables=S.n,clauses=len(S.c),xor_clauses=len(S.x),pair_span=sorted(D),target=C,witness=res,scope='Any rank15 recipe for core with exactly six outputs in E14 and pure rank9 projected remainder supplies these six bridge atoms. All 36 minimal Strassen WU spans are one orbit under independent square outer GL2 moves preserving E14 and the dot term gauge; rank2 dot WU basis made diagonal by global inner GL2. Extension equations tested exactly mod the existing nine dyads. UNSAT rules out n2=9 E14 case only; timeout no exclusion.')
 with a.out.open('x')as fp:json.dump(data,fp,indent=2);fp.write('\n')
 print(status,S.n,len(S.c),len(S.x),res,flush=True)
if __name__=='__main__':main()
