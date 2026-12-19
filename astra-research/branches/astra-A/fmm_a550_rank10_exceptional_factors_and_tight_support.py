"""Full binary rank<=10 SAT; modular tensor rank and rank-tight slice support are necessary."""
from pathlib import Path
from itertools import product,combinations
import argparse,subprocess,json,time
from fmm_a489_three_bridge_all_native_pair_cards_sat import Cnf
from fmm_a500_exact_macro_grade_dictionary_cover import or2
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a542_exceptional_three_output_quotient_rank11_flags import cube,K

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def coeff(T):
 return xor(sum(1<<(36*i+6*j+k)for i,j,k in product(*map(ix,z)))for z in T)

def atleast(S,Y,k):
 Q=[True]+[False]*k
 for y in Y:Q=[True]+[or2(S,Q[j],S.AND(y,Q[j-1]))for j in range(1,len(Q))]
 return Q[-1]

def main():
 p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('E',nargs=3,type=int);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
 M=cube(a.E);T=coeff(M);D=[6]*3;S=Cnf()
 F=[[[S.var()for _ in range(6)]for _ in range(3)]for _ in range(10)]
 live=[]
 for z in F:
  u=S.var();live.append(u)
  for Y in z:
   S.cl(-u,*Y)
   for y in Y:S.cl(u,-y)
 # A minimal solution has distinct WU dyads (otherwise merge). Inactive copies are zero, sorted first.
 for k in range(9):
  A=F[k][0]+F[k][2];B=F[k+1][0]+F[k+1][2];lt=False
  for x,y in zip(A,B):lt=or2(S,S.AND(S.neg(x),y),S.AND(S.neg(S.xor([x,y])),lt))
  S.cl(-live[k+1],lt);S.cl(-live[k],live[k+1])
 for i,p in product(range(6),repeat=2):
  A=[S.AND(U[i],W[p])for U,V,W in F]
  for j in range(6):S.zero([bool(T>>(36*i+6*j+p)&1)]+[S.AND(x,z[1][j])for x,z in zip(A,F)])
 constraints=[]
 for d in range(3):
  i,j=[x for x in range(3)if x!=d]
  for f in range(1,64):
   A=[0]*6
   for z in M:
    if (f&z[d]).bit_count()%2:
     for o in ix(z[i]):A[o]^=z[j]
   B=[sum(((row>>o)&1)<<k for k,row in enumerate(A))for o in range(6)]
   q=rank(A);assert q and q==rank(B)
   Y=[S.xor(z[d][b]for b in ix(f))for z in F]
   S.cl(atleast(S,Y,q));enough=atleast(S,Y,q+1)
   for e,L in [(i,B),(j,A)]:
    annih=[]
    for alpha in range(1,64):
     if all(not((alpha&z).bit_count()%2)for z in L)and rank(annih+[alpha])>len(annih):annih.append(alpha)
    assert len(annih)==6-q
    for alpha in annih:
     for z,y in zip(F,Y):S.cl(enough,S.neg(y),S.neg(S.xor(z[e][b]for b in ix(alpha))))
   constraints.append([d,f,q])
 # Weight two minimal slices in the output mode intersect in disjoint index pairs.
 A=[(f,[S.xor(z[1][b]for b in ix(f))for z in F])for d,f,q in constraints if d==1 and q==2]
 for (a0,X),(b0,Y) in combinations(A,2):
  gx,gy=atleast(S,X,3),atleast(S,Y,3)
  for x,y in zip(X,Y):S.cl(gx,gy,S.neg(x),S.neg(y))
 f=a.out.with_suffix('.xcnf');S.write(f)
 start=time.monotonic();status='incomplete';log='';res=None
 try:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--verb','0',str(f)],capture_output=True,text=True,timeout=a.seconds+7);log=r.stdout+r.stderr;status={10:'sat',20:'unsat'}.get(r.returncode,status)
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 with a.out.with_suffix('.log').open('x')as fp:fp.write(log)
 if status=='sat':
  W={int(t)for L in log.splitlines()if L.startswith('v ')for t in L.split()[1:]};res=[tuple(sum((v in W)<<i for i,v in enumerate(y))for y in z)for z in F];res=[z for z in res if any(z)];assert all(all(x)for x in res) and coeff(res)==T
 data=dict(E=a.E,status=status,scheme=res,variables=S.n,clauses=len(S.c),xor_clauses=len(S.x),elapsed=time.monotonic()-start,scope='Full variable rank at most 10, inactive slots zero, sorted distinct WU dyads, known contraction ranks and support containment when tight. Two different tight output weight-2 slices cannot share an active index: elementary left/right outer lines both fixed by its WU dyad.')
 with a.out.open('x')as fp:json.dump(data,fp,indent=2);fp.write('\n')
 print(data,flush=True)
if __name__=='__main__':main()
