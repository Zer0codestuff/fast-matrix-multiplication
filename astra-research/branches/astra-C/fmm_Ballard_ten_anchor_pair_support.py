"""Exact search for pair anchor row+column support compatibility (d=7, rank goal9)."""
from pathlib import Path
from itertools import combinations,product
import argparse,random,json
from sympy import Matrix,symbols,Poly,QQ,groebner,sympify,expand
from sympy.polys.matrices import DomainMatrix
from flint import fmpq_mat
P=argparse.ArgumentParser();P.add_argument('--case',default='118');P.add_argument('--source',default='C-FMM-645-Ballard-case118-line-cliques.json');P.add_argument('--out',required=True);P.add_argument('--maxminors',type=int,default=300);P.add_argument('--only',default='*');a=P.parse_args()
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
D=json.loads(Path(a.source).read_text());Z=json.loads(Path('C-FMM-642-Ballard-case118-full-locus.json').read_text())[a.case][0]
Z2={'ids':Z['ids'],'mode':Z['mode'],'coords':Z['coordinates'],'dims':[len(Z['coordinates'][(Z['mode']+j)%3]) for j in range(3)]};T=reconstruction(Z2);n=len(T);r=9-n+2;assert n==7 and r==4
S=[Matrix([[sympify(k) for k in row] for row in zz]) for zz in D['spans']];rng=random.Random(648);O={}
def fmat(X):return fmpq_mat([[str(z) for z in row] for row in X.tolist()])
def rb(X):return fmat(X).rank()
def tensor(p):return sum((a0*z for a0,z in zip(p,T)),Matrix.zeros(*T[0].shape))
def samples(P):
 Y=[];d=P.cols
 for j in range(d):Y.append(P[:,j])
 for j,k in combinations(range(d),2):
  for f in (1,-1):Y.append(P[:,j]+f*P[:,k])
 for _ in range(10):Y.append(P*Matrix([rng.choice((0,-1,1)) for i in range(d)]))
 return list(dict.fromkeys(tuple(x) for x in Y if any(x)))
def norm(z,u):return Poly(z,*u,domain='QQ').monic().as_expr()
def det(M):
 DM=DomainMatrix.from_Matrix(M);return DM.domain.to_sympy(DM.det())
def test(Si,Sj,ps,qs):
 for x,y in product(ps,qs):
  if rb(Matrix.hstack(Matrix(x),Matrix(y)))<2:continue
  A,B=tensor(x),tensor(y)
  if rb(A.row_join(B))<=r and rb(A.col_join(B))<=r:
   return {'result':'compatible sample','x':list(map(str,x)),'y':list(map(str,y))}
 charts=[]
 for i,j in product(range(Si.cols),range(Sj.cols)):
  xx=symbols('a:'+str(Si.cols));yy=symbols('b:'+str(Sj.cols));varz=(*xx[i+1:],*yy[j+1:]);p=Si*Matrix([int(z==i) if z<=i else xx[z] for z in range(Si.cols)]);q=Sj*Matrix([int(z==j) if z<=j else yy[z] for z in range(Sj.cols)]);
  DD=[expand(p[k]*q[l]-p[l]*q[k]) for k,l in combinations(range(n),2)];DD=list(dict.fromkeys(z for z in DD if z))
  if not DD:charts.append([i,j,'proportional']);continue
  A,B=tensor(p),tensor(q);LR=A.row_join(B);UD=A.col_join(B)
  perms=[]
  for side,M in enumerate((LR,UD)):
   for ii,jj in product(combinations(range(M.rows),r+1),combinations(range(M.cols),r+1)):
    # Split across both anchors. A pure minor from a single rank≤3 anchor vanishes.
    dims=(A.cols if side==0 else A.rows);idx=jj if side==0 else ii
    k=sum(t<dims for t in idx)
    if k in (0,1,4,5):continue
    rows=M[list(ii),list(jj)]
    if not all(any(rows[:,z]) for z in range(r+1)) or not all(any(rows[z,:]) for z in range(r+1)):continue
    perms.append((side,ii,jj))
  rng.shuffle(perms);E=[];hit=False
  for c0,(side,ii,jj) in enumerate(perms[:a.maxminors]):
   d=expand(det((LR if side==0 else UD)[list(ii),list(jj)]))
   if not d:continue
   if d.is_number:charts.append([i,j,'constant minor',side,list(ii),list(jj),str(d)]);hit=True;break
   if not varz:continue
   dd=norm(d,varz)
   if dd not in E:E.append(dd)
   if len(E) in (4,8,12,16,24,32,48):
    G=groebner(E,*varz,domain='QQ',order='grevlex')
    if list(G)==[1]:charts.append([i,j,'unit',list(map(str,E))]);hit=True;break
    z0=symbols('aux')
    if all(list(groebner([*G,1-z0*d],*varz,z0,domain='QQ',order='grevlex'))==[1] for d in list(dict.fromkeys(G.reduce(d)[1] for d in DD)) if d):charts.append([i,j,'proportional by unit',list(map(str,E)),list(map(str,DD))]);hit=True;break
  if not hit:return {'result':'unresolved','chart':[i,j],'previous charts':charts,'number_minors':len(E)}
 return {'result':'incompatible','charts':charts}
SS=[samples(U) for U in S]
for i,j in combinations(range(len(S)),2):
 if a.only!='*' and f'{i}:{j}' not in a.only.split(','):continue
 z=test(S[i],S[j],SS[i],SS[j]);print(i,j,z['result'],flush=True);O[f'{i}:{j}']=z;Path(a.out).write_text(json.dumps(O,indent=2))
