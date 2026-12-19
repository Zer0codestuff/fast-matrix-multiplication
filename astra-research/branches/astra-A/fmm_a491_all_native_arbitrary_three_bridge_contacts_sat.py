"""Exact F2 pilot: three independent bridging atoms, minimal tree supports and fixed native diagonal helper dyads."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,collections,hashlib
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a486_macro_native_bridge_overlap_algebra import triple,quotient,xr,dy

class Cnf:
 def __init__(s):s.n=0;s.c=[];s.x=[];s.aset={};s.xset={}
 def var(s):s.n+=1;return s.n
 def cl(s,*xs):
  if True in [x for x in xs if type(x)==bool]:return
  s.c.append(tuple(x for x in xs if type(x)!=bool))
 def neg(s,a):return not a if type(a)==bool else -a
 def AND(s,a,b):
  if type(a)==bool:return b if a else False
  if type(b)==bool:return a if b else False
  if a==b:return a
  if a==-b:return False
  z=tuple(sorted((a,b)))
  if z not in s.aset:
   x=s.var();s.aset[z]=x;s.cl(-x,a);s.cl(-x,b);s.cl(x,-a,-b)
  return s.aset[z]
 def xor(s,L):
  b=False;F=set()
  for x in L:
   if type(x)==bool:b^=x
   else:
    if x<0:b^=True;x=-x
    if x in F:F.remove(x)
    else:F.add(x)
  if not F:return b
  if len(F)==1:
   x=F.pop();return -x if b else x
  z=tuple(sorted(F))
  if z not in s.xset:x=s.var();s.xset[z]=x;s.x.append((True,(x,)+z))
  x=s.xset[z];return -x if b else x
 def zero(s,L):
  x=s.xor(L);s.cl(s.neg(x))
 def write(s,where):
  with where.open('x')as f:
   print('p cnf',s.n,len(s.c)+len(s.x),file=f)
   for cl in s.c:print(*cl,0,file=f)
   for _,L in s.x:print('x'+str(-L[0]),*L[1:],0,file=f)

def macro_V(i,x):return x<<(9*i)if i<3 else x|(x<<9)|(x<<18)

def overlap(Z0,Z1):
 L=[triple(u,v,1<<p)for u,v,w in Z0 for p in range(6)];M=[triple(1<<p,v,w)for u,v,w in Z1 for p in range(6)];D={};R=[];n=len(L)
 for i,x in enumerate(L+M):
  c=1<<i
  while x:
   k=x.bit_length()-1
   if k not in D:D[k]=(x,c);break
   y,r=D[k];x^=y;c^=r
  if not x:
   u=c&((1<<n)-1);v=c>>n;assert u and v;R.append((u,v));assert xr(L[t]for t in ix(u))==xr(M[t]for t in ix(v))
 assert len(R)==2*n-rank(L+M) and rank(L)==rank(M)==n
 return R

def initialize(T,x,selectors,rows,contacts):
 extra=(40,0,63);assert dy(extra[0],extra[2],6)==xr(dy(u,w,6)for u,v,w in T);Y=T+[extra];C=[(u,v)for u in range(16)for v in range(u+1,16)if Y[u][1]^Y[v][1]==x];assert len(selectors)==4 and all(0<=i<len(C)for i in selectors);Q=[C[i]for i in selectors];
 A=[[ (u,v^Y[b][1],w) for j,(u,v,w)in enumerate(Y)if j not in (a,b)] for a,b in Q];Z=[[(u,quotient(v,x),w)for u,v,w in P]for P in A];B={(i,j):overlap(Z[i],Z[j])for i,j in product(range(4),repeat=2)if i!=j};
 assert len(rows)==len(contacts)==4 and all(l and l<8 and a<8 and not l&~a for l,a in zip(rows,contacts));assert rank(rows)==3 and xr(rows)==0 and len(set(rows))==4
 E=[tuple(i for i in range(4)if contacts[i]>>e&1)for e in range(3)]
 assert all(len(j)>=2 for j in E);L=[macro_V(i,x)for i in range(4)];F={xr(rows[i] for i in ix(m)):xr(L[i]for i in ix(m))for m in range(1,16)};V=[F[1<<e]for e in range(3)];assert rank(V)==3 and all(xr(V[e]for e in ix(rows[i]))==L[i]for i in range(4));
 return A,B,E,V,Q,Y

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--x',type=int,required=True);p.add_argument('--select',default='0000');p.add_argument('--drop-cnf',action='store_true');p.add_argument('--rows',required=True);p.add_argument('--contacts',required=True);p.add_argument('--seconds',type=int,default=80);p.add_argument('--literal',action='store_true');p.add_argument('--free-tails',action='store_true');a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(t)for t in d['cores'][3]['canonical_slots']];selectors=list(map(int,a.select));rows=list(map(int,a.rows));contacts=list(map(int,a.contacts));raw,BL,E,V,pairs,Y=initialize(T,a.x,selectors,rows,contacts);S=Cnf()
 def bits(x):return [bool(x>>i&1)for i in range(6)]
 U=[[[None]*4 for _ in range(14)]for _ in range(4)];W=[[[None]*4 for _ in range(14)]for _ in range(4)];A=[];R=[];G=[]
 for i in range(4):
  for t,(x,y,z) in enumerate(raw[i]):U[i][t][i]=bits(x);W[i][t][i]=bits(z)
 for i,j in product(range(4),repeat=2):
  if i==j:continue
  if a.free_tails:
   for t in range(14):
    W[i][t][j]=[S.var()for _ in range(6)];U[j][t][i]=[S.var()for _ in range(6)];
   continue
  B=BL[i,j];q=[S.var()for _ in B];
  for t in range(14):
   W[i][t][j]=[S.xor(q[k]for k,(a,b) in enumerate(B)if a>>(6*t+p)&1)for p in range(6)];U[j][t][i]=[S.xor(q[k]for k,(a,b) in enumerate(B)if b>>(6*t+p)&1)for p in range(6)];
 for i,t,j in product(range(4),range(14),range(4)):
  if i!=j:
   for u,w in product(U[i][t][j],W[i][t][j]):S.cl(S.neg(u),S.neg(w))
 # 16 actual rank-one atoms in original 15-dimensional canonical span.
 shifts={}
 for e,ends in enumerate(E):
  v=[];w=[]
  for k in range(4):
   if k in ends:
    if rows[k]>>e&1:
     bit=False if a.literal else S.var();shifts[k,e]=bit;aa,bb=pairs[k];u0,_,w0=Y[aa];a0,_,b0=Y[bb];v.append([S.xor([u,bit])if u!=p else u for u,p in zip(bits(u0),bits(a0))]);w.append([S.xor([u,bit])if u!=p else u for u,p in zip(bits(w0),bits(b0))]);
    else:
     choose=[S.var()for _ in range(14)];S.cl(*choose);
     for m,n in product(range(14),repeat=2):
      if m<n:S.cl(-choose[m],-choose[n])
     shifts[k,e]=choose;v.append([S.xor(choose[t]for t,(u,_,w)in enumerate(raw[k])if u>>m&1)for m in range(6)]);w.append([S.xor(choose[t]for t,(u,_,w)in enumerate(raw[k])if w>>m&1)for m in range(6)]);
   else:
    y=[S.var()for _ in range(6)];z=[S.var()for _ in range(6)];
    for t,b in product(y,z):S.cl(-t,-b)
    v.append(y);w.append(z)
  R.append(v);G.append(w)
 # Full off-diagonal raw equations. Shift common to 14 retained V factors of a block from its chosen extra bridge atoms.
 for i,j,p,q in product(range(4),range(4),range(6),range(6)):
  if i==j:continue
  terms=[[]for _ in range(27)]
  for k in range(4):
   L=[S.AND(U[k][t][i][p],W[k][t][j][q])for t in range(14)];
   for l,(_,v,_) in zip(L,raw[k]):
    for q0 in ix(macro_V(k,v)):terms[q0].append(l)
   A0=S.xor(L)
   for e,J in enumerate(E):
    if k not in J:continue
    sh=shifts[k,e];z=S.xor(S.AND(b,t)for b,t in zip(L,sh))if isinstance(sh,list) else S.AND(A0,sh);
    for q0 in ix(V[e]):terms[q0].append(z)
  for e in range(3):
   w=S.AND(R[e][i][p],G[e][j][q]);
   for q0 in ix(V[e]):terms[q0].append(w)
  for L in terms:S.zero(L)
 f=a.out.with_suffix('.xcnf');S.write(f);sha=hashlib.sha256(f.read_bytes()).hexdigest();log='';status='incomplete';result=None
 try:
  c=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--verb','0',str(f)],capture_output=True,text=True,timeout=a.seconds+7);log=c.stdout+c.stderr;status={10:'sat',20:'unsat'}.get(c.returncode,'incomplete')
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 with a.out.with_suffix('.log').open('x')as fp:fp.write(log)
 if a.drop_cnf:f.unlink()
 if status=='sat':
  val={int(x)for l in log.splitlines()if l.startswith('v ')for x in l.split()[1:]};
  def fn(x):return x if type(x)==bool else x in val
  def enc(A):return sum(fn(x)<<j for j,x in enumerate(A))
  scheme=[]
  for i,t in product(range(4),range(14)):
   u=sum(enc(c)<<(6*j)for j,c in enumerate(U[i][t]));w=sum(enc(c)<<(6*j)for j,c in enumerate(W[i][t]));v=macro_V(i,raw[i][t][1])^xr(V[e]for e,J in enumerate(E)if i in J and fn(shifts[i,e][t]if isinstance(shifts[i,e],list)else shifts[i,e]));scheme.append((u,v,w))
  for e in range(3):scheme.append((sum(enc(c)<<(6*j)for j,c in enumerate(R[e])),V[e],sum(enc(c)<<(6*j)for j,c in enumerate(G[e]))));
  def global_tensor(S):
   return xr(sum(1<<(648*i+24*j+k)for i,j,k in product(ix(u),ix(v),ix(w)))for u,v,w in S)
  expected=global_tensor([(u<<(6*p),macro_V(p,v),w<<(6*p))for p in range(4)for u,v,w in T]);assert global_tensor(scheme)==expected and len(scheme)==59;result=scheme
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),output_x=a.x,selectors=selectors,omitted_pairs=pairs,rows=rows,contacts=contacts,overlap=[len(BL[i,j])for i,j in sorted(BL)],cnf_sha256=sha,variables=S.n,clauses=len(S.c),xor_clauses=len(S.x),status=status,scheme=result,literal_only=a.literal,free_tails=a.free_tails,scope='Tries exactly 3 independent bridges with arbitrary admissible diagonal incidences. For each core the 14 diagonal dyads may be any independently chosen subset of the 16 canonical-native rank-one dyads for the common output line; off-block tails in both private modes remain free with exactly one diagonal contact each. Each nonzero circuit incidence uses either omitted dyad; each extra contact uses one retained dyad. Outer spaces are actual 27-dimensional shared V. SAT witnesses independently reexpand all 15,552 coefficients; UNSAT scopes only this native-diagonal family.'),fp,indent=2);fp.write('\n')
 print(status,S.n,len(S.c),len(S.x),flush=True)
if __name__=='__main__':main()
