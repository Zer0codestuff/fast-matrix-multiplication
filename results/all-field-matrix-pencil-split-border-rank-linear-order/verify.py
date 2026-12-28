#!/usr/bin/env python3
import itertools,json
import core as c
from core import Field,poly,add,sub,neg,mul,prod,summ,val,shift,divexact,lab,weight

def eye(n):return [[(1,) if i==j else () for j in range(n)] for i in range(n)]
def zmat(n):return [[() for j in range(n)] for i in range(n)]
def madd(A,B):return [[add(x,y) for x,y in zip(a,b)]for a,b in zip(A,B)]
def msub(A,B):return [[sub(x,y) for x,y in zip(a,b)]for a,b in zip(A,B)]
def smul(s,A):return [[mul(s,x) for x in a]for a in A]
def mm(A,B):return [[summ(mul(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def mv(A,u):return [summ(mul(a,b) for a,b in zip(row,u)) for row in A]
def diag(a):return [[a[i] if i==j else () for j in range(len(a))]for i in range(len(a))]
def det(A):
 n=len(A)
 if n==0:return (1,)
 if n==1:return A[0][0]
 return summ(neg(prod(A[i][p[i]]for i in range(n))) if sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))%2 else prod(A[i][p[i]]for i in range(n)) for p in itertools.permutations(range(n)))
def krylov(A,u):
 cols=[u]
 for _ in range(1,len(A)):cols.append(mv(A,cols[-1]))
 return [list(row)for row in zip(*cols)]
def deg(A):return max((len(x)-1 for row in A for x in row),default=-1)
def degp(a):return len(a)-1
def mdiv(A,d):return [[divexact(x,d)for x in row]for row in A]
def mod0(A):return [[x[0] if x else 0 for x in row]for row in A]
def mpows(A,n):
 out=[eye(len(A))]
 for _ in range(1,n):out.append(mm(out[-1],A))
 return out


C=dict(absorbed_blocks=0,cyclic_adj_basis=0,constant_coefficient_banks=0,physical_pencil_cells=0,actual_inverse_pole_cells=0,paired_moment_cells=0,paired_reconstruction_cells=0,physical_shear_cells=0,nonsplit_root_tests=0,order_guards=0,regular_projector_cells=0,regular_projector_pole=0,pure_H_cells=0,limit_cells=0)
profiles=[]
def adj(A):
 n=len(A)
 return [[(neg if (i+j)%2 else lambda a:a)(det([[A[r][k]for k in range(n)if k!=i]for r in range(n)if r!=j]))for j in range(n)]for i in range(n)]
def zp(m,n):return [[()for _ in range(n)]for _ in range(m)]
def outer(a,b):return [[mul(x,y)for y in b]for x in a]
def tr(A):return [list(r)for r in zip(*A)]
def pw(x,j):return prod([x]*j)
def H(es):
 m=sum(es);n=m+len(es);A=zp(m,n);B=zp(m,n);p=[];items=[];r=k=0
 for e in es:
  for i in range(e):A[r+i][k+i]=(1,);B[r+i][k+i+1]=(1,);p.append(k+i+1)
  items.extend((k,j)for j in range(e+1));r+=e;k+=e+1
 return A,B,p,items
def lagnum(labels,j):
 p=[(1,)]
 for i,x in enumerate(labels):
  if i!=j:p=c.xmul(p,[neg(x),(1,)])
 return p,prod(sub(labels[j],x)for i,x in enumerate(labels)if i!=j)
def exactsum(terms):
 den=prod(y for x,y in terms)
 return summ(mul(x,divexact(den,y))for x,y in terms),den
def chk(terms,target):
 a,b=exactsum(terms);assert a==mul(target,b)
def paired(e,f,Q=None,W=None,q=0):
 n=e+f+1;labels=[lab(i)for i in range(n)]
 denmu=[prod(sub(x,y)for j,y in enumerate(labels)if i!=j)for i,x in enumerate(labels)]
 cc=[];bb=[]
 for j in range(n):
  cn,cd=lagnum(labels[:e+1],j)if j<=e else ([()]*(e+1),(1,))
  bn,bd=lagnum(labels[:f+1],j)if j<=f else ([()]*(f+1),(1,))
  cc.append([(x,cd)for x in cn]);bb.append([(mul(x,denmu[j]),bd)for x in bn])
  assert all(val(x)-val(y)>=-2*e for x,y in cc[-1]);assert all(val(x)-val(y)>=-2*f for x,y in bb[-1]);C['order_guards']+=2
 for i in range(e+1):
  for h in range(e+1):chk([(mul(pw(labels[j],i),cc[j][h][0]),cc[j][h][1])for j in range(n)],(1,)if i==h else ());C['paired_moment_cells']+=1
 for i in range(f+1):
  for h in range(f+1):chk([(mul(pw(labels[j],i),bb[j][h][0]),mul(bb[j][h][1],denmu[j]))for j in range(n)],(1,)if i==h else ());C['paired_moment_cells']+=1
 A,B,p,it=H([e]);AV,BV,_,_=H([f]);AV=tr(AV);BV=tr(BV)
 ss=q+2*n+1
 for z in range(2):
  T=zp(n,n)
  for i in range(e):
   for j in range(e+1):T[i][j]=(A if z==0 else B)[i][j]
  for i in range(f+1):
   for j in range(f):T[e+i][e+1+j]=(AV if z==0 else BV)[i][j]
  for i in range(n):
   for j in range(n):
    terms=[]
    for h,t in enumerate(labels):
     u=(pw(t,i),(1,)) if i<e else (shift(bb[h][i-e][0],ss),bb[h][i-e][1])
     v=(shift(cc[h][j][0],ss),cc[h][j][1]) if j<e+1 else (pw(t,j-e-1),denmu[h])
     terms.append((mul(mul(u[0],v[0]),pw(t,z)),shift(mul(u[1],v[1]),ss)))
    x,y=exactsum(terms)
    assert val(sub(x,mul(T[i][j],y)))>=val(y)+(ss-2*(e+f) if i>=e and j<e+1 else 1000)
    C['paired_reconstruction_cells']+=1
  if Q:
   # The actual lower-left error after column restriction has at worst q extra pole.
   iq=adj(Q);dq=det(Q);assert all(val(x)>=val(dq)-q for row in iq for x in row)
   for i in range(f+1):
    for j in range(e+1):
     terms=[]
     for h,t in enumerate(labels):
      coeff=exactsum([(mul(cc[h][k][0],iq[k][j]),cc[h][k][1])for k in range(e+1)])
      terms.append((shift(mul(mul(bb[h][i][0],coeff[0]),pw(t,z)),ss),mul(mul(bb[h][i][1],coeff[1]),dq)))
     x,y=exactsum(terms);assert val(x)>val(y);C['physical_shear_cells']+=1
 for j in range(n):assert val(denmu[j])<=weight(n-1);C['order_guards']+=1
 return 2*q+4*n+1


def blockdiag(A,B,am,an,bm,bn):
 M=zp(am+bm,an+bn)
 for i in range(am):
  for j in range(an):M[i][j]=A[i][j]
 for i in range(bm):
  for j in range(bn):M[am+i][an+j]=B[i][j]
 return M

def coeffvec(p,n):return [poly([p[j]]) if j<len(p)else () for j in range(n)]
def rowpoly(row):return poly(x[0]if x else 0 for x in row)
def absorption(e,blocks):
 A,B,_,_=H([e]);m=e;Q0=eye(e+1);weights=[0]*(e+1);b=0
 Ainit=[row[:]for row in A];Binit=[row[:]for row in B]
 for typ,RA,RB,u in blocks:
  d=len(RA);L=(0,1) if typ=='infinite' else (1,)
  P=msub(RB,smul((0,1),RA));p=det(P);adju=mv(adj(P),u)
  assert len(p)<=d+1 and det([coeffvec(v,d)for v in adju]);C['cyclic_adj_basis']+=1
  assert p and (len(p)==d+1 if typ=='finite' else bool(p[0]))
  tcoeff=coeffvec(pw(L,m),m+1);a=mv(tr(adj(Q0)),tcoeff);a=[divexact(x,det(Q0))for x in a]
  assert mv(tr(Q0),a)==tcoeff
  AA=blockdiag(A,RA,m,m+1,d,d);BB=blockdiag(B,RB,m,m+1,d,d)
  Ainit=blockdiag(Ainit,RA,m,m+1,d,d);Binit=blockdiag(Binit,RB,m,m+1,d,d)
  for i in range(d):
   for j in range(m+1):
    g=shift(mul(u[i],a[j]),b+1-weights[j])
    if typ=='finite':BB[m+i][j]=add(BB[m+i][j],g)
    else:AA[m+i][j]=sub(AA[m+i][j],g)
  QQ=[coeffvec(mul(p,rowpoly(row)),m+d+1)for row in Q0]
  QQ.extend(coeffvec(neg(mul(pw(L,m+1),v)),m+d+1)for v in adju)
  assert det(QQ);C['constant_coefficient_banks']+=1
  b+=1;weights+= [b]*d;m+=d;Q0=QQ;A,B=AA,BB
  assert mod0(A)==mod0(Ainit)and mod0(B)==mod0(Binit);C['limit_cells']+=2*m*(m+1)
  Q=[list(map(lambda x:shift(x,h),row))for row,h in zip(Q0,weights)]
  W=[row[:m]for row in mm(A,Q)]
  HA,HB,_,_=H([m])
  assert mm(A,Q)==mm(W,HA)and mm(B,Q)==mm(W,HB);C['physical_pencil_cells']+=2*m*(m+1)
  dq=det(Q);iq=adj(Q);assert dq and all(val(x)>=val(dq)-b for row in iq for x in row);C['actual_inverse_pole_cells']+=(m+1)**2
  C['absorbed_blocks']+=1
 return A,B,Q,W,b

def pureH(A,B,Q,W,b):
 m=len(A);n=m+1;labels=[lab(i)for i in range(n)];iq=adj(Q);dq=det(Q)
 den=[];nums=[]
 for i in range(n):
  cn,cd=lagnum(labels,i);cnum=[x for x in cn];av=[pw(labels[i],j)for j in range(m)]
  u=mv(W,av);v=mv(tr(iq),cnum)
  den.append(mul(cd,dq));nums.append(outer(u,v))
  assert all(val(x)>=val(den[-1])-(b+2*m)for row in nums[-1]for x in row);C['order_guards']+=m*n
 DD=prod(den);M=zp(m,n);R=zp(m,n)
 for i in range(n):
  Z=smul(divexact(DD,den[i]),nums[i]);M=madd(M,Z);R=madd(R,smul(labels[i],Z))
 assert M==smul(DD,A)and R==smul(DD,B);C['pure_H_cells']+=2*m*n

for F in (Field(2),Field(3),Field(4,0b111),Field(5),Field(8,0b1011),Field(101)):
 c.F=F
 b0,a0=next((bb,aa)for bb in range(1,F.q)for aa in range(F.q)if all(F.add(F.add(F.mul(x,x),F.mul(aa,x)),bb)!=0 for x in range(F.q)));C['nonsplit_root_tests']+=F.q
 J=[[(),poly([F.neg(b0)])],[(1,),poly([F.neg(a0)])]]
 N=[[(),(1,)],[(),()]]
 inp=('finite',eye(2),J,[(1,),()])
 inf=('infinite',N,eye(2),[(),(1,)])
 zero=('finite',eye(1),[[()]],[(1,)])
 for start,bank in [(0,[inp,inf,zero]),(1,[inf,inp])]:
  A,B,Q,W,q=absorption(start,bank);pureH(A,B,Q,W,q);p=len(A);f=1;profiles.append([F.q,start,[b[0]for b in bank],q,paired(p,f,Q,W,q)])
for F in (Field(2),Field(3),Field(4,0b111),Field(5),Field(8,0b1011),Field(101)):
 c.F=F
 for n in range(1,5):
  J=diag([lab(i)for i in range(n)]);I=eye(n)
  for i in range(n-1):J[i][i+1]=(1,)
  den=[];num=[]
  for i in range(n):
   z=lab(i);P=I;dl=(1,)
   for j in range(n):
    if i!=j:P=mm(P,msub(J,smul(lab(j),I)));dl=mul(dl,sub(z,lab(j)))
   assert dl and val(dl)<=weight(n-1);C['regular_projector_pole']+=1
   assert mm(J,P)==smul(z,P);C['regular_projector_cells']+=n*n
   num.append(P);den.append(dl)
  D=prod(den);R=zp(n,n);S=zp(n,n)
  for i in range(n):
   Z=smul(divexact(D,den[i]),num[i]);R=madd(R,Z);S=madd(S,smul(lab(i),Z))
  assert R==smul(D,I)and S==smul(D,J);C['regular_projector_cells']+=2*n*n
print(json.dumps({'counts':C,'total_checks':sum(C.values()),'profiles':profiles,'fixture':'literal cofactor evaluations, leading interpolation, recovered coefficient pencils, paired moment and physical right-restriction pole checks'},sort_keys=True,separators=(',',':')))
