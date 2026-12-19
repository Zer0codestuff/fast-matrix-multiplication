"""Exact characteristic-zero recognition and alignment of the four physical macro cores."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,random
import sympy as sp

def odd(x):
 r=sp.Rational(x);assert r.q%2;return int(r.p%2)

def piv2(A):
 B={};I=[]
 for i in range(A.cols):
  x=sum(odd(v)<<j for j,v in enumerate(A[:,i]));
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=x;I.append(i);break
   x^=B[k]
 return I

def basis(P):
 B=sp.Matrix.hstack(*(sp.Matrix(x)for x in P));idx=piv2(B);C=B[:,idx];R=piv2(C.T);D=C[R,:].inv();Z=D*B[R,:];assert C*Z==B and len(Z.shape)==2 and all(sp.Rational(z).q%2 for z in Z);return C,Z

def mat_sum(ms,C):return sum((a*m for a,m in zip(C,ms)),sp.zeros(ms[0].rows,ms[0].cols))

def cols(A):return [list(map(str,A[:,i]))for i in range(A.cols)]

def elementary(R,i,j):
 A=sp.zeros(R,R);A[i,j]=1;return A

def local(O,slots,rr):
 axes='wvu';S=[];C=[]
 for k in axes:
  B,Z=basis([O[k][i]for i in slots]);S.append(B);C.append(Z)
 assert [x.cols for x in S]==[6,9,6]
 U,V,W=C;M=[sum((V[i,j]*U[:,j]*W[:,j].T for j in range(len(slots))),sp.zeros(6))for i in range(9)];
 # An odd determinant normalization preserves the binary model. Prefer a genuinely unimodular choice.
 candidates=[(v,H)for v in product([0,1],repeat=9)if any(v)for H in [mat_sum(M,v)]if len(piv2(H))==6];assert candidates
 c0,H=min(candidates,key=lambda z:(abs(z[1].det())!=1,abs(z[1].det()),sum(z[0])));assert odd(H.det());Hi=H.inv();A=[m*Hi for m in M];B=sp.Matrix([list(x)for x in A]);piv=piv2(B);assert len(piv)==9;Bi=B[:,piv].inv()
 def belongs(x):
  R=sp.Matrix(1,36,list(x));return R[:,piv]*Bi*B==R
 assert belongs(sp.eye(6)) and all(belongs(x*y)for x,y in product(A,repeat=2));
 # A rank-two space is an underlying column-line tensored with the two-dimensional inner factor.
 candidates2=M+[mat_sum(M,q)for q in product([-1,0,1],repeat=9)if sum(x!=0 for x in q)==2];
 E=next((x for x in candidates2 if len(piv2(x))==2 and x.rank()==2),None)
 for _ in range(1200):
  if E is not None:break
  x=mat_sum(M,[rr.choice([0,1,-1])for _ in range(9)])
  if len(piv2(x))==2 and x.rank()==2:E=x;break
 assert E is not None;C0=E[:,piv2(E)];assert C0.cols==2
 N=[a*C0 for a in A];G0=[]
 for X,Y in combinations(N,2):
  t=sp.Matrix.hstack(C0,X,Y)
  if len(piv2(t))==6:G0.append(t)
 assert G0;G=min(G0,key=lambda z:(abs(z.det())!=1,abs(z.det())));assert odd(G.det());Gi=G.inv();Cmain=[]
 for x in A:
  h=Gi*x*G;b=sp.Matrix(3,3,lambda i,j:h[2*i,2*j]);assert h==sp.kronecker_product(b,sp.eye(2));Cmain.append(b)
 Z=sp.Matrix([list(b)for b in Cmain]);assert Z.det()!=0
 u=S[0]*G;v=S[1]*Z;w=S[2]*(Gi*H).T
 for j in range(9):assert M[j]==G*sp.kronecker_product(Cmain[j],sp.eye(2))*Gi*H
 return u,v,w,dict(normalizer_determinant=str(H.det()),rank_two_matrix=[str(x)for x in list(E)],split_determinant=str(G.det()),output_transform_det=str(Z.det()))

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());O=json.loads(a.base.read_bytes());rr=random.Random(505);R=[local(O,q['slots'],rr)for q in d['cores']];
 U=sp.Matrix.hstack(*(r[0]for r in R));W=sp.Matrix.hstack(*(r[2]for r in R));assert U.rank()==W.rank()==24;
 Vs=[r[1]for r in R];S=sp.Matrix.hstack(*Vs);tr=[]
 for omit in range(4):
  sel=[i for i in range(4)if i!=omit];V=sp.Matrix.hstack(*(Vs[i]for i in sel));idx=piv2(V.T);assert len(idx)==27;C=V[idx,:].inv()*Vs[omit][idx,:];assert V*C==Vs[omit];H=[]
  for p0,t in enumerate(sel):
   L=C[9*p0:9*p0+9,:];Q=sp.Matrix(9,9,lambda j,k:L[3*(j//3)+(k//3),3*(j%3)+(k%3)]);r=Q.rank();
   if r==1:
    i,j=next((i,j)for i,j in product(range(9),repeat=2)if odd(Q[i,j]));p=sp.Matrix(3,3,list(Q[:,j]));q=sp.Matrix(3,3,list(Q[i,:]/Q[i,j]));assert sp.kronecker_product(p,q)==L
    fact=dict(left_cols=cols(p),right_cols=cols(q),factor_det=[str(p.det()),str(q.det())]);
   else:fact=None
   H.append(dict(block=t,rank_reshuffle=r,rank=int(L.rank()),exact_cols=cols(L),kron=fact));
  tr.append(dict(omitted=omit,links=H))
 D=[];last=tr[-1];
 if all(z['kron']and z['rank']==9 for z in last['links']):
  Q=[]
  for i,(u,v,w,f) in enumerate(R):
   if i!=3:
    Z0=last['links'][i]['kron'];P=sp.Matrix.hstack(*(sp.Matrix([sp.Rational(x)for x in z])for z in Z0['left_cols']));F=sp.Matrix.hstack(*(sp.Matrix([sp.Rational(x)for x in z])for z in Z0['right_cols']));
    Mu=sp.kronecker_product(P.T.inv(),sp.eye(2));Mw=sp.kronecker_product(F.T.inv(),sp.eye(2));assert (sp.kronecker_product(P,F).T==sp.kronecker_product(P.T,F.T));v=v*sp.kronecker_product(P,F);u=u*Mu;w=w*Mw
   Q.append((u,v,w))
  assert Q[3][1]==Q[0][1]+Q[1][1]+Q[2][1];D=[cols(sp.Matrix.hstack(*(r[k]for r in (Q if k!=1 else Q[:3]))))for k in range(3)];
 def denominators(D):
  return sorted({sp.Rational(x).q for n in D for x in n})
 assert all(all(x%2 for x in denominators(z))for z in D)
 print('rational rank',S.rank(),'link reshuffles',[[x['rank_reshuffle']for x in z['links']]for z in tr],'lift denom',[denominators(z)for z in D],flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),base=str(a.base),column_dimensions=[24,27,24],local=[z[3]for z in R],V_rank=S.rank(),allLinks=tr,global_lift=D,denominators=[list(map(int,denominators(z)))for z in D],scope='Exact Q check using an odd-determinant normalization, a rank-two slice whose reduction also has rank two, and an odd-determinant module model for each of the four local span algebras. Link Kronecker structure is independently checked by full exact reshuffling and solve in actual original 63-dimensional V coordinates. When all links split, local output change is undone on private axes, yielding exactly the same four-copy D4 coupling in characteristic zero.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
