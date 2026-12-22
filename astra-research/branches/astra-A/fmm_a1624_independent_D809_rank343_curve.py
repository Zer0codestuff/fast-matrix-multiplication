"""Independent physical 8³ assembly, exact sparse Brent and Gram check of D809."""
import json,gzip,hashlib,collections as co,math
from pathlib import Path
import itertools as it
from flint import fmpq_mat,fmpq
from fmm_a1571_d787_constructive_replay import L0
def mat(v,n):return fmpq_mat([list(v[i*n:(i+1)*n])for i in range(n)])
def kr(*M):
 n=2**len(M)
 return fmpq_mat([[math.prod(A[(i>>(len(M)-1-k))&1,(j>>(len(M)-1-k))&1]for k,A in enumerate(M))for j in range(n)]for i in range(n)])
def main(output='FMM-A1624-D809-independent-rank343-curve-replay.json'):
 B=[(mat(A,2),mat(B,2),mat(C,2).transpose())for A,B,C in L0]
 I=mat((1,0,0,1),2);X=mat((0,1,1,0),2);Z=mat((-1,-2,2,1),2);U=kr(I,X,Z);V=kr(X,I,Z);W=kr(I,I,Z)
 E=kr(I,I,I);F=kr(X,I,I);G=kr(I,X,I)
 S=mat((1,fmpq(1,2),fmpq(1,2),1),2);S8=kr(S,S,S);SI=S8.inv()
 ad=lambda A:SI*A.transpose()*S8
 assert U*U==V*V==W*W==-3*E and ad(U)==-U and ad(V)==-V and ad(W)==-W
 assert U*W==W*U and V*W==W*V and F*G==G*F and ad(F)==F and ad(G)==G
 t=fmpq(1,3);c=(1-3*t*t/4)/(1+3*t*t/4);s=t/(1+3*t*t/4);p=3*s*s
 assert c*c+p==1
 ua,ub=c*E-s*U,c*E+s*U
 va,vb=c*E+s*V,c*E-s*V
 wa,wb=c*E-s*W,c*E+s*W
 J=wa*ub+wb*vb-E
 assert ad(J)*J==E-2*p*(1-2*p)*(E-F)*(E-G)
 def ns(A):return sum(K[i,j]*A[i,j]for K in [S8*A*SI]for i,j in it.product(range(8),repeat=2))
 def phi(T):return math.prod(ns(A)for A in T)
 exact=[];base=[];cnt=co.Counter();delta=0
 for a,b,k in it.product(range(7),repeat=3):
    A,B0,C=[kr(B[a][j],B[b][j],B[k][j])for j in range(3)]
    O=(A,B0,C);base.append(O)
    m=int(a in (1,4))+2*int(b in (1,4));cnt[m]+=1
    if m==0:T=O
    elif m==1:T=(A*ua,ub*B0,C)
    elif m==2:T=(A*va,vb*B0,C)
    else:
       assert A*ua==A*wa and A*va==A*wb
       T=(A,J*B0,C)
       assert ad(T[1])*T[1]==(1-p/2+p*p)*ad(B0)*B0
    assert all(any(A.entries()) for A in T)
    exact.append(T)
    delta+=phi(O)-phi(T)
 assert cnt=={0:175,1:70,2:70,3:28} and len(exact)==343
 base_phi=sum(phi(T)for T in base)
 assert base_phi==fmpq(8000000,729) and delta==fmpq(1913651200,62462907)
 dn=[math.lcm(*(int(y.denominator)for T in exact for y in T[h].entries()))for h in range(3)]
 target={}
 def flat(A,d=1):return tuple(int(y*d)for y in A.entries())
 def sparse(A,d):return [(i,z)for i,z in enumerate(flat(A,d))if z]
 for T in exact:
    for x,y,z in it.product(*(sparse(A,d)for A,d in zip(T,dn))):
      key=(x[0],y[0],z[0]);target[key]=target.get(key,0)+x[1]*y[1]*z[1]
 target={k:v for k,v in target.items()if v}
 expect={(8*i+j,8*j+k,8*k+i):math.prod(dn)for i,j,k in it.product(range(8),repeat=3)}
 assert target==expect
 def rays(T):
    out=[]
    for h in range(3):
      col=set();row=set()
      for w in T:
        A=w[h]
        if A.rank()!=1:continue
        def ray(a):
          z=next(y for y in a if y);return tuple(str(y/z)for y in a)
        j=next(j for j in range(8)if any(A[i,j]for i in range(8)))
        i=next(i for i in range(8)if any(A[i,j]for j in range(8)))
        col.add(ray([A[i,j]for i in range(8)]));row.add(ray([A[i,j]for j in range(8)]))
      out.append([len(col),len(row)])
    return out
 before,after=rays(base),rays(exact);assert before==[[27,27]]*3 and after!=before
 path=Path('../astra-D/8x8x8_m343_Q_D809-exact-Frobenius-descent-factors.json.gz')
 raw=gzip.decompress(path.read_bytes());T=json.loads(raw)
 assert all(str(y)==v for t,u in zip(exact,T)for a,b in zip(t,u)for y,v in zip(a.entries(),b))
 assert len({tuple(tuple(str(x)for x in a.entries())for a in T)for T in exact})==343
 P=mat((1,fmpq(1,2),0,fmpq(13,15)),2);P8=kr(P,P,P);PI=P8.inv()
 plain=[tuple(P8*A*PI for A in T)for T in exact]
 physical_raw=gzip.decompress(Path('../astra-D/8x8x8_m343_Q_D809-plain-Frobenius-factors.json.gz').read_bytes())
 TT=json.loads(physical_raw)
 assert len(TT)==343
 assert all(str(y)==v for t,u in zip(plain,TT)for a,b in zip(t,u)for y,v in zip(a.entries(),b))
 plain_phi=sum(math.prod(sum(x*x for x in A.entries())for A in T)for T in plain)
 assert plain_phi < base_phi
 out=dict(terms=343,ordinary_rational_phi=str(plain_phi),plain_raw_sha=hashlib.sha256(physical_raw).hexdigest(),
          exact_weighted_Gram_identities=28,brent_zeros_and_ones=64**3,nonzero=512,denominators=dn,Frobenius_base=str(base_phi),
          new=str(base_phi-delta),drop=str(delta),relative=str(delta/base_phi),cohorts=dict(cnt),rank_one_column_row_rays=[before,after],
          exact_chart_coefficient_sha=hashlib.sha256(raw).hexdigest())
 with Path(output).open('x')as file:json.dump(out,file,indent=2)
 print(out)
if __name__=='__main__':main()
