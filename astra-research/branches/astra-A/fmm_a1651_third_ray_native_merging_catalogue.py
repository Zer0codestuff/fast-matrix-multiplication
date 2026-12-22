"""Exact pair-merging ray events for the 12-term double quotients."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def cap(A,B):
 X=sp.Matrix.hstack(A,-B).nullspace()
 return [A*v[:A.cols,:] for v in X]
def ray(A):
 v=next(x for x in A if x);return tuple(A/v)
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def main():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));U=[]
 for h in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
    if h==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    B=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v)
    U.append(B.inv()*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][h].get(P[h][i],0))))
 Y=[]
 for J in json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text()):
    h,m=J['h'],J['mode'];other=3-h-m;F=sp.Matrix(J['forms'])
    C=[j for j in range(14)if any(U[m][i,j]for i in range(8))and any(U[other][i,j]for i in range(8))]
    T={i:(U[m][:8,i],U[h][:,i],U[other][:8,i])for i in C}
    V=[]
    for i in C:V.append(((i,),sp.Matrix(T[i][0]),'kill',None))
    for i,j in it.combinations(C,2):
       A,B=T[i],T[j]
       if ray(A[0])==ray(B[0]):continue
       for d in (1,2):
          if ray(A[d])==ray(B[d]):V.append(((i,j),sp.Matrix.hstack(A[0],B[0]),'merge',d))
    K={};lines=[]
    for A,B in it.combinations(V,2):
       i,X,p,d=A;j,Y0,q,e=B
       if set(i)&set(j):continue
       B0=cap(X,Y0)
       if len(B0)==1:
          r=ray(B0[0]);Q=F*sp.Matrix(r);assert 0 in Q
          K.setdefault(r,[]).append((i,p,j,q))
       elif len(B0)>1:lines.append((i,p,j,q,fmt(sp.Matrix.hstack(*B0))))
    print(h,m,'events',len(V)-12,'native candidates',[(list(map(str,k)),len(v))for k,v in K.items()],'lines',len(lines),flush=True)
    Y.append(dict(h=h,m=m,lines=lines,candidates=[[list(map(str,k)),v]for k,v in K.items()],
                  merge_lines=[dict(slots=i,mode=d,span=fmt(X))for i,X,p,d in V if p=='merge']))
 with Path('FMM-A1651-third-ray-native-merging-catalogue.json').open('x')as file:json.dump(Y,file,indent=2)
if __name__=='__main__':main()
