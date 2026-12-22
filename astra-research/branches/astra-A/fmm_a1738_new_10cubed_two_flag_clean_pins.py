"""Recover literal rank-one slices from the two exact commutator flags and test their joint charges."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def mat(A):return [[str(v)for v in r]for r in A.tolist()]
def ns(V):return sp.Matrix.hstack(*V.nullspace())if V.nullspace()else sp.zeros(V.cols,0)
def eigs(A):
    r=random.Random(1738)
    for n in range(20):
       H=sum((r.randint(-3,3)*M for M in A),sp.zeros(A[0].rows))
       E=H.eigenvects()
       if all(x.is_Rational for x,d,b in E)and sum(len(b)for x,d,b in E)==H.rows:
          J=[v for x,d,b in E for v in b]
          if all(sp.Matrix.hstack(v,X*v).rank()==1 for v in J for X in A):return J
    return []
def prep(T,h,d,z,left):
 a,b=(h+1)%3,(h+2)%3
 Z=[sp.Matrix(d[a],d[b],lambda i,j:sp.Rational(T.get(tuple(k if g==h else i if g==a else j for g in range(3)),0)))for k in range(d[h])]
 F=sum((c*N for c,N in zip(z['ref'],Z)),sp.zeros(10));assert F.det()
 G=[M*F.inv()for M in Z]
 J=ns(sp.Matrix(z['L']).applyfunc(sp.Rational).T)if left else sp.Matrix(z['K']).applyfunc(sp.Rational)
 M=[J.gauss_jordan_solve((H.T if left else H)*J)[0]for H in G]
 E=eigs(M);O=[]
 for w in E:
    v=J*w
    if left:
       D=sp.Matrix.vstack(*[(v.T*M0)for M0 in Z]) # rows held h, cols b
       assert D.rank()==1
       r=next(i for i in range(D.rows)if any(D.row(i)));c=next(j for j in range(D.cols)if D[r,j])
       f=[None]*3;f[h]=D[:,c]/D[r,c];f[b]=D[r,:].T
       O.append(dict(h=a,f=v,paired=f))
    else:
       w0=F.inv()*v
       D=sp.Matrix.hstack(*[M0*w0 for M0 in Z]);assert D.rank()==1
       c=next(i for i in range(D.cols)if any(D[:,i]));r=next(j for j in range(D.rows)if D[j,c])
       f=[None]*3;f[h]=D[r,:].T/D[r,c];f[a]=D[:,c]
       O.append(dict(h=b,f=w0,paired=f))
 return O
def test(D):
 p0=D[0];a=p0['paired']
 for h in range(3):
    if all(P['paired'][h]is not None for P in D):return h
 return None
def apply(X,h,M):
 R=co.defaultdict(lambda:sp.Rational(0))
 for t,z in X.items():
    for k in range(M.rows):
       if M[k,t[h]]:R[(*t[:h],k,*t[h+1:])]+=M[k,t[h]]*z
 return {I:z for I,z in R.items()if z}
def ranks(T,d):
 R=[]
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    R.append(sp.Matrix(d[h],d[a]*d[b],lambda i,j:T.get(tuple(i if g==h else j//d[b]if g==a else j%d[b]for g in range(3)),0)).rank())
 return R
def main():
 D=json.loads(Path('FMM-A1737-new-10cubed-commutator-flag-geometry-result.json').read_text())
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 R=[]
 for z in D:
    I=z['I'];T,d=compact(tensor([S[i]for i in I]));L=next(q for q in z['axes']if q['span_comm']==6 and q['comm_rank']==6);K=next(q for q in z['axes']if q['common_kernel']==4 and q['comm_rank']==6)
    a=prep(T,L['h'],d,L,True);b=prep(T,K['h'],d,K,False);h=test(a+b)
    N=[];best=(0,None)
    for p,q in it.product(range(1,1<<len(a)),range(1,1<<len(b))):
       A=[v for j,v in enumerate(a)if (p>>j)&1];B=[v for j,v in enumerate(b)if (q>>j)&1]
       if any(V['f'].dot(U['paired'][V['h']])for U,V in it.product(A,B))and any(U['f'].dot(V['paired'][U['h']])for U,V in it.product(A,B)):continue
       if len(A)+len(B)+5<best[0]:continue
       Q=sp.Matrix.hstack(*(v['paired'][h]for v in A+B));W=ns(Q.T).T
       if not W.rows:continue
       d0=list(d);d0[h]=W.rows
       F=ranks(apply(T,h,W),d0)
       r=len(A)+len(B)+max(F);o=dict(p=p,q=q,charges=len(A)+len(B),ranks=F,bound=r)
       N.append(o);best=max(best,(r,o),key=lambda j:j[0])
    D0=[[str(U['f'].dot(V['paired'][U['h']]))for V in b]for U in a]
    D1=[[str(V['f'].dot(U['paired'][V['h']]))for V in b]for U in a]
    print(I[0],'pins',len(a),len(b),'A axis shared',h,'evaluations',D0,D1,'best',best,flush=True)
    pack=lambda V:[dict(h=Z['h'],functional=mat(Z['f']),paired=[mat(x)if x is not None else None for x in Z['paired']])for Z in V]
    R.append(dict(I=I,left=pack(a),right=pack(b),regular_axis=h,eval_left=D0,eval_right=D1,best=best[1],all=N))
 with Path('FMM-A1738-new-10cubed-two-flag-clean-pins-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
