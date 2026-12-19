"""Exhaustive exact rebase along one fixed axis, then one cross-axis flip and its determinant drop."""
from fmm_a270_same_factor_simultaneous_semisimple import null_columns,group,F,sp,tensor
from fmm_a06_quotient_flip import Elim
from fmm_a03_targeted_flips import render
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json, argparse, time

def rank2(vs):
 J={}
 for x in vs:
    while x:
       j=x.bit_length()-1
       y=J.get(j)
       if y is None:J[j]=x;break
       x^=y
 return len(J)

def bit(a):return sum((int(x)&1)<<i for i,x in enumerate(a))
def mul(M,x):return [sum(a*b for a,b in zip(r,x)) for r in zip(*M)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cast(v):return [F(t) for t in v]
def xs_from_basis(R):
 # A nonzero product of two bilinear forms can be witnessed by vectors of support at most two.
 return R+[[a+b for a,b in zip(x,y)] for x,y in combinations(R,2)]
def mapcol(f,x):return [sum(x[i]*r[j] for i,r in enumerate(f)) for j in range(len(f[0]))]
def coeff(X,n):return [X.get(i,F(0)) for i in range(n)]

def move_group(T,i,j,B,x,y):
 assert dot(x,y)==1
 ys=next(q for q,v in enumerate(y) if v)
 cols=[x]+[[F(int(w==s))-(y[s]/y[ys])*int(w==ys) for w in range(len(y))] for s in range(len(y)) if s!=ys]
 P=sp.Matrix(cols).T;Q=P.inv().T
 assert list(map(F,Q[:,0]))==y
 A=[T[r][i] for r in B];C=[T[r][j] for r in B]
 for u,r in enumerate(B):T[r][i]=mul(A,cast(P[:,u]));T[r][j]=mul(C,cast(Q[:,u]))

def exact_drop(shape,T,G,A,B,i,j,k,g,h,x,z,y,pivroot,out):
 T=[[cast(v) for v in q] for q in T];L=G[g];M=G[h];l,m=L[0],M[0]
 for b,v in zip(L,A[g]):T[b][i]=cast(v)
 for b,v in zip(M,A[h]):T[b][i]=cast(v)
 t=dot(x,y);assert t;y=[v/t for v in y]
 v=next(s for s,a in enumerate(z) if a);q=[F(1,z[v]) if s==v else F(0) for s in range(len(z))]
 move_group(T,i,j,L,x,y);move_group(T,i,j,M,z,q);assert T[l][i]==T[m][i]
 C=[tensor(T[s][k],T[s][j]) for s in range(len(T))];K=Elim(C)
 r,c=K.reduce(tensor(T[m][k],T[l][j]),trace=True);assert not r
 c={a:-b for a,b in c.items()};d=c.get(l,F(0))-c.get(m,F(0));assert d and d==pivroot/t
 lam=-1/d
 T[l][k]=[a+lam*b for a,b in zip(T[l][k],T[m][k])]
 T[m][j]=[a-lam*b for a,b in zip(T[m][j],T[l][j])]
 C=[tensor(T[s][k],T[s][j]) for s in range(len(T))];values={}
 for s,t in c.items():
    for r,v in C[s].items():values[r]=values.get(r,0)+t*v
 assert not any(values.values())
 u=next(s for s,v in c.items() if v)
 for s,v in c.items():
    if s!=u:T[s][i]=[a-v/c[u]*b for a,b in zip(T[s][i],T[u][i])]
 n0=len(T);T=[tuple(v) for s,v in enumerate(T) if s!=u and all(any(r) for r in v)];assert len(T)<n0
 p=out.with_name(out.stem+'-RANK312-candidate.json');render(shape,T,p)
 return dict(scheme=str(p),rank=len(T),lambda_=str(lam),pivot=u,dependent_columns=[[s,str(v)] for s,v in sorted(c.items())])

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.seed.read_bytes());T=[Z[s] for s in 'uvw'];R=len(T[0]);Q=[];E=None;start=time.monotonic()
 assert all(abs(v) in (0,1) for X in T for r in X for v in r)
 for k in range(3):
    G,sg=group(T,k);W=[tuple(sg[I[0]]*v for v in T[k][I[0]]) for I in G];T0=[[None]*3 for _ in range(R)]
    for i in range(3):
       if i==k:continue
       j=3-i-k
       A=[[[sg[l]*v for v in T[i][l]] for l in B] for B in G];B=[[T[j][l] for l in g] for g in G]
       for g,L in enumerate(G):
          for u,r in enumerate(L):T0[r][k]=W[g];T0[r][i]=A[g][u];T0[r][j]=B[g][u]
       Ab=[list(map(bit,b)) for b in A];assert all(rank2(b)==len(b) for b in Ab)
       C=[tensor(cast(T0[s][k]),cast(T0[s][j])) for s in range(R)];K=Elim(C)
       cnt=Counter();out=[]
       for g,h in combinations(range(len(G)),2):
          cnt['unordered_group_pairs']+=1
          U=Ab[g]+Ab[h]
          if rank2(U)==len(U):continue
          cnt['mod2_overlap']+=1
          _,N=null_columns([{q:F(v) for q,v in enumerate(b) if v} for b in A[g]+A[h]])
          if not N:continue
          cnt['exact_overlap']+=1
          for u,v in ((g,h),(h,g)):
             m,n=len(G[u]),len(G[v]);X=[cast(coeff(z,m+n)[:m]) if u==g else [-w for w in coeff(z,m+n)[len(G[g]):]] for z in N];Y=[[-w for w in coeff(z,m+n)[m:]] if u==g else coeff(z,m+n)[:len(G[g])] for z in N]
             assert all(mul(A[u],x)==mul(A[v],y) for x,y in zip(X,Y))
             P=[];S=[]
             for b in B[u]:
                f,c=K.reduce(tensor(cast(W[v]),cast(b)),trace=True);P.append(f);S.append({r:-t for r,t in c.items()})
             _,V=null_columns(P)
             row=dict(groups=[G[u],G[v]],intersection_dimension=len(N),cross_dyad_in_span_dimension=len(V))
             out.append(row)
             if not V:continue
             cnt['oriented_cross_in_projection']+=1
             V=[coeff(z,m) for z in V]
             def lcalc(x,z,y):
                Cg=[sum(t*q.get(r,0) for t,q in zip(y,S)) for r in G[u]]
                Ch=[sum(t*q.get(r,0) for t,q in zip(y,S)) for r in G[v]]
                return dot(x,Cg)-dot(z,Ch)
             U0=[(x,z) for x,z in zip(X,Y)]+[([a+b for a,b in zip(x,t)],[a+b for a,b in zip(y,s)]) for (x,y),(t,s) in combinations(zip(X,Y),2)]
             C0=any(dot(x,y) for x,y in product(X,V));J0=any(lcalc(x,z,y) for (x,z),y in product(zip(X,Y),V))
             row.update(pairing_nonzero=C0,determinant_slope_nonzero=J0)
             if C0:cnt['oriented_compatible_pairing']+=1
             if J0:cnt['oriented_nonzero_slope']+=1
             if not(C0 and J0):continue
             q=next(((x,z,y,lcalc(x,z,y)) for (x,z),y in product(U0,xs_from_basis(V)) if dot(x,y) and lcalc(x,z,y)),None)
             if q is None:
                # Grid for full interpolation, only used for a successful direction.
                X1=[cast(z) for z in product(range(3),repeat=len(X)) if any(z)];Y1=[cast(z) for z in product(range(3),repeat=len(V)) if any(z)]
                q=next((x,z,y,lcalc(x,z,y)) for u0,v0 in product(X1,Y1) for x,z,y in [(mul(X,u0),mul(Y,u0),mul(V,v0))] if dot(x,y) and lcalc(x,z,y))
             E=exact_drop(Z['n'],T0,G,A,B,i,j,k,u,v,*q,a.out);row['rank_drop']=E;break
          if E:break
       D=dict(fixed_first='uvw'[k],fixed_second='uvw'[i],counts=cnt,crosses=out,full_scan=not bool(E));Q.append(D)
       print(dict(axis=(D['fixed_first'],D['fixed_second']),counts=cnt,elapsed=time.monotonic()-start),flush=True)
       if E:break
    if E:break
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),m=R,modes=Q,rank_drop=E,scope='Any Q GL rebasing of arbitrary exact same-factor groups in one first axis; one flip in a different second common factor; eliminate a slot by dependence in the pair projection opposite that second axis. The other opposite projections and further flips are not included.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
