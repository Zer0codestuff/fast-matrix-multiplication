"""Compile disjoint mixed transfers into factor-linear families and search projective equality events."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,ys
from F196_groupwise_row_column_exact_lines import terms_chart,exact_columns,sol
from F200_one_mixed_rank_two_line import blocks,check_mixed
from F201_whole_pivot_pencil_transfers import pencil
from F04_materialize_grouped_outer import put
from F98_exceptional_receiver_cancel import E
from F175_r45_independent_receiver_atlas import p
from compose_E20_exact_rectangular import pack
from five_cut_transport import ROOT

def store_poly(A):
    return [str(x) for x in A]
def norm(A):
    a=next(x for x in A if x);return tuple(x/a for x in A)
def vt(X):return X.entries()
def factor_affine(M,D):
    L,R=rankfactor(M);r=L.ncols();i,j=ys(L.transpose()),ys(R)
    left=rows(L,i).inv()*rows(E(M.nrows()),i);right=cols(E(M.ncols()),j)*cols(R,j).inv()
    A,B,C,D0=blocks(M,D);assert not any(D0.entries())
    out=[]
    if not any(C.entries()):
       R1=left*D;assert L*R1==D
       for u in range(r):out.append((vt(cols(L,[u])),[0]*L.nrows(),vt(rows(R,[u])),vt(rows(R1,[u]))))
    elif not any(B.entries()):
       L1=D*right;assert L1*R==D
       for u in range(r):out.append((vt(cols(L,[u])),vt(cols(L1,[u])),vt(rows(R,[u])),[0]*R.ncols()))
    else:
       assert r==2 and check_mixed(M,D)
       x=cols(B,[ys(B)[0]]);a=next(v for v in range(2)if x[v,0]);W=fmpq_mat([u+v for u,v in zip(x.tolist(),cols(E(2),[1-a]).tolist(),strict=True)])
       L2=L*W;R2=W.inv()*R;left=W.inv()*left
       l=cols(L2,[0]);Rb0=rows(R2,[0]);Rb1=rows(left*D,[0]);c=cols(L2,[1]);b=rows(R2,[1])
       U=D-l*Rb1;z=next(i for i,w in enumerate(b.entries())if w);C1=cols(U,[z])/b[0,z];assert C1*b==U
       out=[(vt(l),[0]*L.nrows(),vt(Rb0),vt(Rb1)),(vt(c),vt(C1),vt(b),[0]*R.ncols())]
    for g in (0,-1,1):
       z=fmpq_mat(M.nrows(),M.ncols())
       for a,b,c,d in out:
          u=[x+g*y for x,y in zip(a,b,strict=True)];v=[x+g*y for x,y in zip(c,d,strict=True)]
          z+=fmpq_mat([[x*y for y in v]for x in u])
       assert z==M+g*D
    return out

def same_parameter(a,b,c,d):
    f=fmpq_poly()
    for i,j in combinations(range(len(a)),2):
       x,y,z,t=a[i],b[i],c[i],d[i];X,Y,Z,T=a[j],b[j],c[j],d[j]
       w=fmpq_poly([x*Z-X*z,x*T+y*Z-X*t-Y*z,y*T-Y*t])
       if not w:continue
       f=f.gcd(w)if f else w
       if f.degree()<=0:return []
    return [z for z,r in f.roots()]if f else []

def independent_parameter(a,b,c,d):
    # A+tb = lambda(C+ud); linear equations in (t,lambda,lambda*u).
    M=fmpq_mat([[y,-z,-t]for y,z,t in zip(b,c,d,strict=True)])
    R=fmpq_mat([[-x]for x in a]);v=sol(M,R)
    if v is None:return []
    L=null(M);U=[v]+[v+e*cols(L,[j])for j in range(L.ncols())for e in (-2,-1,1,2)]
    return [(x[0,0],x[2,0]/x[1,0])for x in U if x[1,0]]

def run(tan,fam):
    tt=time.perf_counter();J=json.loads(Path(tan).read_text());q=tuple(J['shape']);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V0=exported(f);T=unpack(q,V0)
    n0=sum(q[j]*q[(j+1)%3]for j in range(3));n=len(T);Z=fmpq_mat(n*n0,len(J['tangent']))
    for j,A in enumerate(J['tangent']):
       for i,w in A:Z[i,j]=w
    G,N,U,M,V,r0=terms_chart(T,q,Z);rr,cc=M[0].nrows(),M[0].ncols()
    J0=json.loads(Path(fam).read_text());W=[z for A in J0['records']for z in A['exact_lines']];I=[{i for i in z['changed']}for z in W];choose=[]
    for i,S in enumerate(I):
       if all(S.isdisjoint(I[j])for j in choose):choose.append(i)
    print('disjoint families',choose, [sorted(I[j])for j in choose],flush=True)
    F=[]
    for i,g in enumerate(G):
       X=[k for k,j in enumerate(choose)if i in I[j]];assert len(X)<=1
       j=X[0] if X else -1
       D=exact_columns(V[i]*fmpq_mat(W[choose[j]]['direction']),rr,cc)[0]if X else fmpq_mat(rr,cc)
       a=N[g[0]].entries()
       for B,C,D,E in factor_affine(M[i],D):F.append((a,(B,C),(D,E),j,i))
    assert len(F)==63
    def shape0(t):
       V=[]
       for a,(b,c),(d,e),k,i in F:
          z=t[k] if k>=0 else 0
          G=(a,[x+z*y for x,y in zip(b,c,strict=True)],[x+z*y for x,y in zip(d,e,strict=True)])
          assert all(any(A)for A in G)
          V.append((Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(X)if w}for X in G)))
       Q,Z=pack(q,V);assert check_q(Q,unpack(Q,Z));return Q,Z
    events=[];E0=[{fmpq(-1),fmpq(0),fmpq(1)} for j in choose]
    for h in (1,2):
       for i,j in combinations(range(n),2):
          a,b=F[i][h];c,d=F[j][h];u,v=F[i][3],F[j][3]
          if not any(b):u=-1
          if not any(d):v=-1
          if min(u,v)<0:
             if max(u,v)<0:continue
             if v<0:v=u
             if u<0:u=v
          if norm(a)==norm(c):continue
          if u==v:L=[(x,x)for x in same_parameter(a,b,c,d)]
          else:L=independent_parameter(a,b,c,d)
          for x,y in L:
             E0[u].add(x);E0[v].add(y);events.append(dict(leg=h,pair=[i,j],params=[(u,str(x)),(v,str(y))]))
    kind=lambda R:((len([x for x in R if x>1]),sum(x-1 for x in R if x>1)))
    iv=[sorted(S)for S in E0];print('events',len(events),'sizes',list(map(len,iv)),flush=True)
    baseline=None;best=None;O0=[];visited=set()
    for t in product(*iv):
       H=[]
       for h in (1,2):
          R=[]
          for a,(b,c),(d,e),k,i in F:
             z=t[k]if k>=0 else 0;X,Y=(b,c)if h==1 else(d,e)
             R.append(norm([x+z*y for x,y in zip(X,Y,strict=True)]))
          H.append(Counter(Counter(R).values()))
       V=sum(2*sum(x*(j-1)for j,x in a.items()if j>1)for a in H);cand=(V,tuple(tuple(sorted(x.items()))for x in H))
       if not any(t):baseline=cand
       if best is None or cand>best:
          best=cand;O0=[t]
       elif cand==best and len(O0)<10:O0.append(t)
    Z=[]
    for i,t in enumerate(O0):
       Q,V0=shape0(t);name=f'3x3x9_m63_Q_F212-affine-projective-{i}.txt.gz';Z.append(dict(parameters=list(map(str,t)),file=name,sha=put(p/name,Q,n,iter(V0))))
    R=dict(source=J['source'],family_dimension=len(choose),disjoint_group_supports=[sorted(I[j])for j in choose],fixed_group_ranks=list(map(len,G)),factor_affine=[dict(A=store_poly(a),B=[store_poly(x)for x in B],C=[store_poly(x)for x in C],parameter=k,group=i)for a,B,C,k,i in F],exact_events=events,states=list(map(len,iv)),baseline=baseline,best=best,certified_schemes=Z,seconds=time.perf_counter()-tt,scope='Disjoint exact affine group rank-preserving lines and explicit factor-affine lift. Finite event grid samples coincident projective-line families, complete for isolated pair intersections. No new rank assertion.')
    (p/'F212-3x3x9-EXACT-AFFINE-FAMILY-AND-PROJECTIVE-EVENTS.json').write_text(json.dumps(R,indent=2)+chr(10));print({k:v if k not in ('factor_affine','exact_events')else len(v)for k,v in R.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
