"""Create new exact same-factor contacts with the sole remaining nonternary product."""
from fmm_a162_rational_rescaling_pool import *
from fmm_a06_quotient_flip import Elim
from fmm_a26_integral_smith_basis import smith
from fmm_a03_targeted_flips import render
from flint import fmpz_mat
import math

def egcd(a,b):
 if not b:return (abs(a),1 if a>=0 else -1,0)
 g,x,y=egcd(b,a%b);return g,y,x-(a//b)*y

def comp(theta):
 t=list(theta);h=len(t);E=[[int(i==j) for j in range(h)] for i in range(h)]
 for i in range(1,h):
    p,q=t[0],t[i]
    if q==0:continue
    g,x,y=egcd(p,q);a,b=E[0],E[i];E[0]=[x*u+y*v for u,v in zip(a,b)];E[i]=[-q//g*u+p//g*v for u,v in zip(a,b)];t[0],t[i]=g,0
 if t[0]<0:E[0]=[-x for x in E[0]];t[0]=-t[0]
 assert t==[1]+[0]*(h-1)
 E0=fmpz_mat(E);M=E0.solve(fmpz_mat([[int(i==j) for j in range(h)] for i in range(h)]));P=[[int(M[i,j].numerator) for j in range(h)] for i in range(h)];assert all(int(M[i,j].denominator)==1 for i,j in product(range(h),repeat=2));assert [x[0] for x in P]==list(theta)
 return P,E

def left(U,A):return [tuple(sum(a*x for a,x in zip(w,v)) for v in zip(*A)) for w in U]
def optimal(t):
    w,s=primitive_triple(t);assert s.denominator==1;z=abs(s.numerator);out0=None
    for a0 in range(1,z+1):
        if z%a0:continue
        for b in range(1,z//a0+1):
            if (z//a0)%b:continue
            c=z//(a0*b);X=tuple(tuple(y*t for t in v) for v,y in zip(w,(a0,b,c*(1 if s>0 else -1))))
            value=cost([X]);
            if out0 is None or value<out0[0]:out0=value,X
    return out0[1]

def cost(X):
 Y=[abs(t) for w in X for r in w for t in r];return max(Y),sum(x>1 for x in Y),sum(bool(x) for x in Y)

def run(T):
 U=[primitive_triple(t) for t in T];dirty=[i for i,t in enumerate(T) if cost([t])[0]>1];assert len(dirty)==1;o=dirty[0];bad=next(k for k in range(3) if max(abs(x) for x in T[o][k])>1)
 G=[defaultdict(list) for _ in range(3)];
 for i,(w,s) in enumerate(U):
    for k in range(3):G[k][w[k]].append(i)
 base=cost(T);best=base;win=None;cnt=Counter();report=[]
 for axis in (j for j in range(3) if j!=bad):
    tgt=U[o][0][axis];v={i:F(x) for i,x in enumerate(tgt) if x};
    for k in (i for i in range(3) if i!=axis):
       j=3-k-axis
       for g,L in G[k].items():
          if len(L)<2 or o in L:continue
          A=[{i:F(v) for i,v in enumerate(U[s][0][axis]) if v} for s in L]
          try:Q=Elim(A)
          except ValueError:
              cnt['dependent_same_axis_groups']+=1;continue
          cnt['full_rank_groups_tested']+=1
          x,c=Q.reduce(v,trace=True)
          if x:continue
          d,A0,C0=smith(list(map(list,zip(*(U[s][0][axis] for s in L)))));assert len(A0)==len(L)
          D=Elim([{i:F(v) for i,v in enumerate(w) if v} for w in A0]);x,c=D.reduce(v,trace=True);assert not x
          theta=[-c[i] if i in c else F(0) for i in range(len(L))];assert all(q.denominator==1 for q in theta)
          P,P0=comp([int(x) for x in theta]);h=len(L)
          M=[tuple(int(U[s][1])*b for b in U[s][0][j]) for s in L];Y=left(C0,M);Y=[tuple(g*x for x in u) for g,u in zip(d,Y)]
          A1=left(list(map(list,zip(*P))),A0);assert A1[0]==tgt
          Y1=left(P0,Y)
          S=[list(T[i]) for i in L];
          for r,(a,b) in enumerate(zip(A1,Y1)):
             assert any(a) and any(b);S[r][axis]=a;S[r][j]=b;S[r][k]=g
          O=list(U[o][0]);k0=3-axis-bad;O[k0]=tuple(x*int(U[o][1]) for x in O[k0]);report.append(dict(common_axis=k,expose_axis=axis,terms=L,coordinates_in_saturated_space=list(map(int,theta)),same_axis_ranks=len(L),fits=[]))
          for t in (-3,-2,-1,1,2,3):
             X=[list(v) for v in S];Z=list(O);Z[bad]=tuple(x+t*y for x,y in zip(O[bad],S[0][bad]));X[0][k0]=tuple(x-t*y for x,y in zip(S[0][k0],O[k0]));
             if not any(Z[bad]) or not any(X[0][k0]):continue
             V=list(T);V[o]=optimal(Z)
             for i,w in zip(L,X):V[i]=optimal(w)
             q=cost(V);report[-1]['fits'].append(dict(shear=t,cost=q));
             if q<best:best=q;win=V
 return dirty,bad,base,best,win,cnt,report

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();sh,T=data(a.seed);sh0=list(sh)
 d,k,best0,best,V,C,R=run(T);f=None
 if V is not None:
    f=a.out.with_name(a.out.stem+'-EXACT.json');render(sh,[[tuple(map(F,v)) for v in w] for w in V],f)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),outlier=d,bad_axis=k,baseline=list(map(int,best0)),best=list(map(int,best)),
    exact_derived_win=f and str(f),counts=C,contacts=R,
    scope='All original equal-axis groups and both useful new contact axes. Saturated column bases allow an integer refactor at the same rank for every rational span contact. Only the bounded displayed shears and one unimodular completion tested after contact.'),q,indent=2);q.write('\n')
 print(dict(outlier=d,bad_axis=k,initial=best0,best=best,counts=C,groups=len(R),win=str(f)),flush=True)
if __name__=='__main__':main()
