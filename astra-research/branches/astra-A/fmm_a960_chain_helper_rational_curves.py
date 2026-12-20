"""Integrate transverse exact tangent directions after a known non-affine move."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=6)
p.add_argument('--offset',type=int,default=0);p.add_argument('--orders',type=int,default=7);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a954_helper_tangent_newton_lift.py').read_text()
k=s.index("s=Path('fmm_a951");l=s.index('out=[];saved=[]')
S=s[k:l].replace('J=flint.fmpz_mat([[eq[i].get(j,0)for j in range(len(vs))]for i in M])',
                 'J=flint.fmpq_mat([[str(eq[i].get(j,0))for j in range(len(vs))]for i in M])')
requested_offset=a.offset
exec(S,globals())
a.offset=requested_offset
E=[e for e in json.load(open('FMM-A954-helper-tangent-newton-lift.json'))if 'verified_curve'in e]
def primitive(d):
    k=min(d);q=d[k];return tuple(sorted((i,x/q)for i,x in d.items()))
out=[]
for d in E[a.offset:a.offset+a.limit]:
    if time.monotonic()>deadline:break
    h=d['helpers'];R=d['verified_curve'];D=list(map(Q,R['denominator']))
    A=[[[list(map(Q,v))for v in t]for t in V]for V in R['factor_numerator']]
    s=next(x for x in map(Q,[1,-1,2,-2])if sum(y*x**i for i,y in enumerate(D)))
    q=sum(y*s**i for i,y in enumerate(D));dq=sum(i*y*s**(i-1)for i,y in enumerate(D)if i)
    U=evaluate(A,s);T=[[[x/q for x in v]for v in z]for z in U]
    V=[[[sum(j*A[j][i][k][r]*s**(j-1)for j in range(1,len(A)))/q
          -v[r]*dq/q for r in range(len(w))]for k,(w,v)in enumerate(zip(z,T[i]))]for i,z in enumerate(A[0])]
    for i,t in enumerate(T):
        c=Q(0)
        for k in (0,1):
            j=next(j for j,x in enumerate(t[k])if x)
            x=V[i][k][j]/t[k][j];c+=x
            V[i][k]=[y-x*z for y,z in zip(V[i][k],t[k])]
        V[i][2]=[y+c*z for y,z in zip(V[i][2],t[2])]
    rad=primitive({(i,k,j):x for i,z in enumerate(V)for k,v in enumerate(z)for j,x in enumerate(v)if x})
    S,_=directions(T,None);L=[u for u in S if any(k[0]>=14 for k in u)and primitive(u)!=rad]
    win=None;tested=0
    M,vs,J=variables(T);Mi=set(M);prep=None
    for ds in L[:4]:
        if time.monotonic()>deadline:break
        tested+=1;X=[T,pack(T,ds)];status='budget'
        for n in range(2,a.orders+1):
            if time.monotonic()>deadline:break
            rhs=coefficient(X,n)
            if any(k not in Mi for k in rhs):status='obstructed absent monomial';break
            if not rhs:X.append(pack(T,{}));status='extended';continue
            if prep is None:prep=prepare(J)
            rows,cols,W,Jp=prep;R0=flint.fmpq_mat([[str(-rhs.get(i,0))]for i in M])
            v=W*flint.fmpq_mat([[R0[i,0]]for i in rows])
            if Jp*v!=R0:status='obstructed exact consistency';break
            X.append(pack(T,{vs[j]:Q(str(v[i,0]))for i,j in enumerate(cols)if v[i,0]}))
            status='extended'
        if status=='extended' and len(X)>=5:
            fit0=fit(X)
            if fit0:
                d0,Y0=fit0;r=max(len(d0),len(Y0))-1;local=expand(T)
                ok=all(expand(evaluate(Y0,Q(x)))=={k:y*sum(c*Q(x)**i for i,c in enumerate(d0))**3 for k,y in local.items()
                          if y*sum(c*Q(x)**i for i,c in enumerate(d0))**3}for x in range(3*r+1))
                if ok:
                    win=dict(denominator=[str(x)for x in d0],factor_numerator=[
                         [[[str(x)for x in v]for v in t]for t in M0]for M0 in Y0])
                    break
    out.append(dict(helpers=h,first_parameter=str(s),tested=tested,verified_curve=win))
    print(h,'first',s,'transverse tests',tested,'new exact curve',bool(win),flush=True)
with Path(f'FMM-A960-chain-helper-rational-curves-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),'exact transverse curves',sum(bool(x['verified_curve'])for x in out),flush=True)
