"""Interpret masked exact even pair relations in the unscaled native triangle stencil."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as F
import gzip,sys,json,time
from sympy import Matrix
from install_E51_column_aggregate import load,read
from compile_E35_odd_steiner import ROOT,construct
from audit_even_LITA_star_extra_tags import tags


def symbolic(tag):
 k,(i,j,h),b=tag;c=3 if b else 0;sw=-1 if b else 1
 def A(kind,r,s):return ({0:1,1:2,2:-1,3:3}[kind],r,s)
 def C(kind,r,s):return ({0:1,1:2,2:-1,3:-2}[kind],r,s)
 if k=='cube':
    V=[A(b,a,c)for a,c in ((i,j),(j,h),(h,i))];W=[C(b,a,c)for a,c in ((i,j),(j,h),(h,i))]
 else:
    assert k=='tri';a,c=(1,2)if b else (2,1);u=A(b,i,j);v=C(b,j,h)
    V=[A(a,j,h),A(c,h,i),(-u[0],u[1],u[2])];W=[C(a,h,i),C(c,i,j),(-v[0],v[1],v[2])]
 return V,[(x*sw,j,k)for x,j,k in W]


def run(cert,rel,tagsfile):
 t0=time.monotonic();P=json.loads(Path(cert).read_text());J=json.loads(Path(rel).read_text());N=json.loads(Path(tagsfile).read_text());n=P['shape'][0];d=n//2
 G=[Matrix(a)for a in P['gauge']];H=[T.inv().T for T in G];G,H=[[[tuple((i,F(v))for i,v in enumerate(R)if v)for R in M.tolist()]for M in X]for X in [G,H]];M=[set(P[x+'_holes'])for x in 'ABC'];U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;D=U._Lift(n);A={(tag[0],tag[1],tag[2]):W for tag,W in zip(tags(d),U._triangles(D))}
 with gzip.open(J['archive'],'rt')as f:S,r=load(f);U0=list(map(read,f));assert r==len(U0)
 def project(F0,k):
    Y=defaultdict(F);h=(k+1)%3
    for idx,v in F0.numerators.items():
        x,y=divmod(idx,n);q=F(v,F0.denominator)
        for (i,u),(j,w)in product(G[k][x],H[h][y]):
            if i*n+j not in M[k]:Y[i*n+j]+=q*u*w
    return {i:v for i,v in Y.items()if v}
 rels=J['relations']['1'];T=[];error=Counter();examples=[]
 for (i,U),K in zip(rels,N['relations'],strict=True):
    q={int(j):F(v)for j,v in U};q[i]=F(-1);nt={j:(t,tuple(V),a)for j,(t,V,a)in K['terms']}
    if not all(t[0]in ('tri','cube')and d not in t[1]for t in nt.values()):continue
    C0=defaultdict(F);by=defaultdict(list)
    for j,w in q.items():
        tag=nt[j];raw=A[tag];U0j=U0[j][1];v=w
        for k in (0,2):
            Q=project(raw[k],k);L=dict(U0j[k]);assert set(Q)==set(L);a=next(iter(Q));g=Q[a]/L[a];assert Q=={i:g*x for i,x in L.items()};v/=g
        _a,_c=symbolic(tag);z=by[tuple(sorted(tag[1]))];z.append((tag[0],tag[1],tag[2],v))
        for (a,i0,j0),(c,k,h) in product(_a,_c):C0[abs(a),i0,j0,abs(c),k,h]+=v*(1 if a*c>0 else -1)
    y=sum(bool(q)for q in C0.values());error[y]+=1
    S0=[(key,[(t,a,b,str(v))for t,a,b,v in r])for key,r in sorted(by.items())]
    T.append(dict(row=i,terms=sum(map(len,by.values())),triangles=S0,free_symbolic_residuals=y,max_coefficient_bits=max(max(v.numerator.bit_length(),v.denominator.bit_length())for L in by.values()for t,j,b,v in L)))
    if len(examples)<4:examples.append({k:str(v)for k,v in C0.items()if v})
 O=dict(source=str(cert),relations=str(rel),completed=len(T),symbolic_residuals=dict(error),first_symbolic_residuals=examples,triangles=T,seconds=time.monotonic()-t0);Path('B-EVEN-TRIANGLE-TETRA-NATIVE-SYMBOLIC.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k not in ('first_symbolic_residuals','triangles')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(*sys.argv[1:4])
