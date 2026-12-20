"""Matched even structured circuit before and after the uniform 8+3 face fusions."""
from pathlib import Path
from collections import defaultdict,deque
from fractions import Fraction as F
from itertools import product
import sys,json,time,gzip,hashlib
from sympy import Matrix
from e12_circuit import N
from lita_square_circuit import build
from evaluate_mod_fmm import live
from complete_fmm_crop import rows
from importlib import import_module
from compile_E35_odd_steiner import construct
from compile_E35_punctured_band_cost import substitute_axis_factored
from exact_linear_tape_quotient import quotient
from install_E51_column_aggregate import load,read,normalize,norm
from E35_three_defect_triple_star_masks import archival
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit


def run(cert):
 p=Path(cert);t0=time.monotonic();J=json.loads(p.read_bytes());n=J['shape'][0];d=n//2;M=[frozenset(J[k+'_holes'])for k in 'ABC'];A0=J['baseline']['archive'];
 with gzip.open(A0,'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(U)
 P0=Matrix(construct.basis(d)[1].tolist()).T;G=[P0*Matrix(Q)for Q in J['gauge']];H=[T.inv().T for T in G];
 def sp(M):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in M.tolist()]
 G,H=[list(map(sp,A))for A in (G,H)];_,T,O,W,_,_=build(d,'full');Fwd=[];raw=[]
 for k in range(3):
    B=[]
    for order in ('left','right'):
        X,V=substitute_axis_factored(T[k],O[k],n,n,G[k],H[(k+1)%3],M[k],order);R=rows(X);Y=tuple(R(i)for i in V);B.append((X,V,Y))
    assert B[0][2]==B[1][2];Fwd.append(B);raw.append(B[0][2])
 source=defaultdict(deque)
 def canonical(w,V):
    R=[]
    for T in V:
        x,v=norm(T);w*=v;R.append(x)
    return w,tuple(R)
 for i,VV in enumerate(zip(*raw,strict=True)):
    if not all(VV):continue
    S0=[normalize(V)for V in VV];q=W[i]*S0[0][0]*S0[1][0]*S0[2][0];key=canonical(q,[tuple(V)for _,V in S0]);source[key].append(i)
 assert sum(map(len,source.values()))==r
 I=[source[canonical(w,V)].popleft()for w,V in U];sc=[]
 for i,j in enumerate(I):
    _,V=U[i];Q=[]
    for k in range(3):
        H0=dict(V[k]);Z=raw[k][j];a=next(iter(H0));q=Z[a]/H0[a];assert Z=={i:q*v for i,v in H0.items()};Q.append(q)
    assert W[j]*Q[0]*Q[1]*Q[2]==U[i][0];sc.append(Q[0]*Q[2])
 rel={i:[(j,F(v))for j,v in T]for i,T in J['pair_relations']};affected=defaultdict(list)
 for i,R in rel.items():
    for j,c in R:affected[j].append((i,c*sc[i]/sc[j]));assert j not in rel
 print('exact archive-match',r,'pair targets',len(rel),'affected free factors',len(affected),time.monotonic()-t0,flush=True)
 out=[]
 for after in (False,True):
    active=[j for j in range(r)if not after or j not in rel];rank=len(active);choices=[]
    for k,B in enumerate(Fwd):
        K=[]
        for opt,(T0,O0,_)in enumerate(B):
            X=[N(T0,O0[i])for i in I];
            if k==1:
                X=[W[i]*g for i,g in zip(I,X,strict=True)];Y=X[:]
                if after:
                    for j,R in affected.items():Y[j]=X[j]+sum(c*X[i]for i,c in R)
                X=Y
            K0=tuple(X[j].x for j in active);assert all(K0)
            for method in ('none','signed','projective'):
                T1,Z=(T0,K0)if method=='none'else quotient(T0,K0,method=='projective')[:2];reach,c=live(T1,Z);score=sum(c.values())+(rank-sum(1<=x<=n*n for x in reach)if k==2 else 0);K.append((score,opt,method,T1,Z))
        choices.append(min(K,key=lambda q:q[0]));print('after',after,'phase',k,choices[-1][:3],time.monotonic()-t0,flush=True)
    lin=sum(x[0]for x in choices);F1=[pack(T,O)[0]for _,a,b,T,O in choices];src=J['physical']if after else J['baseline'];name0=src['archive'].removesuffix('.txt.gz')+'-matched-structured';W0=[]
    FF=[(rows(T),O)for _,a,b,T,O in choices]
    for i in range(rank):
        V=[normalize(f(O[i]))for f,O in FF];u=V[0][0]*V[1][0]*V[2][0];assert u;W0.append((u,tuple(tuple(T0)for _,T0 in V)))
    with gzip.open(src['archive'],'rt')as f:
        Q0,q=load(f);assert Q0==S and q==rank
        for i,(V1,V2)in enumerate(zip(map(read,f),W0,strict=True)):assert canonical(*V1)==canonical(*V2),(after,i)
    Q0=archival(n,W0,name0,M);name=name0+'-live-tape.json.gz';C=dict(FMM_linear_tape_format=1,shape=S,rank=rank,linear=lin,masks=[sorted(z)for z in M],phases=F1,source_archive=Q0['archive'],source_archive_uncompressed_sha256=Q0['sha256_uncompressed']);
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(C,separators=(',',':')).encode());
    source_audit(name);adjoint(name);new=name.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(new);D=json.load(gzip.open(new,'rt'));out.append(dict(after=after,rank=rank,native=lin,adjoint=D['linear'],counts=D['counts'],tape=new));print(out[-1],flush=True)
 D=dict(certificate=p.name,matched=out,seconds=time.monotonic()-t0,scope='same source, exact same two masks, even full structured layout, left/right basis pullback, signed/projective quotients and factored reverse output on both routes; no timings/optimality claim')
 p.with_name(p.name.removesuffix('-certificate.json')+'-pair-arithmetic-matched.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
