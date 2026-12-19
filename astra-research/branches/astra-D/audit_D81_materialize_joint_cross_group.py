"""Flat exact D81 witnesses with pin-checked Orly direct append and banked leaf identities."""
from pathlib import Path
from collections import Counter
from itertools import product,accumulate
from fractions import Fraction as F
from math import lcm
import hashlib,json,sys,gzip,time,os
from sympy import Matrix,zeros
from audit_D41_public_leaf_export import normal,encode
from audit_D43_materialize_dyadic_6d_witness import save,orient
from verify_tensor import read
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_D57_materialize_missing_axis_shear import emit
import audit_D79_cross_group_physical as P

D,E,ROOT=P.D,P.E,P.ROOT
PATH={
 (22,22,22):E/'22x22x22_m5130_Q_even_F04-inner-LITA.txt.gz',
 (22,22,23):ROOT/'.local/odd2/22x22x23_m5413_Q.txt.gz',
 (22,22,24):D/'22x22x24_m5811_Q_D81-direct-append.txt.gz',
 (22,23,23):ROOT/'.local/odd1/22x23x23_m5700_Q.txt.gz',
 (22,23,24):E/'22x23x24_m6120_Q_F34-direct-append.txt.gz',
 (22,24,24):D.parent/'astra-C'/'22x24x24_m6282_triangle_bridge_Q.txt.gz',
 (23,23,24):ROOT/'.local/expanded/23x23x24_m6310_Q.txt.gz',
 (23,24,24):ROOT/'.local/rebuilt/23x24x24_m6392_Q.txt.gz',
 (24,24,24):E/'24x24x24_m6476_Q_even_F07S-inner-LITA.txt.gz',
}
def read0(path):
    d,S,ring,L,hs=read(path);assert ring=='Q' and L=='trace';return d,[(w,(x,y,z))for w,x,y,z in S],hs
def leaf5811():
    p=D/'D81-Orly-2x22x22-r681.json';raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest();assert sha=='1c1e2c26d6025d4916d8b46f3ea89db25cb106dc58c966c16420e34b56cff6ee'
    J=json.loads(raw);S=[]
    for i in range(J['m']):
        z=[normal(zip(J[e+'_sparse'][str(i)]['i'],map(F,J[e+'_sparse'][str(i)]['c']),strict=True))for e in 'uvw'];a,b,c=[v[0]for v in z]
        S.append((a*b*c,tuple(v[1]for v in z)))
    T=(tuple(J['n']),S);assert len(S)==681 and T[0]==(2,22,22)
    a='2x22x22_m681_Q_D81-Orly-public.txt.gz';z1=save(D/a,T[0],681,S);print(a,z1,flush=True)
    H,U,z0=read0(PATH[(22,22,22)]);assert H==(22,22,22) and len(U)==5130
    Y=orient(T,(22,22,2))[1]
    def parse():
       for r,Z in ((0,U),(22,Y)):
           for w,(X,B,C) in Z:
               m=22 if not r else 2
               B=[(j//m*24+j%m+r,v)for j,v in B];C=[(j+22*r,v)for j,v in C]
               yield w,(X,B,C)
    z2=save(PATH[(22,22,24)],(22,22,24),5811,parse());(D/'D81-leaf5811-provenance.json').write_text(json.dumps(dict(dims=[22,22,24],rank=5811,sha=z2,leaves=[(a,681,z1,sha),(str(PATH[(22,22,22)].relative_to(ROOT)),5130,z0)],direct_sum_axis=2),indent=2)+'\n');print(PATH[(22,22,24)].name,z2,flush=True)

def configure(basis):
    J=P.J;P.S=next(x for x in J['results']if x['basis']==basis);S=P.S;P.C=Matrix(S['gauge']);G=P.C[:,:5];I=P.C.inv()[:5,:]
    raw=[]
    for i,j in J['groups']:
        M=zeros(20,10)
        for t in (i,j):
            A,B,C=[Matrix(P.Q[e],P.Q[(e+1)%3],lambda a,b:P.T[t][e].get((a,b),0))for e in range(3)]
            w=next(x for x in A if x);M+=w*Matrix(list(B*G))*Matrix(list(I*C)).T
        raw.append(M)
    X=raw[:]
    for z in S['changes']:
        M=Matrix(z['left'])*Matrix(z['right']);i=z['pivot'];X[i]=X[i]+F(z['negative'])*M
        for j,k in z['receivers']:X[j]=X[j]+F(k)*M
    for a,b in product(range(2),range(4)):assert sum((A[a,b]*(M-N)for A,M,N in zip(P.At,X,raw)),zeros(20,10))==zeros(20,10)
    for (U,V),d,M in zip(S['factorization'],S['new_ranks'],X,strict=True):
        assert M.rank()==d
        if d:assert Matrix(U)*Matrix(V)==M
    P.High=X

def build(Z,mode='D81'):
    if mode=='D82':configure(Z['basis']);Z=dict(**Z,p7_gauge=Z['gauges'][2]);Z['gauges']=Z['gauges'][:2]
    t=time.time();a,b,C=map(Matrix,[*Z['gauges'],Z['p7_gauge']]);assert C==P.C;J=P.J;P.A,P.B,P.A0,P.B0=a,b,a.inv(),b.inv();I=[a.inv(),b.inv(),C.inv()];O=[a,b,C];P.N=[]
    for U in P.T:
        w=next(v for p,v in sorted(U[0].items()) if v);M=[I[j]*Matrix(P.Q[j],P.Q[(j+1)%3],lambda a,b:U[j].get((a,b),0))*O[(j+1)%3]for j in range(3)];P.N.append((w,*M))
    assert exact(tuple(tuple(P.sparse(v)for v in S[1:])for S in P.N))==3136
    M=tuple(Z['orientation']);counts=Counter();q,h=Z['q'];assert h==1;W=Z['partitions'];K=[]
    for (i,j),A0,d in zip(J['groups'],P.At,P.S['new_ranks'],strict=True):
        R=P.A0*A0*P.B
        zs=[P.N[g][2]for g in (i,j)];ys=[P.N[g][3]for g in (i,j)]
        if d:
            L,R0=map(Matrix,P.S['factorization'][len(K)]);assert L*R0==P.High[len(K)]
            for s in range(d):
                zs.append(P.B0*Matrix(4,5,lambda i,j:L[5*i+j,s]))
                ys.append(Matrix(5,2,lambda i,j:R0[s,2*i+j])*P.A)
        x=min(max(W[0][i]for i in range(2)if any(R[i,:])),max(W[0][i]for Y in ys for i in range(2)if any(Y[:,i])))
        y=min(max(W[1][j]for j in range(4)if any(R[:,j])),max(W[1][j]for Y in zs for j in range(4)if any(Y[j,:])))
        K.append((x,y,2*q+d))
    assert Counter(K)=={tuple(k):v for k,v,n in Z['leaves']}
    pfx='x'.join(map(str,M));spool=D/(pfx+'-'+mode+'-rowspool.gz');N=0;z0=0;ledger=[];bank={};qD=1
    with gzip.GzipFile(filename=spool, mode='wb',mtime=0,compresslevel=2)as dest:
      for g,H in enumerate(K):
        dims=tuple(sorted(H));leaf=PATH[dims];m=next(n for k,v,n in Z['leaves']if tuple(k)==H)
        if H not in bank:
          d,Y,sha=read0(leaf);assert len(Y)==m
          bank[H]=(orient((d,Y),H)[1],sha)
        Y,sha=bank[H];sz,C0=P.contributions(g,W,H,q,True);assert sz==M
        mapping=[]
        for j,L in enumerate(C0):
          k=(j+1)%3;v=[[]for _ in range(H[j]*H[k])]
          for x,y,n,n0,a,b,c in L:
            for s,t0 in product(range(n),range(n0)):v[(x+s)*H[k]+y+t0].append(((a+s)*M[k]+b+t0,c))
          mapping.append(v)
        k0=0
        for w,S in emit(Y,mapping,True):
          k0+=1;qD=lcm(qD,w.denominator);dest.write(encode(w,S))
        z0+=m-k0;N+=k0;ledger.append(dict(group=J['groups'][g],shape=H,count=k0,nominal=m,zero_substitutions=m-k0,high_rank=P.S['new_ranks'][g],source=str(leaf.relative_to(ROOT)),sha256_leaf=sha));print(g,H,N,time.time()-t,flush=True)
    assert N+z0==Z['rank']
    stem=pfx+f'_m{N}_Q_{mode}-joint-cross-group';out=D/(stem+'.txt.gz');tmp=out.with_suffix('.gz.tmp');sha=hashlib.sha256()
    with gzip.GzipFile(filename=tmp, mode='wb',mtime=0,compresslevel=3)as g,gzip.open(spool,'rb')as f:
      x=('FMMQ1 '+' '.join(map(str,(*M,N)))+'\n').encode();g.write(x);sha.update(x)
      while x:=f.read(1<<20):g.write(x);sha.update(x)
    tmp.replace(out);spool.unlink()
    Y=dict(shape=M,basis=P.S['basis'],changes=P.S['changes'],nominal_rank=Z['rank'],rank=N,extra_structural_zero_terms=z0,source=J['source'],q=Z['q'],widths=W,axes=Z['gauges'],groups=ledger,denominator=str(qD),sha256_uncompressed=sha.hexdigest(),artifact=out.name,seconds=time.time()-t)
    (D/(stem+'-certificate.json')).write_text(json.dumps(Y,indent=2)+'\n');print({k:v for k,v in Y.items()if k not in ('groups','changes')},flush=True)
if __name__=='__main__':
    if not PATH[(22,22,24)].exists():leaf5811()
    V=json.loads((D/'audit_D81_cross_group_exact_AB_flags_Q_result.json').read_text())
    for s in sys.argv[1:]:
       if s.startswith('D82:'):
           rows=json.loads((D/'audit_D82_nonexpanded_joint_repricing_result.json').read_text())['cases'];Z=next(x['best']for x in rows if x['best']['rank']==int(s[4:]));build(Z,'D82')
       else:
           Z=next(z for z in V if z['rank']==int(s));build(Z)
