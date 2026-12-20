"""Bounded joint exact zero-cover search over compatible E35 logical potentials."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as F
from random import Random
import gzip,sys,json,time,subprocess,hashlib
from sympy import Matrix,eye
from complete_fmm_crop import rows
from compile_E35_punctured_band_cost import substitute
from install_E51_column_aggregate import normalize,write
from E35_logical_potential_exact import directions
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from apply_E35_logical_potential_cover import Eq,add

class Phase:
 def __init__(self,D,m):
    self.m=m;self.D=D;self.fixed=0;L=defaultdict(int)
    for i,(V,A)in enumerate(D):
        if A:
            h=A[0][1];K=tuple((j,v/h)for j,v in A),tuple((j,-v/h)for j,v in V);L[K]|=1<<i
        elif not V:self.fixed|=1<<i
    self.groups=[(a,b,M)for (a,b),M in L.items()]
    self.cache={};self.hits=0
 def mask(self,X):
    key=tuple(tuple(sorted(x.items()))for x in X)
    if key in self.cache:return self.cache[key]
    Z=self.fixed
    for a,b,M in self.groups:
        H=dict(b)
        for i,v in a:
            if X[i]:add(H,X[i],-v)
        if not H:Z|=M
    self.cache[key]=(Z,X);return Z,X
 def options(self,working,old,seed,steps):
    base=[];G=[]
    for a,b,M in self.groups:
        w=(M&working).bit_count()
        if w:G.append((w,not b,a,b,M))
    def ar(X):return sum(len(a)for a in X)
    t0=Random(seed);out={}
    for t in range(steps):
        # New rows first occasionally, and preserve the most frequent old
        # rows on other visits; all choices re-evaluated in exact Q.
        scale=(1,1.3,0.75,0.6,0.4,1.5,2,0.9)[t%8];R=Eq()
        U=sorted(G,key=lambda z:(-z[0]*(scale if z[1] else 1)*(1 if t<2 else 0.7+0.6*t0.random()),len(z[2])+len(z[3])if t==0 else t0.random()))
        if 2<=t<steps//2 and len(U)>t:
            z=U[t-2];R.add(z[2],z[3])
        for w,old,a,b,M in U:
            R.add(a,b)
            if len(R.R)==self.m:break
        M,X=self.mask(R.solution(self.m));ch=(M&working).bit_count()
        if M not in out or (ch,-ar(X))>(out[M][2],-ar(out[M][1])):out[M]=M,X,ch
    ranks=sorted(out.values(),key=lambda z:(-z[2],ar(z[1])));return [(M,X)for M,X,_ in ranks[:4]]

def run(cert,modes,cycles=5):
 p=Path(cert);J=json.loads(p.read_text());S=tuple(J['shape']);masks=[frozenset(J.get(k+'_holes',[]))for k in 'ABC'];a,b,c=S;d=a//2;N=2*d+1;k0=sum(n==2*d for n in S);assert tuple(sorted(modes))==tuple(modes) and k0 in (2,3)
 P,Q=rebase(N);Fill,S0=explicit_completion(N,tuple(range(k0)));assert S==tuple(S0);K=raw_module(N,False);tag=tuple(t for _,A in trace(K,d)for t in A);g=directions(d);m=2*d+1
 G=[Matrix(J[x])if x in J else eye(S[k])for k,x in enumerate(('short_basis_G0','inner_basis_G1','long_basis_G2'))];H=[T.inv().T for T in G]
 def sparse(X):return [tuple((i,F(v))for i,v in enumerate(R)if v)for R in X.tolist()]
 G,H=list(map(sparse,G)),list(map(sparse,H));data=[];t0=time.monotonic()
 for k in range(3):
    z=(k+1)%3;n=S[k]*S[z];Y=[]
    for i,j in product(range(S[k]),range(S[z])):
        Y.append(tuple((a*S[z]+b,s*t)for a,s in G[k][i]for b,t in H[z][j]if a*S[z]+b not in masks[k]))
    ghost=(m-1,g,'coherent')if k in modes else None
    if ghost:Y.extend(((n+i,F(1)),)for i in range(m))
    U,O=build_map(N,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,ghost=ghost,free_gamma=ghost is not None);C,OO=substitute(U,O,n+(m if ghost else 0),Y);F0=rows(C)
    data.append(Phase([(tuple((i,v)for i,v in sorted(F0(u).items())if i<n),tuple((i-n,v)for i,v in sorted(F0(u).items())if i>=n))for u in OO],m if ghost else 0))
 Z=tuple(Q.mask([{}for _ in range(Q.m)])for Q in data);whole=(1<<len(tag))-1
 def count(P):return (P[0][0]|P[1][0]|P[2][0]).bit_count()
 orig=len(tag)-count(Z);assert orig==J.get('rank',orig);best=Z;B=[Z];hist=[];seen=set()
 for stage in range(cycles):
    for k in modes:
        O={}
        for P0 in B:
            h=(P0[(k+1)%3][0]|P0[(k+2)%3][0]);key=k,h
            if key not in seen:
                seen.add(key)
                candidates=data[k].options(whole^h,P0[k],(stage+1)*60107+k*191+len(seen),8)
            else:candidates=[]
            for x in [P0[k],*candidates]:
                Q0=tuple(x if j==k else Q for j,Q in enumerate(P0));O[tuple(S0[0]for S0 in Q0)]=Q0
        B=sorted(O.values(),key=lambda z:(-count(z),sum(len(G)for _,X in z for G in X)))[:4]
        if count(B[0])>count(best):best=B[0]
        hist.append((stage,k,len(B),len(tag)-count(best),sum(len(z.cache)for z in data)));print(hist[-1],time.monotonic()-t0,flush=True)
 rank=len(tag)-count(best);F0=best[0][0]|best[1][0]|best[2][0];O=dict(shape=S,rank=rank,prior=orig,delta=orig-rank,modes=modes,scope='bounded exact-equation search in fixed logical potential chart; materialized exact tensor required before claiming rank',source_certificate=p.name,hist=hist,potentials=[[[i,str(w)]for i,w in sorted(A.items())]for _,B in best for A in B],seconds=time.monotonic()-t0)
 if rank<orig:
    stem='x'.join(map(str,S))+f'_m{rank}_Q_B-E35-joint-logical-potentials-from{orig}'+(('-'+hashlib.sha256(p.read_bytes()).hexdigest()[:10]) if J.get('study_id') else '');archive=stem+'.txt.gz';h=hashlib.sha256();n=0
    with gzip.GzipFile(filename=archive,mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        f=Sink();f.write((' '.join(map(str,('FMMQ1',*S,rank)))+'\n').encode())
        for t in range(len(tag)):
            if F0>>t&1:continue
            W=[];wt=F(1)
            for k,(_,X)in enumerate(best):
                V,A=data[k].D[t];J0=dict(V)
                for i,b in A:add(J0,X[i],b)
                s,Y=normalize(J0);assert s;W.append(Y);wt*=s
            write(f,wt,W);n+=1
    assert n==rank
    raw=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',archive,*[f'{k}:{i}'for k,M in enumerate(masks)for i in sorted(M)]],text=True);V=json.loads(raw);assert V['violations']==0
    Path(stem+'.verify.log').write_text(raw);O.update(archive=archive,verification=V,sha256_uncompressed=h.hexdigest(),A_holes=sorted(masks[0]),B_holes=sorted(masks[1]),C_holes=sorted(masks[2]));Path(stem+'-certificate.json').write_text(json.dumps(O,indent=2)+'\n')
 p.with_name(p.name.removesuffix('-certificate.json')+'-joint-logical-potential-search.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k not in ('potentials','hist','A_holes','B_holes','C_holes')},flush=True)
if __name__=='__main__':run(sys.argv[1],tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3])if len(sys.argv)>3 else 5)
