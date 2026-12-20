"""Complete finite zero-form optimization of all three independent formal gammas."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
import gzip,sys,json,time,subprocess,hashlib
from sympy import Matrix,eye
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,drops,raw_module,trace
from complete_fmm_crop import rows
from compile_E35_punctured_band_cost import substitute
from install_E51_column_aggregate import normalize,write
HERE=Path(__file__).resolve().parent

def run(cert):
 p=Path(cert);J=json.loads(p.read_text());S=tuple(J['shape']);masks=[frozenset(J.get(k+'_holes',[]))for k in 'ABC'];a,b,c=S;d=a//2;assert a==2*d and c==a+1 and b in (a,c)
 mode=(0,)if b==c else (0,1);P,Q=rebase(c);Fill,S0=explicit_completion(c,mode);assert S==tuple(S0);D=drops(d,mode,True,True);K=raw_module(c,False);tag=tuple(t for _,T in trace(K,d)for t in T if t not in D)
 tables=[];fixed=set();cands=[];t0=time.monotonic()
 G=[Matrix(J[x])if x in J else eye(S[k])for k,x in enumerate(('short_basis_G0','inner_basis_G1','long_basis_G2'))];H=[T.inv().T for T in G]
 def sparse(X):return [tuple((i,F(v))for i,v in enumerate(R)if v)for R in X.tolist()]
 G,H=list(map(sparse,G)),list(map(sparse,H))
 for k in range(3):
    z=(k+1)%3;n=S[k]*S[z];Y=[]
    for i,j in product(range(S[k]),range(S[z])):
        Y.append(tuple((a*S[z]+b,s*t)for a,s in G[k][i]for b,t in H[z][j]if a*S[z]+b not in masks[k]))
    Y.append(((n,F(1)),));C,O=build_map(c,k,S,Fill,P,Q,True,True,D,tuned=True,free_gamma=True);T,R=substitute(C,O,n+1,Y);assert len(R)==len(tag);RR=rows(T);A=[];R0=defaultdict(set)
    for i,L0 in enumerate(R):
        B=RR(L0).copy();w=B.pop(n,F(0));A.append((w,tuple(sorted(B.items()))))
        if w:R0[tuple((j,-v/w)for j,v in sorted(B.items()))].add(i)
        elif not B:fixed.add(i)
    tables.append(A);cands.append(R0);print('phase',k,'candidate gauges',len(R0),'max class',max(map(len,R0.values())),'sec',round(time.monotonic()-t0,2),flush=True)
 def C(R):
    J=[];seen=set()
    for f,X in R.items():
        M=sum(1<<i for i in X-fixed)
        if M in seen:continue
        seen.add(M);J.append((M.bit_count(),M,f))
    if 0 not in seen:J.append((0,0,()))
    return sorted(J,key=lambda z:(-z[0],len(z[2]),z[2]))
 A,B,E=map(C,cands);best=0;winner=((),(),());N=0;tail=E[0][0];nB=B[0][0]
 for w0,R0,F0 in A:
    if w0+nB+tail<=best:break
    for w1,R1,F1 in B:
        if w0+w1+tail<=best:break
        R=R0|R1;r=R.bit_count()
        for w2,R2,F2 in E:
            if r+w2<=best:break
            M=R|R2;n0=M.bit_count();N+=1
            if n0>best:best=n0;winner=(F0,F1,F2)
 base=len(fixed|set.union(*(V.get((),set())for V in cands)));assert base<=len(fixed)+best
 n0=len(tag)-len(fixed)-best;raw0=len(tag)-base;assert raw0==J['rank'],(raw0,J['rank'])
 out=dict(shape=S,rank=n0,base_rank=raw0,common_fixed_zero_count=len(fixed),candidate_counts=list(map(len,cands)),unique_effect_counts=[len(A),len(B),len(E)],tested_unions=N,chosen_gamma_shifts=[[(i,str(v))for i,v in f]for f in winner],delta=raw0-n0,source_certificate=p.name,formal_source_rank=len(tag),A_holes=sorted(masks[0]),B_holes=sorted(masks[1]),C_holes=sorted(masks[2]),scope='complete maximum zero union over any independent linear gamma choices in each fixed projected chart; no gauge/stencil/tensor rank optimality claim',seconds=time.monotonic()-t0)
 if n0<raw0:
    stem='x'.join(map(str,S))+f'_m{n0}_Q_B-E35-gamma-exact-cover-from{raw0}';h=hashlib.sha256();archive=stem+'.txt.gz';active=0
    with gzip.GzipFile(filename=archive,mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        O=Sink();O.write((' '.join(map(str,('FMMQ1',*S,n0)))+'\n').encode())
        for i,G0 in enumerate(zip(*tables,strict=True)):
            X=[];weight=F(1)
            for k,(w,t)in enumerate(G0):
                Z=defaultdict(F,t)
                if w:
                    for j,v in winner[k]:Z[j]+=w*v
                q,Y=normalize(Z)
                if not q:break
                X.append(Y);weight*=q
            if len(X)==3:write(O,weight,X);active+=1
    assert active==n0;out.update(archive=archive,sha256_uncompressed=h.hexdigest());v=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',archive,*[f'{k}:{i}'for k,F0 in enumerate(masks)for i in sorted(F0)]],text=True);V=json.loads(v);assert V['violations']==0;out.update(verification=V);Path(stem+'.verify.log').write_text(v)
 p.with_name(p.name.removesuffix('-certificate.json')+'-gamma-exact-cover.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='chosen_gamma_shifts'else [len(V)for V in v]for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1])
