"""Exact scalar transfer and factored reverse channel on an audited masked FMM tape."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from collections import Counter
import sys,json,time,gzip,hashlib
from e12_circuit import Tape,N
from evaluate_mod_fmm import live
from complete_fmm_crop import rows
from e20_lane_adjoint import synth

def decode(D):
 T=Tape(D['n']);R={0:T.zero};R.update((i+1,T.atom(i))for i in range(T.n))
 def x(i):return R[i]if i>=0 else -R[-i]
 for i,k,a,b in D['gates']:R[i]=x(a)+x(b)if k=='A'else x(a)*F(b)
 return T,tuple(x(i).x for i in D['outputs'])

def gauge(T,K,mode):
 if not mode:return K,(F(1),)*len(K)
 Q=[];W=[]
 for i in K:
    h=abs(i);q=F(1)
    while h>T.n and T.code[h][0]=='S':_,h,w=T.code[h];q*=w
    Q.append(h if i>=0 else -h);W.append(q)
 return tuple(Q),tuple(W)

def pack(T,O):
 V,Z=live(T,O);n=T.n;G=[]
 for i in sorted(j for j in V if j>n):
    k,a,b=T.code[i];G.append((i,k,a,str(b)if k=='S'else b))
 return dict(n=n,outputs=O,gates=G),dict(Z)

def run(path):
 t0=time.monotonic();p=Path(path);J=json.loads(gzip.open(p,'rt').read());S=tuple(J['shape']);rank=J['rank'];X,O=zip(*(decode(D)for D in J['phases']));assert all(len(R)==rank for R in O)
 G=[tuple(gauge(T,K,w)for w in (0,1))for T,K in zip(X,O,strict=True)];price=[[sum(live(T,Q)[1].values())for Q,W in V]for T,V in zip(X,G,strict=True)];hole=tuple(J['masks'][2]);best=None;scan=[]
 for gs in product((0,1),repeat=3):
    Q,W=zip(*(G[k][g]for k,g in enumerate(gs)),strict=True);wt=tuple(a*b*c for a,b,c in zip(*W,strict=True));src=price[0][gs[0]]+price[1][gs[1]]
    for mode in ('one','small','max','always','target'):
        T,R=synth(X[2],Q[2],wt,mode,hole);Z,C=live(T,R);lc=src+sum(C.values());scan.append((gs,mode,lc,dict(C)))
        if best is None or lc<best[0]:best=lc,gs,mode,Q,W,wt,T,R
 bestval,gs,mode,Q,W,wt,T,R=best;F0=rows(X[2]);F1=rows(T);g=[{}for _ in range(X[2].n)];factors=0
 # Certify every output coordinate of the factored adjoint against
 # exact input tape, no randomized contraction used.
 for i,(l,h)in enumerate(zip(Q[2],wt,strict=True)):
    for k,v in F0(l).items():g[k][i]=v*h;factors+=1
 assert all(F1(l)==V for l,V in zip(R,g,strict=True))
 for k in range(3):
    F1=rows(X[k]); assert all(F1(o)=={j:w*a for j,a in F1(q).items()}for o,q,w in zip(O[k],Q[k],W[k],strict=True))
 new=str(p).removesuffix('.json.gz')+'-lane-adjoint.json.gz';payload=dict(shape=S,products=rank,prior=J['linear'],linear=bestval,terminal_policy=gs,output_mode=mode,verified_adjoint_nonzeros=factors,scanned=scan,verified_source_tape=p.name,source_archive=J['source_archive'],source_archive_digest=J['source_archive_uncompressed_sha256'],masks=J['masks'],A=pack(X[0],Q[0])[0],B=pack(X[1],Q[1])[0],out=pack(T,R)[0],counts=[pack(X[0],Q[0])[1],pack(X[1],Q[1])[1],pack(T,R)[1]],seconds=time.monotonic()-t0)
 with gzip.GzipFile(filename=new,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(payload,separators=(',',':')).encode())
 short={k:v for k,v in payload.items()if k not in ('A','B','out','masks','scanned')};print(short,flush=True);Path(new.removesuffix('.gz')+'-summary.json').write_text(json.dumps(short,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
