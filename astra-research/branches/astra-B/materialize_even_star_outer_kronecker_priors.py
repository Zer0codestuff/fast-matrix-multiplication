"""Exact replay of public Kronecker leaves for the d12 shared-star outer witness."""
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,time,subprocess,hashlib
from install_E51_column_aggregate import write
from scout_E35_one_defect_outer_frontier import ROOT,read,check
from compose_E20_exact_rectangular import Smirnov40,permute,kron,pack


def run():
 J={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
 A,M=Smirnov40();assert A[0]==(3,3,6)and len(A[1])==40
 for k,f in [(7,'known/section7/4x4x7-r85-perminov_cr319_fv119_cn631_ZT_reduced-08511ba.json'),(8,'known/section8/4x4x8-r95-perminov_Q-6a277a8.json')]:
    n=(4,4,k);P0=ROOT/'.local/ref/FastMatrixMultiplication/schemes'/('known/alpha_evolve/4x4x7_m85_mod0.json' if k==7 else 'results/Q/4x4x8_m95_Q.json');Q0=json.loads(P0.read_bytes());assert tuple(Q0['n'])==n and Q0['m']==J[f]['rank'];R=tuple(tuple(tuple(F(str(v))for v in V)for V in W)for W in zip(Q0['u'],Q0['v'],Q0['w'],strict=True));
    try:check(R,n)
    except AssertionError:
        R=tuple((a,b,tuple(c[j*k+i]for i in range(k)for j in range(4)))for a,b,c in R);check(R,n)
    Q=pack(n,[(F(1),tuple({i:x for i,x in enumerate(V)if x}for V in B))for B in R]);Q=permute(Q,(0,2,1));S,V=kron(A,Q);r=40*J[f]['rank'];assert r==len(V)
    stem='x'.join(map(str,S))+f'_m{r}_Q_B-EVEN-STAR-PUBLIC-KRONECKER';name=stem+'.txt.gz';h=hashlib.sha256()
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        O=Sink();O.write((' '.join(map(str,('FMMQ1',*S,r)))+'\n').encode());
        for w,Y in V:write(O,w,Y)
    raw=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',name],text=True);P=json.loads(raw);assert not P['violations'];Path(stem+'.verify.log').write_text(raw)
    Path(stem+'-certificate.json').write_text(json.dumps(dict(shape=S,archive=name,rank=r,components=[M,dict(file=f,rank=J[f]['rank'],axes=[0,2,1])],sha256_uncompressed=h.hexdigest(),verification=P),indent=2)+'\n');print(name,P,flush=True)
if __name__=='__main__':run()
