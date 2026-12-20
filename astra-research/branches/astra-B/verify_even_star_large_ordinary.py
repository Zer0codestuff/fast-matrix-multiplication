"""Run independent slice-exact u128 and wide-rational confirmation for archived leaves."""
from pathlib import Path
from math import lcm
import gzip,sys,json,subprocess,hashlib,time
from install_E51_column_aggregate import load,read

def run(names):
 for name in names:
    p=Path(name);t0=time.monotonic();h=hashlib.sha256();D=1
    with gzip.open(p,'rb')as f:
        raw=f.readline();h.update(raw);w,*S,r=raw.decode().split();assert w=='FMMQ1';S=tuple(map(int,S));r=int(r);n=0
        for raw in f:
            h.update(raw);D=lcm(D,int(raw.split(b' ',2)[1]));n+=1
    assert n==r
    if D.bit_length()<=63:
        R=subprocess.run(['./verify_even_star_masked_u128.run',str(p),str(D)],text=True,capture_output=True,check=False)
        if R.returncode:print('bounded direct backend refused',p.name,R.stderr,flush=True)
    else:R=None
    if R is None or R.returncode:
        R=subprocess.run(['../astra-E/F46_verify_wide_coefficients.run',str(p)],text=True,capture_output=True,check=False)
    if R.returncode:
        z=sorted([S[k]*S[(k+1)%3]for k in range(3)]);assert r*z[0]*z[1]<=30_000_000,('CRT block too large for full rectangular evaluation',S,r)
        print('wide backend refused',p.name,R.stderr,flush=True)
        subprocess.run([sys.executable,'-Bu','verify_FMMQ_large_exact_with_bounded_BLAS.py',str(p)],check=True)
        J=json.loads(Path(p.name.removesuffix('.txt.gz')+'.crt-verify.json').read_text());raw=json.dumps(J)+'\n'
    else:raw=R.stdout;J=json.loads(raw)
    assert J['violations']==0
    stem=p.name.removesuffix('.txt.gz');Z=dict(archive=str(p),sha256_uncompressed=h.hexdigest(),verification=J,seconds=time.monotonic()-t0);Path(stem+'.verify.log').write_text(raw);Path(stem+'-independent-verification.json').write_text(json.dumps(Z,indent=2)+'\n');print(Z,flush=True)
if __name__=='__main__':run(sys.argv[1:])
