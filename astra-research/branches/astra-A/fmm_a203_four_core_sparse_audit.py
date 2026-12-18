"""Sparse matrix-rank extension audit of all 19 four-helper cores of contraction rank 13/14."""
from fmm_a191_helper_transversal_barrier import *
import subprocess,time

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('cores',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));P=json.loads(a.cores.read_bytes());A=P['native_anchors'];F=[];start=time.monotonic()
 for r in P['results']:
    if r['kind']!='open':continue
    J=r['helpers'];R=A+J;L=[pivots([T[i][k] for i in R]) for k in range(3)];D=list(map(len,L));k=max(range(3),key=lambda j:D[j]);x,y=(k+1)%3,(k+2)%3;M=[0]*D[k]
    for i in R:
        for a0,b,c in product(*[[h for h,z in enumerate(L[j]) if T[i][j][z]&1] for j in (k,x,y)]):M[a0]^=1<<(b*D[y]+c)
    rr=rank(M)
    if rr not in (13,14):continue
    if time.monotonic()-start>a.seconds:break
    q=f'{D[x]} {D[y]} {len(M)} 16\n'+'\n'.join(f'{z:x}' for z in M)+'\n'
    with a.out.with_name(a.out.stem+'-'+'-'.join(map(str,J))+'.txt').open('x') as out:out.write(q)
    try:
        A0=subprocess.run(['./tmp/a201_native_sparse_extensions'],input=q,text=True,capture_output=True,timeout=18)
        X=A0.stdout.splitlines();status=A0.returncode
    except subprocess.TimeoutExpired:X=['timeout'];status=124
    O=dict(helpers=J,axis=k,compact_dims=D,contraction_rank=rr,certified=bool(status==0 and X[-1]=='end 0'),status=status,output=X);F.append(O);print({**O,'output':X[:2]+X[-2:]},flush=True)
 with a.out.open('x') as q:json.dump(dict(native_anchors=A,results=F,scope='Rank-two sparse enumeration of candidate heavy quotient classes, and recursively contracted extensions (see A201 proof). Complete only when the explicit end marker is present.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
