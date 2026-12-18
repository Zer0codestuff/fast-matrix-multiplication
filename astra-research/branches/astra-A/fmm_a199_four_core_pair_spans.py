"""Exact low-codimension four-helper core checks, from raw original coordinates."""
from fmm_a195_native_triple_pair_spans import *
import time

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('cores',type=Path);p.add_argument('out',type=Path);p.add_argument('--min-contraction',type=int,default=14);p.add_argument('--max-cases',type=int,default=17);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));P=json.loads(a.cores.read_bytes());A=P['native_anchors'];F=[]
 for r in P['results']:
    if r['kind']!='open':continue
    J=r['helpers'];R=A+J;L=[pivots([T[i][k] for i in R]) for k in range(3)];D=list(map(len,L));k=max(range(3),key=lambda j:D[j]);x,y=(k+1)%3,(k+2)%3;M=[0]*D[k]
    for i in R:
        for a0,b,c in product(*[[h for h,z in enumerate(L[j]) if T[i][j][z]&1] for j in (k,x,y)]):M[a0]^=1<<(b*D[y]+c)
    rr=rank(M)
    if rr<a.min_contraction:continue
    q=f'{D[x]} {D[y]} {len(M)} 16\n'+'\n'.join(f'{z:x}' for z in M)+'\n'
    with a.out.with_name(a.out.stem+'-'+'-'.join(map(str,J))+'.txt').open('x') as out:out.write(q)
    try:X=subprocess.run(['./tmp/a195_pair_span_census'],input=q,text=True,capture_output=True,check=True,timeout=22).stdout.splitlines()
    except subprocess.TimeoutExpired:X=['timeout'];
    n0=[w.split() for w in X if w.startswith('one ')];n1=[w.split() for w in X if w.startswith('two ')]
    certified=bool(rr==14 and n0 and n1 and n0[0][2]=='0' and n1[0][1]=='1' and n1[0][3]=='0')
    O=dict(helpers=J,axis=k,compact_dims=D,contraction_rank=rr,certified=certified,output=X);F.append(O);print(O,flush=True)
    if len(F)>=a.max_cases:break
 with a.out.open('x') as q:json.dump(dict(native_anchors=A,results=F,scope='Actual pair-factor matrix quotient census over F2; complete two-dimensional extension test only if marked complete and larger extensions not covered.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
