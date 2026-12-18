"""Contraction/matrix rank-one span audit for remaining native triples."""
from fmm_a191_helper_transversal_barrier import *
import subprocess

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('partial',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));P=json.loads(a.partial.read_bytes());A=P['native_anchors'];F=[]
 for r in P['results']:
    if r['certified']:continue
    J=r['helpers'];R=A+J;L=[pivots([T[i][k] for i in R]) for k in range(3)];D=list(map(len,L));k=max(range(3),key=lambda j:D[j]);x,y=(k+1)%3,(k+2)%3;M=[0]*D[k]
    for i in R:
        for a0,b,c in product(*[[h for h,z in enumerate(L[j]) if T[i][j][z]&1] for j in (k,x,y)]):M[a0]^=1<<(b*D[y]+c)
    q=f'{D[x]} {D[y]} {len(M)} 15\n'+'\n'.join(f'{z:x}' for z in M)+'\n'
    with a.out.with_name(a.out.stem+'-'+'-'.join(map(str,J))+'.txt').open('x') as out:out.write(q)
    X=subprocess.run(['./tmp/a195_pair_span_census'],input=q,text=True,capture_output=True,check=True,timeout=25).stdout.splitlines()
    O=dict(helpers=J,axis=k,compact_dims=D,output=X);F.append(O);print(O,flush=True)
 with a.out.open('x') as q:json.dump(dict(native_anchors=A,results=F,scope='Actual pair-factor matrix quotient census over F2; complete two-dimensional extension test only if marked complete and larger extensions not covered.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
