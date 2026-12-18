"""Constructive common-factor shifts through all open four-helper cores, exact mod2 screening."""
from fmm_a191_helper_transversal_barrier import *
import subprocess

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('core',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));P=json.loads(a.core.read_bytes());A=P['native_anchors'];F=[];rows=[]
 for W in P['results']:
    if W['kind']!='open':continue
    J=W['helpers'];R=A+J
    for k in range(3):
        x,y=(k+1)%3,(k+2)%3;G=defaultdict(list)
        for i in R:
            # Native factors primitive ternary; move their exact leading sign into the matrix coefficient.
            w=tuple(T[i][k]);z=next(x for x in w if x);assert abs(z)==1;G[tuple(z*c for c in w)].append(i)
        for g,I in G.items():
            if len(I)<2:continue
            B=[i for i in R if i not in I];assert len(B)<=15
            L0=pivots([T[i][x] for i in R]);L1=pivots([T[i][y] for i in R]);m,n=len(L0),len(L1)
            if m*n>128:continue
            V=[pair(vbits(T[i][x],L0),vbits(T[i][y],L1),n) for i in B];M=0
            for i in I:M^=pair(vbits(T[i][x],L0),vbits(T[i][y],L1),n)
            rows.append(f'{m} {n} {len(B)} {M:x} '+' '.join(f'{v:x}' for v in V))
            F.append(dict(helpers=J,mode=k,dominant_indices=I,outsiders=B,compact_matrix=[m,n]))
 X=f'{len(rows)}\n'+'\n'.join(rows)+'\n'
 with a.out.with_name(a.out.stem+'-input.txt').open('x') as q:q.write(X)
 Y=subprocess.run(['./tmp/a202_native_gray'],input=X,text=True,capture_output=True,check=True,timeout=30).stdout.splitlines();assert len(Y)==len(F)
 for W,x in zip(F,Y):
    p,q,r,w,*h=map(int,x.split());assert q<=p and sum(h)==1<<len(W['outsiders']);W.update(initial=p,least=q,best_mask=w,identical= r,rank_hist=h,chosen_lift_switches=[i for j,i in enumerate(W['outsiders']) if w>>j&1])
 out=dict(native_anchors=A,four_helper_cores=len({tuple(w['helpers']) for w in F}),exact_tested=len(F),
          improving_parity_cases=[w for w in F if w['least']<len(w['dominant_indices'])],catalog=F)
 with a.out.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
 print({k:v if not isinstance(v,list) else len(v) for k,v in out.items()},flush=True)
if __name__=='__main__':main()
