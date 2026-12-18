"""Rigorous coefficient-free active-slot lower bounds from fixed-W matrix slice ranks."""
from fmm_a190_verify_unrestricted_packet_and_helpers import *
import subprocess,numpy as np

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.seed.read_bytes());T=list(zip(Z['u'][275:],Z['v'][275:],Z['w'][275:]));N=len(T);D=[pivots([x[k] for x in T]) for k in range(3)];m,n,p0=map(len,D)
 A=[np.array([[vbits(w[k],D[k])>>j&1 for j in range(len(D[k]))] for w in T],dtype=np.int64) for k in range(3)];X=np.einsum('ri,rj,rk->kij',*A,optimize=False)&1
 W=[sum(int(A[2][r,j])<<r for r in range(N)) for j in range(p0)];B=[list(sum(int(v)<<i for i,v in enumerate(w)) for w in U) for U in X];Q=f'{m} {n} {p0} {N}\n'+'\n'.join(' '.join(map(str,[w,*B[k]])) for k,w in enumerate(W))+'\n'
 with a.out.with_name(a.out.stem+'-int-ledger.txt').open('x') as q:q.write(Q)
 R=subprocess.run(['./tmp/a264_tomo'],input=Q,text=True,capture_output=True,check=True,timeout=30).stdout.splitlines();F=[];S=[];C={};H={}
 def rank(Y):
    K={}
    for v in Y:incl(K,v)
    return len(K)
 for ln in R:
    h,*t=ln.split();V=list(map(int,t))
    if h=='tight':
        q,s,r=V;assert r==s.bit_count();u=0;z=[0]*m
        for k,w in enumerate(W):
            if q>>k&1:u^=w;z=[a^b for a,b in zip(z,B[k])]
        assert u==s and rank(z)==r;F.append([q,s,r]);
    elif h=='done':H['covered_mask']=V[0]
    elif h=='count':C[V[0]]=V[1]
    elif h=='slot':S.append(V)
 uncovered=[i+275 for i,v,d,w in S if not (v>>i&1)];pair0=[(i+275,j+275) for i in range(N) for j in range(i+1,N) if not(S[i][1]>>j&1)]
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),active_range=[275,313],selected_raw_coordinates=D,tested_functionals=(1<<p0)-1,
    tight_count_by_support_size=C,uncovered_slots=uncovered,uncovered_pair_count=len(pair0),uncovered_pairs=pair0,tight_functionals=F,
    per_slot=[dict(slot=i+275,covered=v,best_slack=d,witness=w) for i,v,d,w in S],
    scope='Any alternative decomposition with exactly the same assigned W vectors and the same frozen 275 terms. A slot in a rank-tight contraction cannot disappear, and a pair jointly covered cannot become linearly dependent in either first/second axis; no affine/tangent restriction.'),q,indent=2);q.write('\n')
 print(dict(dim=[m,n,p0],tested=(1<<p0)-1,tight_counts=C,uncovered=uncovered,uncovered_pairs=len(pair0)),flush=True)
if __name__=='__main__':main()
