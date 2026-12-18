"""Enumerate all native-helper triples; exact peeling or simultaneous projections."""
from fmm_a191_helper_transversal_barrier import *
import subprocess

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('anchors',type=Path);p.add_argument('pair_cert',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));A=json.loads(a.anchors.read_bytes())['native_anchors'];assert json.loads(a.pair_cert.read_bytes())['pair_binary_rank_15_certified']
 B=[{} for _ in range(3)]
 for i in A:
    for k in range(3):incl(B[k],vbits(T[i][k]))
 S=[tuple(vbits(w) for w in t) for t in T];rows=[]
 for i,u in enumerate(S):
    if i not in A:rows.append([i,*u,*(normal(B[k],w) for k,w in enumerate(u))])
 X=f'{len(rows)}\n'+'\n'.join(' '.join(map(str,x)) for x in rows)+'\n'
 with a.out.with_name(a.out.stem+'-census-input.txt').open('x') as q:q.write(X)
 Y=subprocess.run(['./tmp/a193_native_three'],input=X,text=True,capture_output=True,check=True,timeout=40).stdout.splitlines()
 h,i,j=map(int,Y[0].split());R=[list(map(int,x.split())) for x in Y[1:]];assert len(R)==j and h+i+j==math.comb(len(rows),3)
 P=Counter();N=[]
 D=[len(w) for w in T[0]]
 for J in R:
    D0=[S[k] for k in J];D1=[tuple(normal(B[k],v) for k,v in enumerate(u)) for u in D0]
    r=[]
    for k in range(3):
        u,v=(k+1)%3,(k+2)%3;r.append([rank(w[k] for w in D1),rank(pair(w[u],w[v],D[v]) for w in D0)])
    P[tuple(tuple(q) for q in r)]+=1;N.append(dict(helpers=J,flattening_quotient_factor_and_pair_ranks=r))
 with a.out.open('x') as q:json.dump(dict(native_anchors=A,total=h+i+j,certified_by_peeling=h,certified_by_simultaneous_projection=i,
    undetermined=j,undetermined_cases=N,unresolved_rank_patterns=[[list(k),v] for k,v in P.items()],complete=True),q,indent=2);q.write('\n')
 print(dict(total=h+i+j,peel=h,mixed=i,open=j,first=N[:10],pattern_hist=P),flush=True)
if __name__=='__main__':main()
