"""Certify adding native helper products cannot lower a local packet using factor transversals."""
from fmm_a190_verify_unrestricted_packet_and_helpers import *
from itertools import combinations

def rank(xs):
    B={}
    for x in xs:incl(B,x)
    return len(B)

def pair(x,y,n):
    w=0
    while x:
        a=x&-x;x^=a;i=a.bit_length()-1;w|=y<<(n*i)
    return w

def main():
    p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('local',type=Path);p.add_argument('out',type=Path);p.add_argument('--depth',type=int,default=2);p.add_argument('--max-seconds',type=int,default=50);a=p.parse_args()
    import time
    Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));Y=json.loads(a.local.read_bytes());anchor=Y['native_anchors'];A=[tuple(vbits(v) for v in x) for x in T];L=[{} for _ in range(3)];D=[len(v) for v in T[0]]
    for i in anchor:
        for k in range(3):incl(L[k],A[i][k])
    Q=[tuple(normal(L[k],x[k]) for k in range(3)) for x in A];P=[tuple(pair(x[(k+1)%3],x[(k+2)%3],D[(k+2)%3]) for k in range(3)) for x in A]
    ids=[i for i in range(len(T)) if i not in anchor];total=0;H=Counter();N=[];x0=time.monotonic();comp=True;assignments={};
    for I in combinations(ids,a.depth):
        if total%2048==0 and time.monotonic()-x0>a.max_seconds:comp=False;break
        total+=1;G=[]
        for k in range(3):
            if rank(Q[i][k] for i in I)<a.depth or rank(P[i][k] for i in I)<a.depth:continue
            j,l=(k+1)%3,(k+2)%3
            # After eliminating depth summands in mode k, independently kill all helper tensor terms
            # in one or both remaining modes, with projections fixing the original factor spaces.
            for b in range(1<<a.depth):
                I0=[i for s,i in enumerate(I) if b>>s&1];I1=[i for s,i in enumerate(I) if not b>>s&1]
                if rank(Q[i][j] for i in I0)!=rank(A[i][j] for i in I0):continue
                if rank(Q[i][l] for i in I1)!=rank(A[i][l] for i in I1):continue
                G.append((k,b));break
        if G:
            H[len(G)]+=1
            for k,b in G:assignments[k,b]=assignments.get((k,b),0)+1
        else:N.append(I)
    with a.out.open('x') as q:json.dump(dict(native_anchors=anchor,depth=a.depth,tested=total,total_possible=math.comb(len(ids),a.depth),complete=comp,
      certified=total-len(N),certified_mode_count=H,certificate_hist=[[k,b,n] for (k,b),n in sorted(assignments.items())],open_helper_sets=N,
      scope='For covered helpers, the exact unrestricted binary lower bound equals anchor rank plus number of helpers. A rank-aware projection removes that many terms in an arbitrary candidate decomposition and remaining modes annihilate all actual helpers.'),q,indent=2);q.write('\n')
    print(dict(tested=total,open=len(N),complete=comp,first=N[:24],certified_mode_count=H),flush=True)
if __name__=='__main__':main()
