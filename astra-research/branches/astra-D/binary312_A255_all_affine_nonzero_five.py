"""Nonzero projective U/V five-groups anywhere in the 55D affine envelope."""
from binary312_A255_all_affine_five import *
from binary312_all_pair_segre import Linear,span
def solve(row):
    B={}
    for i,(p,r) in enumerate(row):
        while p:
            k=p.bit_length()-1
            q=B.get(k)
            if q is None:B[k]=(p,r);break
            p^=q[0];r^=q[1]
        else:
            if r:return None
    y=0
    for i,(q,r) in sorted(B.items()):y|=((q&y).bit_count()%2^r)<<i
    return dict(particular=hex(y),rank=len(B))
def run(out):
    T,G,H=axes();M=[T[k]for k in 'uv'];R=[]
    for h in range(2):
        D=defaultdict(list);N=len(M[h][0]);C=[]
        for i in range(313):
            p=[sum((x>>k&1)<<j for j,x in enumerate(G[h][i]))for k in range(55)]
            B=list(Linear(p).p.values())
            v=sum((t&1)<<j for j,t in enumerate(M[h][i]));C.append(v)
            for x in span(B):
                q=v^x
                if q:D[q].append(i)
        print(h,'individual',len(D),'multiplicity',sorted(Counter(map(len,D.values())).items()),flush=True)
        cand=0;good=[]
        for v,A in D.items():
            if len(A)<5:continue
            for S in combinations(A,5):
                cand+=1
                K=solve([(G[h][i][j],(C[i]^v)>>j&1)for i in S for j in range(N)])
                if K is not None:good.append(dict(slots=S,value=v,linear=K))
        print(h,'candidate',cand,'joint',len(good),flush=True)
        R.append(dict(axis=h,distinct_values=len(D),mult_hist=sorted(Counter(map(len,D.values())).items()),candidates=cand,joint=good))
    out.write_text(json.dumps(dict(results=R,saturation=H),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);run(P.parse_args().output)
