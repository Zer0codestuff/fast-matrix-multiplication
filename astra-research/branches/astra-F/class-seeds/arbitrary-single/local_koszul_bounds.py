#!/usr/bin/env python3
"""Characteristic-two Koszul rank lower bounds, including one-factor substitution."""
from pair49_shrink import *
from math import comb
from functools import lru_cache

@lru_cache(maxsize=None)
def exponents(n,p,br):
    P=[sum(1<<j for j in c) for c in combinations(range(n),p)]
    Q={sum(1<<j for j in c):br*i for i,c in enumerate(combinations(range(n),p+1))}
    return [tuple((h,Q[u|(1<<h)]) for h in range(n) if not u>>h&1) for u in P]

def full_map(S0,R,m,weight):
    n=R[m];a,b=(m+1)%3,(m+2)%3
    E=[[0]*n for _ in range(R[a])]
    for t in S0:
        A,B,C=t[m],t[a],t[b]
        if not (A and B and C):continue
        for j in bits(B):
            for h in bits(A):E[j][h]^=C
    P=exponents(n,weight,R[b])
    return len(system_cols(xor_words(e[h]<<shift for h,shift in u) for e in E for u in P))

def rank_bounds(S0,R):
    z=[]
    for m in range(3):
        n=R[m]
        for p in range(n): # from narrow toward central
            rank=full_map(S0,R,m,p);d=comb(n-1,p)
            z.append(((rank+d-1)//d,m,p,rank,d))
    return sorted(z,reverse=True)

def threshold_bound(S0,R,target,preferred=None):
    modes=sorted(range(3),key=lambda j:(j!=preferred if preferred is not None else False,R[j]))
    vals=[]
    for m in modes:
        n=R[m]
        for p in sorted(range(n),key=lambda p:(abs(2*p+1-n),p)):
            d=comb(n-1,p)
            rank=full_map(S0,R,m,p);h=(rank+d-1)//d
            v=(h,m,p,rank,d);vals.append(v)
            if h>=target:return v
    return max(vals)

def projectors(R,m,U):
    B=system_cols(U);D=[j for j in range(R[m]) if j not in B];O=list(sorted(B,reverse=True))
    def q(v):
        for h in O:
            if v>>h&1:v^=B[h]
        return sum(((v>>h)&1)<<i for i,h in enumerate(D))
    return q,len(D)

def projected(S,R,m,U):
    q,d=projectors(R,m,U)
    Z=[tuple(q(v) if h==m else v for h,v in enumerate(t)) for t in S]
    d0=list(R);d0[m]=d
    return Z,d0

def simple_substitution(S,R,stop=None):
    """If all line quotients in a mode need ≥d products, original needs ≥d+1."""
    out=[]
    for m in sorted(range(3),key=lambda j:R[j]):
        perm=[]
        for v in range(1,1<<R[m]):
            P,rp=projected(S,R,m,[v])
            D=rank_bounds(P,rp)[0];perm.append((v,D))
            if stop is not None and D[0]<stop:break
        else:
            out.append((m,min(q[0] for _,q in perm)+1,perm))
            if stop is not None:return out
            continue
        out.append((m,None,perm))
    return out

def main(args):
    F=json.loads((H/args.file).read_text());name=args.output or Path(args.file).stem
    Q=H/f'{name}_koszul.jsonl';already={}
    if Q.exists():
        for l in Q.read_text().splitlines():
            try:j,obj=json.loads(l)
            except json.JSONDecodeError:continue
            already[j]=obj
    with Q.open('a') as f:
        for i,d in enumerate(F):
            if i in already:continue
            S=d['terms'];R=d['rank_type'];t0=time.monotonic()
            if args.maxdim and max(R)>args.maxdim:continue
            vals=rank_bounds(S,R);v=vals[0][0]
            A={'rank_type':R,'count':len(d['masks']),'koszul':vals,'substitution':[]}
            if args.substitute and (args.stop is None or v<args.stop+1):
                o=simple_substitution(S,R,args.stop)
                A['substitution']=o
            L=max([v,*[z[1] for z in A['substitution'] if z[1] is not None]])
            A['bound']=L;f.write(json.dumps((i,A),separators=(',',':'))+chr(10));f.flush()
            print(i,R,len(d['masks']),v,L,round(time.monotonic()-t0,3),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('file');a.add_argument('--output');a.add_argument('--maxdim',type=int);a.add_argument('--substitute',action='store_true');a.add_argument('--stop',type=int)
    main(a.parse_args())
