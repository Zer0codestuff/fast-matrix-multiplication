"""Exact alternative search for rectangular F2 MM: grouped two-leg matrix transfers."""
from pathlib import Path
from collections import defaultdict, Counter
import argparse, itertools, json, random, time
from binary425_D109_single_axis_tangent import D,bits,calc,target

def echelon(L):
    P={}
    for x in L:
        while x:
            k=x.bit_length()-1
            if k not in P:P[k]=x;break
            x^=P[k]
    return P
def contains(P,x):
    while x:
        k=x.bit_length()-1
        if k not in P:return False
        x^=P[k]
    return True
def factor(M):
    P={}
    for j,x in enumerate(M):
        y=x;e=0
        while y:
            k=y.bit_length()-1
            if k not in P:P[k]=(y,1<<len(P));e^=P[k][1];break
            z,c=P[k];y^=z;e^=c
        yield e,P
def colrow(M):
    seq=list(factor(M));P=seq[-1][1]
    C=[0]*len(P)
    for x,v in P.values():C[v.bit_length()-1]=x
    R=[0]*len(P)
    for j,(e,_) in enumerate(seq):
        for k in bits(e):R[k]|=1<<j
    return C,R
def span(B):
    out=[0]
    for b in B:out += [b^x for x in out]
    return out
def span_rep(L,x):
    P={}
    for i,z in enumerate(L):
        b=1<<i
        while z:
            k=z.bit_length()-1
            if k not in P:P[k]=(z,b);break
            q,p=P[k];z^=q;b^=p
    b=0
    while x:
        k=x.bit_length()-1
        if k not in P:return None
        q,p=P[k];x^=q;b^=p
    return b
def group(T,axis):
    i,j=[x for x in range(3) if x!=axis];G={}
    for t in T:
        m=G.setdefault(t[axis],[0]*D[j])
        for k in bits(t[j]):m[k]^=t[i]
    return i,j,{k:v for k,v in G.items() if any(v)}
def emit(G,axis,i,j):
    T=[]
    for g,M in G.items():
        C,R=colrow(M)
        for u,v in zip(C,R):
            t=[0,0,0];t[axis]=g;t[i]=u;t[j]=v;assert all(t);T.append(tuple(t))
    return sorted(T)
def transfer(G,gs,deltas):
    for g in gs:
        M=G[g]
        for x,y in deltas:
            for j in bits(y):M[j]^=x
def rank_after(M,delta):
    R=list(M)
    for u,v in delta:
        for j in bits(v):R[j]^=u
    return len(echelon(R))
def pivot_candidates(C,R,two=False,cap=None):
    k=len(C);U=span(C);V=span(R)
    for c,u in enumerate(U[1:],1):
        for r,v in enumerate(V[1:],1):
            if (c&r).bit_count()%2:yield [(u,v)]
    if not two or k<2:return
    # General rank-two update D=U V^T, U and V column bases of their own two-planes.
    # A decrease is equivalent to det(I+V^T U)=0; dimension of its kernel is the exact decrease.
    produced=0
    for c1,c2 in itertools.combinations(range(1,1<<k),2):
        peak=sorted((c1,c2,c1^c2))
        if [c1,c2]!=peak[:2]:continue
        for r1 in range(1,1<<k):
          for r2 in range(1,1<<k):
            if r2==r1:continue
            aa=1^((r1&c1).bit_count()&1);bb=(r1&c2).bit_count()&1
            cc=(r2&c1).bit_count()&1;dd=1^((r2&c2).bit_count()&1)
            if (aa&dd)!=(bb&cc):continue
            yield [(U[c1],V[r1]),(U[c2],V[r2])]
            produced+=1
            if cap is not None and produced>=cap:return
def scan(T,rank2=True):
    checked=[];latent=[(len(T),T,None)]
    for axis in range(3):
        i,j,G=group(T,axis);cr={g:colrow(m) for g,m in G.items()}
        P={g:(echelon(c),echelon(r)) for g,(c,r) in cr.items()}
        rr={g:len(c) for g,(c,r) in cr.items()};base=sum(rr.values())
        stats=Counter()
        if base<len(T):return emit(G,axis,i,j),{'axis':axis,'group_reduce':len(T)-base}
        tested=set();old=set(G)
        for g,(C,R) in cr.items():
            for dd in pivot_candidates(C,R,two=rank2,cap=1200):
                stats['rank'+str(len(dd))]+=1
                key=tuple(tuple(q)for q in dd)
                if key not in tested:
                    tested.add(key)
                    start=len(dd)
                    need=[(label,rr[label]-rank_after(M,dd))for label,M in G.items()]
                    drop=[(l,r)for l,r in need if r>0]
                    for (g0,d0),(g1,d1) in itertools.combinations(drop,2):
                        if d0+d1<=start:continue
                        New={k:list(M)for k,M in G.items()};h=g0^g1
                        New.setdefault(h,[0]*D[j])
                        transfer(New,[g0,g1,h],dd)
                        Z=emit(New,axis,i,j);assert calc(Z)==target and len(Z)<len(T)
                        return Z,{'axis':axis,'pivots':[g0,g1,h],'delta':dd,'checked':checked+[dict(stats)],'new_label':h not in old}
                if len(dd)==1:
                    (x,y),=dd
                    eligible=[h for h,(c2,r2) in P.items() if h!=g and (contains(c2,x) or contains(r2,y))]
                else:
                    eligible=[h for h,M in G.items() if h!=g and rank_after(M,dd)<=rr[h]]
                rep=span_rep(eligible,g)
                if rep is None:continue
                gs=[g]+[eligible[k] for k in bits(rep)]
                New={k:list(M) for k,M in G.items()}
                transfer(New,gs,dd)
                Z=emit(New,axis,i,j);assert calc(Z)==target and len(Z)<len(T)
                return Z,{'axis':axis,'pivots':gs,'delta':dd,'checked':checked+[dict(stats)]}
        checked.append({'axis':axis,'groups':len(G),'ranks':dict(Counter(rr.values())),**stats})
    return None,{'checked':checked}
def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--no-rank2',action='store_true');a=p.parse_args()
    J=json.loads(a.input.read_bytes());R=[]
    for k,item in enumerate(J['pool']):
        T=list(map(tuple,item['terms']));assert calc(T)==target
        Z,r=scan(T,rank2=not a.no_rank2)
        r.update({'seed':k,'rank':len(Z) if Z else len(T),'terms':Z});R.append(r)
        a.output.write_text(json.dumps({'shape':[4,2,5],'input':str(a.input),'results':R},indent=2)+'\n')
        print({k:v for k,v in r.items() if k!='terms'},flush=True)
        if Z:break
if __name__=='__main__':main()
