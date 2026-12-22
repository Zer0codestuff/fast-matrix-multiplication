#!/usr/bin/env python3
"""Dual multigraded prolongation beyond pair incidence for C1210 rank-10 profiles."""
from itertools import product,combinations_with_replacement
from collections import Counter
import inspect
from pathlib import Path
import argparse,json
import scout_C1210_two_ranktwo_mask_exact_flag_refinement as P
from verify_C1200_trace_mask_border9_standalone import Field,PAIRS

# Identical branch pruning; expose its final containing spaces rather than only dimensions.
source=inspect.getsource(P.contact)
assert 'return None,{w:len(B)' in source
exec(source.replace('return None,{w:len(B) for w,B in G.items()},[w for w in G if len(G[w])>al[w]]','return None,G,[w for w in G if len(G[w])>al[w]]'),P.__dict__)

def coordinates(D,dd):
    return list(product(*(list(combinations_with_replacement(range(n),d)) for n,d in zip(D,dd))))

def prolong(F,D,dd,m,space):
    old=coordinates(D,dd); lookup={q:k for k,q in enumerate(old)}
    n=D[m];d=len(space)
    if not d:return []
    cons=set()
    vv=[tuple(a[k] for a in space) for k in range(len(old))]
    for k,q in enumerate(old):
        for i in set(q[m]):
            for j in range(i+1,n):
                q2=list(q); z=list(q[m]);z.remove(i);z.append(j);q2[m]=tuple(sorted(z))
                u=vv[k];v=vv[lookup[tuple(q2)]]
                if not any(u) and not any(v):continue
                a=[0]*(n*d); a[j*d:(j+1)*d]=u;a[i*d:(i+1)*d]=map(lambda x:F.r(-x),v)
                cons.add(tuple(a))
    ns=F.null(sorted(cons),n*d)
    if not ns:return []
    nd=list(dd);nd[m]+=1;ans=[]
    for q in coordinates(D,nd):
        j=q[m][-1];w=list(q);w[m]=q[m][:-1]
        k=lookup[tuple(w)]; v=vv[k]
        ans.append([F.r(sum(a*b for a,b in zip(u[j*d:(j+1)*d],v))) for u in ns])
    return list(map(list,zip(*ans)))

def close(M,S,depth):
    F=M.F; D=M.dims; loss=[]; EA={(1,1,1):S}
    for l in range(1,depth+1):
        for d in product(range(l+1),repeat=3):
            if sum(d)!=l:continue
            k=tuple(1+v for v in d);est=[]
            for m,u in enumerate(d):
                if not u:continue
                e=list(k);e[m]-=1;e=tuple(e)
                T=prolong(F,D,e,m,EA[e]);est.append(T)
            T=est[0]
            # Successive prolongations commute: each imposes all unit contractions into earlier spaces.
            assert len({len(U) for U in est})==1,(k,[len(U) for U in est])
            loss.append((k,len(T)))
            if len(T)<M.r:return loss
            EA[k]=T
    return loss

def run(depth,limit):
    M=P.ModelTwo(Field(0),4,10); Ls=[M.envelopes(*q)[0] for q in PAIRS]
    known=json.loads(Path('C-FMM-1210-WIDTH4-BOTH-R10-EXACT-FLAG-REFINEMENT.json').read_text())['survivors'];out=[]
    for i,item in enumerate(known[:limit]):
        z=item['case'];U,Y=P.exactE(M,Ls,z);pre=P.cap_from_footprints(M,U,Y)
        lookup={tuple(w):h for w,h in item['actual']}; al={w:lookup.get(w,0) for w in Y}
        fail,G,free=P.contact(M,U,Y,al,pre);assert not fail and [tuple(x) for x in item['freeweights']]==free
        full=[v for V in G.values() for v in V]
        D=close(M,full,depth);out.append(dict(case=i,profile=z,dim=len(full),free=free,H=D))
        print(i,tuple(z[x] for x in 'ijk'),'dim',len(full),'Hilbert',D,flush=True)
    Path('C-FMM-1215-WIDTH4-BOTH-R10-TRIPLE-PROLONGATION.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--depth',type=int,default=3);A.add_argument('--limit',type=int,default=28);a=A.parse_args();run(a.depth,a.limit)
