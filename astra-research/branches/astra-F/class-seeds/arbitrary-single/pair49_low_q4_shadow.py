#!/usr/bin/env python3
"""Low-rank shadow necessary conditions on unproductive size-16 quotient frames."""
from pair49_shrink import *
def quarter(q,L):
    N=(1<<q)-1
    C=[[sum(1<<(j-1) for j in c) for c in combinations(range(1,N+1),z) if not xor_words(c)] for z in range(3,L+1)]
    W=defaultdict(set)
    for B in range(1,1<<N):
        p=B.bit_count()
        if p<q or len(system_cols(j+1 for j in bits(B)))<q:continue
        S=[];curr=1
        for c in C:
            curr+=sum((B&t)==t for t in c);S.append(curr)
        W[p].add(tuple(S))
    return {p:sorted(x for x in X if not any(all(a<=b for a,b in zip(y,x)) and x!=y for y in X)) for p,X in W.items()}

def spectral(T,R,m,L):
    a,b=(m+1)%3,(m+2)%3;Ra,Rb,Rc=R[a],R[b],R[m];q=[]
    M=[xor_words(sum(t[b]<<(j*Rb) for j in bits(t[a])) for t in T if t[m]>>k&1) for k in range(Rc)]
    ss=[0];rank=[0]
    for f in range(1,1<<Rc):
        j=(f&-f).bit_length()-1;w=ss[f^(1<<j)]^M[j];ss.append(w)
        rank.append(len(system_cols((w>>(Rb*k))&((1<<Rb)-1) for k in range(Ra))))
    B=system_cols(u for u,r in enumerate(rank) if r==1);Q={}
    for f,k in enumerate(rank):
        x=f
        for i,b in sorted(B.items(),reverse=True):
            if x>>i&1:x^=b
        Q[x]=min(k,Q.get(x,100))
    assert len(Q)==1<<(Rc-len(B))
    return len(B),[sum(k<=j for k in Q.values()) for j in range(3,L+1)]

def replay():
    q=4;L=5;W=quarter(q,L)
    F=json.loads((H/'pair49_deep_removals_classified_n14_lowwide.json').read_text())
    out=[];counts=Counter()
    for i,d in enumerate(F):
        T,R=d['terms'],d['rank_type'];M=max(R)
        if M!=9:continue
        know=[]
        for m in range(3):
          if R[m]!=M:continue
          z,A=spectral(T,R,m,L);delta=M-z
          states={}
          for p,C in W.items():
            kern=p-q-delta
            if kern<0:continue
            R0=[v for v in C if all(x<=a*(1<<kern) for x,a in zip(v,A))]
            if R0:states[p]=R0
          know.append({'mode':m,'core':z,'shadow_counts':A,'eligible_occupancies':states})
        counts['types']+=1;counts['masks']+=len(d['masks'])
        if any(not x['eligible_occupancies'] for x in know):
            counts['mandatory_productive_types']+=1;counts['mandatory_productive_masks']+=len(d['masks'])
        out.append({'type':i,'masks':d['masks'],'charts':know})
    print('quarter',W,'counts',dict(counts),flush=True)
    (H/'pair49_low_q4_shadow.json').write_text(json.dumps({'quarter':W,'counts':counts,'charts':out},separators=(',',':'))+chr(10))

if __name__=='__main__':replay()
