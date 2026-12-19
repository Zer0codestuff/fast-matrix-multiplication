#!/usr/bin/env python3
"""Substitution plus rank of Koszul flattenings for the deepest n11 tensor."""
from pair49_shrink import *

def quotient(v):
    j=v.bit_length()-1
    def proj(x):
        if x>>j&1:x^=v
        return (x&((1<<j)-1))|((x>>(j+1))<<j)
    assert not proj(v)
    return proj
def koszul(S,m,v,sec=None):
    a,b=(m+1)%3,(m+2)%3
    g=quotient(v)
    P=[sum(1<<j for j in c) for c in combinations(range(5),2)]
    Q={sum(1<<j for j in c):i for i,c in enumerate(combinations(range(5),3))}
    T={};ra=6-int(sec is not None and sec[0]==a);rb=6-int(sec is not None and sec[0]==b)
    q=quotient(sec[1]) if sec else (lambda x:x)
    for t in S:
        A=g(t[m]);B=q(t[a]) if sec and sec[0]==a else t[a];C=q(t[b]) if sec and sec[0]==b else t[b]
        for j in bits(B):
            for h in bits(A):T[j,h]=T.get((j,h),0)^C
    return len(system_cols(xor_words(T.get((j,h),0)<<(rb*Q[p|(1<<h)]) for h in range(5) if not p>>h&1)
                           for p in P for j in range(ra)))
if __name__=='__main__':
    A=json.loads((H/'pair49_deep_removals_classified_n11.json').read_text())
    i=next(i for i,t in enumerate(A) if t['rank_type']==[6,6,6]);S=A[i]['terms']
    out=[]
    for m in range(3):
        F={x:koszul(S,m,x) for x in range(1,64)}
        bad=[x for x in F if F[x]<=54];rk=len(system_cols(bad))
        print(m,dict(Counter(F.values())),'bad',len(bad),'span',rk,flush=True)
        out.append({'mode':m,'rank_by_direction':F,'bad_directions':bad,'bad_span_dim':rk})
    compatible=[];forced=[]
    for a,b in combinations(range(3),2):
        N=Counter()
        for x,y in product(out[a]['bad_directions'],out[b]['bad_directions']):
            k=max(koszul(S,a,x,(b,y)),koszul(S,b,y,(a,x)))
            N[k]+=1
            if k>54:continue
            compatible.append((a,b,x,y))
            if k>48:forced.append((a,b,x,y))
        print(a,b,'two-mode quotient ranks',dict(N),'forced coincidence',sum(v for k,v in N.items() if 48<k<=54),flush=True)
    (H/'pair49_deep_n11_substitution_koszul.json').write_text(json.dumps({'type':i,'modes':out,'forced_coincidence':forced,'allowed_pairs':compatible},separators=(',',':'))+chr(10))
