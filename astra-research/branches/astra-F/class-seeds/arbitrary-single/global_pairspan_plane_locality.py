#!/usr/bin/env python3
"""Support-union and native-circuit bound for planes containing a rank-three split."""
from global_pairspan_plane_circuits import *
from functools import lru_cache

def main():
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    G=dict(json.loads((H/'global_pairspan_rank2_complete.json').read_text())['all_buckets'])
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    D=[mat(a,b) for a,b in zip(A,B)];W={}
    for i,x in enumerate(D[:47]):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in W:W[k]=(x,z);break
            y,u=W[k];x^=y;z^=u
        assert x
    J=sorted(W,reverse=True)
    AA0={(a,b): (1<<j if j<47 else (1<<47)-1) for j,(a,b) in enumerate(zip(A,B))}
    PA={a:b for a,b in AA0};PB={b:a for a,b in AA0}
    @lru_cache(maxsize=250000)
    def syn(a,b):
        x=mat(a,b)
        for k in J:
            if x>>k&1:x^=W[k][0]
        return x
    @lru_cache(maxsize=None)
    def diffs(q):
        return tuple(sorted({p[2]^r[2] for p,r in combinations(G.get(q,()),2) if (p[2]^r[2]).bit_count()<=16}))
    S=json.loads((H/'global_pairframe_switch_isotopies.json').read_text())
    perm=[u[4:] for r in S['frames']['AT47']['orientations'].values() for u in r['maps'] if u[4:][47]==47]
    assert len(perm)==12
    R=[int(l.split()[0]) for l in (H/'all_pairspan_rank3_AT47.log').read_text().splitlines()[2:] if l.endswith(' 3')]
    rep=[];held=set()
    for w in sorted(R):
        if w in held:continue
        L=list(bits(w));held.update(sum(1<<p[j] for j in L) for p in perm)
        if w.bit_count()<=16:rep.append(w)
    assert held==set(R)
    cnt=Counter();V=Counter();maxarg=[];best=0
    @lru_cache(maxsize=160000)
    def relations(mask):
        I=list(bits(mask));P={};basis=[]
        for j in I:
            v=C[j];z=1<<j
            while v:
                k=v.bit_length()-1
                if k not in P:P[k]=(v,z);break
                q,t=P[k];v^=q;z^=t
            if not v:basis.append(z)
        R0=[0]
        for x in basis:R0+= [x^u for u in R0]
        return tuple(r for r in R0 if r)
    def analyze(w,T):
        nonlocal best
        Q=[q for q,a,b in T]
        if not all(Q) or len(set(Q))!=3 or xor_words(Q):return
        L=set(u for q in Q for u in diffs(q))
        for q,a,b in T:
            if q in G:continue
            for z in [(a,PA.get(a,0)),(PB.get(b,0),b)]:
                u=AA0.get(z)
                if u and u.bit_count()<=16:L.add(u)
        M=w
        for u in L:M|=u
        if M.bit_count()>19:
            cnt['large unsearched union']+=1;return
        U=relations(M);v0=M.bit_count();cnt['examined']+=1;V['raw',v0]+=1
        for r in U:
            if (r&w).bit_count()%2:continue
            u=w
            for z in L:
                if not (z&r).bit_count()%2:u|=z
            if r&~u:continue
            v=u.bit_count()
            V['compatible circuit',v]+=1
            if v>best:best=v;maxarg.clear()
            if v==best and len(maxarg)<100:maxarg.append((w,Q,r,u))
    for w in rep:
        z=xor_words(D[i] for i in bits(w));R=[(z>>(16*j))&65535 for j in range(16)]
        Y=[sum((v>>j&1)<<i for i,v in enumerate(R)) for j in range(16)]
        AA=list(system_cols(Y).values());assert len(AA)==3
        cc={xor_words(a for j,a in enumerate(AA) if i>>j&1):i for i in range(8)}
        BB=[sum((cc[y]>>k&1)<<j for j,y in enumerate(Y)) for k in range(3)]
        N=set()
        for pp in combinations(range(1,8),3):
            if len(system_cols(pp))!=3:continue
            cs=[xor_words(a for j,a in enumerate(AA) if i>>j&1) for i in pp]
            co={xor_words(a for j,a in enumerate(pp) if i>>j&1):i for i in range(8)}
            bb=[xor_words(BB[j] for j in range(3) if co[1<<j]>>k&1) for k in range(3)]
            T=tuple(sorted((syn(a,b),a,b) for a,b in zip(cs,bb)))
            Q=tuple(x[0] for x in T)
            if Q in N:continue
            N.add(Q);analyze(w,T)
    out={'rank3_representatives_support_le16':len(rep),'counts':cnt,'max_circuit_compatible_union':best,'hist':[(e,k,v) for (e,k),v in sorted(V.items())],'examples':maxarg}
    print(len(rep),dict(cnt),'max compatible union',best,'hist',out['hist'],flush=True)
    (H/'global_pairspan_plane_locality_AT47.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
