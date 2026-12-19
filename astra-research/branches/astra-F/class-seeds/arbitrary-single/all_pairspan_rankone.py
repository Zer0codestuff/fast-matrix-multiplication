#!/usr/bin/env python3
"""All rank-one matrices in the three ambient pair spans of each five rank47 seeds."""
from split_incident_flip import *
from subprocess import run
from struct import pack
from collections import Counter
def simple(cols):
    S={}
    for i,x in enumerate(cols):
        v=1<<i
        while x:
            j=x.bit_length()-1
            if j not in S:S[j]=(x,v);break
            y,z=S[j];x^=y;v^=z
        assert x
    return S
def main(n):
    S=read(n);out=[]
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3
        def dyad(x,y):return sum(y<<(16*j) for j in bits(x))
        A=[dyad(t[a],t[b]) for t in S];W=simple(A)
        Q=BinaryQuotient.build(A,256,0);d=len(Q.free)
        rng=Random(519320);Z=[rng.getrandbits(d) for _ in range(64)]
        P=[sum(((w&v).bit_count()%2)<<j for j,w in enumerate(Z)) for v in Q.q]
        assert all(not xor_words(P[i] for i in bits(x)) for x in A)
        stem=H/f'{n}_ambient_pairspan_rankone_axis{m}'
        stem.with_suffix('.bin').write_bytes(pack('<256Q',*P))
        p=run([str(H/'all_pairspan_rankone.run'),str(stem.with_suffix('.bin'))],text=True,capture_output=True,check=True)
        cand=[]
        for l in p.stdout.splitlines():
            if l.startswith('checked'):trace=l;continue
            u,v=map(int,l.split());x=dyad(u,v);k=0
            while x:
                j=x.bit_length()-1
                if j not in W:break
                y,z=W[j];x^=y;k^=z
            if not x:
                assert dyad(u,v)==xor_words(A[j] for j in bits(k))
                cand.append({'a':u,'b':v,'support':list(bits(k)),'size':k.bit_count()})
        assert sum(t['size']==1 for t in cand)==47
        print(n,m,trace,'actual',len(cand),'other',Counter(t['size'] for t in cand if t['size']>1),flush=True)
        out.append({'mode':m,'trace':trace,'actual':cand})
    (H/f'{n}_ambient_pairspan_rankone.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
    for n in sys.argv[1:] or ('AT47','KM47','C3','C4','C5'):main(n)
