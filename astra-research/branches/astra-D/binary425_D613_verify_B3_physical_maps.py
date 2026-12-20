from pathlib import Path
import re
def rank(V):
    B={}
    for x in V:
        while x:
            k=x.bit_length()-1
            if k not in B:
                B[k]=x
                break
            x^=B[k]
    return len(B)
def gl(x,G):
    z=0
    for i,c in enumerate(G):
        if (x>>i)&1:z^=c
    return z
def dy(a,b):
    return sum(b<<(5*i) for i in range(4) if (a>>i)&1)
raw=[l for l in Path('binary425-D605-clean13-Bfibre3-atlas.log').read_text().splitlines() if l.startswith('CLEAN13 ')]
src=[{'str':l,'atoms':[(int(a),int(b)) for a,b in re.findall(r'(\d+),(\d+)',l.split(' ATOMS ')[1])]} for l in raw]
seen=set();rep=[];maps=0
for l in Path('binary425-D613-clean13-B3-physical-isotopies.log').read_text().splitlines():
    if l.startswith('REP '):
        q=int(l.split()[1]);assert 1<=q<=len(raw) and q not in seen;seen.add(q);rep.append(q)
    if l.startswith('ISO '):
        q,p,*X=map(int,re.findall(r'\d+',l));assert 1<=q<=len(raw) and p in rep and q not in seen
        assert len(X)==9 and rank(X[:4])==4 and rank(X[4:])==5 and X[4]==1
        L=[dy(a,b) for a,b in src[p-1]['atoms']]
        R=[dy(gl(a,X[:4]),gl(b,X[4:])) for a,b in src[q-1]['atoms']]
        assert rank(L)==rank(R)==rank(L+R)==13
        seen.add(q);maps+=1
assert len(seen)==len(src)==8128 and len(rep)==15
assert maps+len(rep)==len(seen)
print(dict(raw=len(src),rep=len(rep),actual_isotopies=maps,rank=13))
Path('binary425-D613-clean13-B3-representatives.log').write_text(''.join(raw[q-1]+'\n' for q in rep))
