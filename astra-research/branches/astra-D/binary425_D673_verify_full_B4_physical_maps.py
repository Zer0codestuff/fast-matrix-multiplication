import sys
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
raw=[l for l in Path(sys.argv[1]).read_text().splitlines() if l.startswith('CLEAN14 ')]
src=[{'str':l,'atoms':[(int(a),int(b)) for a,b in re.findall(r'(\d+),(\d+)',l.split(' ATOMS ')[1])]} for l in raw]
seen=set();rep=[];maps=0
for l in Path(sys.argv[2]).read_text().splitlines():
    if l.startswith('REP '):
        q=int(l.split()[1]);assert 1<=q<=len(raw) and q not in seen;seen.add(q);rep.append(q)
    if l.startswith('ISO '):
        q,p,*X=map(int,re.findall(r'\d+',l));assert 1<=q<=len(raw) and p in rep and q not in seen
        assert len(X)==8 and rank(X[:4])==4 and rank(X[4:])==4
        L=[dy(a,b) for a,b in src[p-1]['atoms']]
        R=[dy(gl(a,X[:4]),gl(b,[1]+[2*z for z in X[4:]])) for a,b in src[q-1]['atoms']]
        assert rank(L)==rank(R)==rank(L+R)==14
        seen.add(q);maps+=1
assert len(seen)==len(src) and len(rep)>0
assert maps+len(rep)==len(seen)
print(dict(raw=len(src),rep=len(rep),actual_isotopies=maps,rank=14))
Path(sys.argv[3]).write_text(''.join(raw[q-1]+'\n' for q in rep))
