from pathlib import Path
import re
def dy(a,b):return sum(b<<(5*i) for i in range(4) if (a>>i)&1)
TAB=[[dy(a,b) for b in range(32)]for a in range(16)]
def add(R,x):
    while x:
        k=x.bit_length()-1
        if not R[k]:R[k]=x;return
        x^=R[k]
def basis(T):
    R=[0]*20
    for v in T:add(R,v)
    return R
def inspan(R,x):
    while x:
        k=x.bit_length()-1
        if not R[k]:return False
        x^=R[k]
    return True
def gl(x,G):
    z=0
    for j,c in enumerate(G):
        if (x>>j)&1:z^=c
    return z
def f2r(X):
    R=[0]*20
    for x in X:add(R,x)
    return sum(bool(x)for x in R)
raw=[]
for t in range(2):
    for line in Path(f'binary425-D504-fourfold-lifts-type{t}.log').read_text().splitlines():
        if not line.startswith('CLEAN6_FIBRE4 '):continue
        g,basisdata=line.split(' ghost ')[1].split(' BASIS ')
        T=[[(1,int(u))]for u in g.split()]
        for a,b,f in re.findall(r'\((\d+),(\d+),(\d+)\)',basisdata.split(' HIGH ')[0]):
            T.append([(int(a)<<1,int(b)),(1,int(f))])
        raw.append(T)
ids=set();reps=[];elim=0
for l in Path('binary425-D583-fourfold-clean14-isotopy-witnesses.log').read_text().splitlines():
    if l.startswith('REP '):
        i=int(l.split()[1]);reps.append(i);ids.add(i)
    elif l.startswith('ISO '):
        i,j,*V=map(int,re.findall(r'\d+',l));assert j in reps and i not in ids and len(V)==9
        ids.add(i);elim+=1;G,H=V[:4],V[4:]
        assert f2r(G)==4 and f2r(H)==5
        a=[sum((TAB[x][y]for x,y in vs),0) for vs in ()]   # only XOR below
        def value(vs,G,H):
            x=0
            for a,b in vs:x^=TAB[gl(a,G)][gl(b,H)]
            return x
        P=[value(vs,(1,2,4,8),(1,2,4,8,16))for vs in raw[j-1]]
        Q=[value(vs,G,H)for vs in raw[i-1]]
        assert f2r(P)==f2r(Q)==f2r(P+Q)==14
print(dict(raw=len(raw),covered=len(ids),retained=len(reps),direct_isotopies=elim,physical_rank=14),flush=True)
large=set()
for j,T in enumerate(raw,1):
    P=[]
    for vs in T:
        z=0
        for a,b in vs:z^=TAB[a][b]
        P.append(z)
    R=basis(P);assert sum(bool(x)for x in R)==14
    C=[(a,b)for a in range(1,16)for b in range(1,32)if inspan(R,TAB[a][b])]
    if len(C)<16:continue
    D=set(C);n=0
    for i,(a,b) in enumerate(C):
        for u,v in C[i+1:]:
            w=(a^u,b^v)
            if a!=u and b!=v and w>(u,v) and w in D:n+=1
    if n>=8:large.add(j)
assert large==ids and len(raw)==19456 and len(large)==10776 and len(reps)==56
print(dict(valid_count_and_geometry=10776,excluded_by_count_or_geometric_lines=8680,covered=True),flush=True)
