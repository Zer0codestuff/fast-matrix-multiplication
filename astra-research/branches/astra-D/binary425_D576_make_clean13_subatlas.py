from pathlib import Path
import re
def add(E,v):
    while v:
        i=v.bit_length()-1
        if not E[i]:
            E[i]=v
            return
        v^=E[i]
def rem(E,v):
    for i,b in enumerate(E[::-1]):
        if (v>>(len(E)-1-i))&1:v^=b
    return v
def dy(a,b):return sum(b<<(i*5) for i in range(4) if (a>>i)&1)
def emit(kind,c,E):
    assert sum(x!=0 for x in E)==13
    out=[(a,b) for a in range(1,16) for b in range(1,32) if rem(E,dy(a,b))==0]
    print('CLEAN13',kind,c,'ATOMS',*(','.join(map(str,p)) for p in out))
for m in (13,14,15):
    i=0
    for l in Path(f'binary425-D494-catalogue-{m}.log').read_text().splitlines():
        if not l.startswith('CLEAN7_UNIQUE_FULL '):continue
        i+=1
        B=[(int(a),int(b)) for a,b in re.findall(r'(\d+):(\d+)',l)]
        assert len(B)==m
        basis=[]
        R=[0]*32
        for a,b in B:
            r=rem(R,b)
            if r:add(R,b);basis.append(b)
        assert len(basis)==5
        K={}
        for i0 in range(32):
            x=0
            for j,b in enumerate(basis):
                if (i0>>j)&1:x^=b
            K[x]=i0
        E=[0]*20
        for a,b in B:add(E,dy(a,K[b]))
        emit('unique',i,E)
i=0
for l in Path('binary425-D477-all-triple-fibre-lifts.log').read_text().splitlines():
    if not l.startswith('CLEAN7_FIBRE3 '):continue
    i+=1; E=[0]*20
    a,b=l.split(' ghost ')[1].split(' BASIS ')
    g=tuple(map(int,a.split()));assert len(g)==3
    for q in g:add(E,dy(1,q))
    for a,b,f in re.findall(r'\((\d+),(\d+),(\d+)\)',b.split(' HIGH')[0]):
        add(E,dy(int(a)<<1,int(b))^dy(1,int(f)))
    emit('fibre3',i,E)
