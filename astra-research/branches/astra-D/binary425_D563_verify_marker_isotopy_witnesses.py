from pathlib import Path
import re
def dy(a,b): return sum(b<<(5*i) for i in range(3) if a>>i&1)
def push(R,v):
    while v:
        i=v.bit_length()-1
        if i not in R:
            R[i]=v
            return
        v^=R[i]
def rank(C):
    R={}
    for x in C: push(R,x)
    return len(R)
def gl(a,G):
    z=0
    for i,v in enumerate(G):
        if (a>>i)&1:z^=v
    return z
for t,n0,n1 in [(0,6444,1615),(1,1872,234)]:
    A=(1,2,5,5,6,3,3,4,7,7) if t==0 else (3,3,5,7,7,2,2,4,6,6)
    raw=[]
    for l in Path(f'binary425-D538-soft-high-projected-type{t}.log').read_text().splitlines():
        if l.startswith('PASS '):
            U=tuple(map(int,re.findall(r'\d+',l.split(',')[0])))
            assert len(U)==5
            raw.append((l,(1,2,4,8,16)+U))
    reps=[]; rec=0; done=set()
    for l in Path(f'binary425-D562-soft-high-marker-isotopy-witnesses-type{t}.log').read_text().splitlines():
        if l.startswith('REP '):
            i,=map(int,l.split()[1:]);assert i not in done;done.add(i);reps.append(i)
        elif l.startswith('ISO '):
            i,j,*V=map(int,re.findall(r'\d+',l))
            assert i not in done and j in reps and len(V)==8
            done.add(i);rec+=1
            X,Y=V[:3],V[3:]
            assert rank(X)==3 and rank(Y)==5
            P=[dy(a,b) for a,b in zip(A,raw[j-1][1])]
            G=[dy(gl(a,X),gl(b,Y)) for a,b in zip(A,raw[i-1][1])]
            assert rank(P)==rank(G)==rank(P+G)==10
            source=raw[i-1][1];target=raw[j-1][1]
            assert {(gl(A[h],X),gl(source[h],Y)) for h in range(5)}=={(A[h],target[h]) for h in range(5)}
            def groups(B,c=None,d=None):
                out={}
                for h in range(5,10):
                    a,b=A[h],B[h]
                    if c is not None:a,b=gl(a,c),gl(b,d)
                    U=out.setdefault(a,{0});U.update(x^b for x in tuple(U))
                return out
            assert groups(source,X,Y)==groups(target)

    expected=[l for l in Path(f'binary425-D562-soft-high-marker-isotopy-type{t}.log').read_text().splitlines() if l.startswith('PASS ')]
    assert done==set(range(1,n0+1)) and len(reps)==n1
    assert [raw[i-1][0] for i in reps]==expected
    print(dict(type=t,raw=len(raw),retained=len(reps),direct_isotopies=rec,rank=10))
