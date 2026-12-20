from pathlib import Path
import re
def dy(a,b,n):return sum(b<<(n*i)for i in range(4)if (a>>i)&1)
def add(R,x):
    while x:
        k=x.bit_length()-1
        if not R[k]:R[k]=x;return
        x^=R[k]
def inside(R,x):
    while x:
        k=x.bit_length()-1
        if not R[k]:return False
        x^=R[k]
    return True
seen=set(); n=0
for l in Path('binary425-D483-B-fibre3-projected.log').read_text().splitlines():
    if not l.startswith('PASS '):continue
    nums=tuple(map(int,l.split()[1:]));assert len(nums)==20;R=[0]*16
    for b,a in zip(nums[::2],nums[1::2]):add(R,dy(b,a,4))
    assert sum(bool(x)for x in R)==10
    C={(a,1)for a in range(1,16)}
    for a in range(1,16):
        for b in range(1,16):
            if inside(R,dy(b,a,4)):C.add((a,b<<1));C.add((a,(b<<1)^1))
    C=sorted(C);n+=1
    key=tuple(C)
    if key in seen:continue
    seen.add(key);T=set(C);h=sum(1for i,(a,b)in enumerate(C)for u,v in C[i+1:] if a!=u and b!=v and (a^u,b^v)>(u,v) and (a^u,b^v)in T)
    print('CLEAN14',n,'LINES',h,'COUNT',len(C),'ATOMS',*(','.join(map(str,p))for p in C))
print('SUMMARY',n,len(seen))
