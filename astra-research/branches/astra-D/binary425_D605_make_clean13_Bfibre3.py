from pathlib import Path
import re
def dy(a,b):return sum(b<<(5*i) for i in range(4) if (a>>i)&1)
def add(R,x):
    while x:
        k=x.bit_length()-1
        if not R[k]:R[k]=x;return
        x^=R[k]
def valid(R,x):
    while x:
        k=x.bit_length()-1
        if not R[k]:return False
        x^=R[k]
    return True
tab=[[dy(a,b)for b in range(32)]for a in range(16)]
for i,line in enumerate(Path('binary425-D484-B-fibre3-lifts.log').read_text().splitlines()):
    if not line.startswith('CLEAN7_BFIBRE3 '):continue
    W,A=map(int,re.search(r'normal (\d+) alpha (\d+)',line).groups())
    g=W&-W
    E=[0]*20
    for a in range(1,16):
        if not ((a&W).bit_count()&1):add(E,tab[a][1])
    for j,(b,a) in enumerate(re.findall(r'\((\d+),(\d+)\)',line.split(' BASIS ')[1].split(' HIGH ')[0])):
        add(E,tab[int(a)][int(b)<<1]^(tab[g][1] if (A>>j)&1 else 0))
    assert sum(bool(x)for x in E)==13
    out=[(a,b)for a in range(1,16)for b in range(1,32)if valid(E,tab[a][b])]
    print('CLEAN13 B3',i,'ATOMS',*(','.join(map(str,p))for p in out))
