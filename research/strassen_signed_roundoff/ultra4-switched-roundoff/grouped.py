"""Signed Gram trace transfer between the two states of switched Strassen."""
from sparse_block import *
import subprocess
def pathgroups(digits,mask,O=None,ss=0):
    if O is None:O=shape()
    R=[[],[]];W=[[dict(x)for x in O[s][2]]for s in (0,1)]
    def f(j,s,u,v):
        if j==len(digits):R[s].append((u,v));return
        for r in range(7):
            if digits[j] in W[s][r]:
                f(j+1,s^(mask>>r&1),pair(u,O[s][0][r]),pair(v,O[s][1][r]))
    f(0,ss,[(0,1)],[(0,1)])
    return R
def calc(depth,mask):
    symmetry(mask);O=shape();digits=list(itertools.product(range(2),repeat=depth))
    inp='\n'.join(params(4**depth,R)for d in digits for s in (0,1)for R in pathgroups(d,mask,O,s))+'\n'
    c=subprocess.run([str(P/'fast_tri')],input=inp,text=True,capture_output=True,check=True)
    data=[list(map(int,l.split()))for l in c.stdout.splitlines()]
    result=[];caps=[Q(0)]*3
    for i,d in enumerate(digits):
        records=data[4*i:4*i+4]
        assert len(records)==4
        m=[]
        for a,b,c,e,p in records:m.append((Q(a,b),Q(c,e),Q(p)))
        maxima=[max(m[0][j]+m[2][j],m[1][j]+m[3][j])for j in range(3)]
        caps=[max(x,y)for x,y in zip(caps,maxima)]
        result.append({'digits':d,'matrices':records,'max_column':list(map(Qlist,maxima))})
    stat={'signed_both_product':Qlist(caps[0]*caps[1]),'unsigned':Qlist(caps[2]),'degree':depth,'mask':mask,'max':list(map(Qlist,caps))}
    return {'metrics':stat,'results':result}
if __name__=='__main__':
    depth,mask=map(int,sys.argv[1:3]);q=calc(depth,mask)
    f=P/f'grouped{depth}_{mask}.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==json.loads(json.dumps(q))
    else:f.write_text(json.dumps(q,separators=(',',':'))+'\n')
    print(q['metrics'],float(Q(*q['metrics']['signed_both_product']))**(1/(2*depth)))
