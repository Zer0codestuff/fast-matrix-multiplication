"""Generate just one branch's active product paths, and certify output-word symmetry."""
from block import *
def shape():
    B,A=base();return [[[[ (a,c)for a,c in enumerate(v)if c]for v in rows]for rows in Y]for Y in (B,A)]
def pair(u,v):return [(4*a+b,c*d)for a,c in u for b,d in v]
def paths(digits,mask,O=None):
    if O is None:O=shape()
    R=[];W=[[dict(x)for x in O[s][2]]for s in (0,1)]
    def f(j,s,u,v):
        if j==len(digits):R.append((u,v));return
        for r in range(7):
            if digits[j] in W[s][r]:
                f(j+1,s^(mask>>r&1),pair(u,O[s][0][r]),pair(v,O[s][1][r]))
    f(0,0,[(0,1)],[(0,1)])
    return R
def params(N,R):
    s=[N,len(R)]
    for i in range(2):
        for r in R:
            a=r[i];s.append(len(a));s.extend(u for p in a for u in p)
    return ' '.join(map(str,s))
def symmetry(mask):
    B,A=base();mp=[0,4,3,2,1,6,5]
    assert all(((mask>>i)&1)==((mask>>j)&1)for i,j in enumerate(mp))
    for T in (B,A):
        for i,j in enumerate(mp):
            sign=1
            for M in T:
                a=M[i][::-1];b=M[j]
                q=(1 if a==b else -1);assert a==[q*z for z in b];sign*=q
            assert sign==1
def main():
    import subprocess
    n=int(sys.argv[1]);mask=int(sys.argv[2])if len(sys.argv)>2 and not sys.argv[2].startswith('--')else 13
    symmetry(mask);O=shape();digits=list(itertools.product(range(2),repeat=n))
    inp='\n'.join(params(4**n,paths(d,mask,O))for d in digits)+'\n'
    s=subprocess.run([str(P/'fast_tri')],input=inp,text=True,capture_output=True,check=True)
    a=[list(map(int,l.split()))for l in s.stdout.splitlines()]
    z=[Q(b,c)*Q(d,e)for b,c,d,e,_ in a];k=z.index(max(z));h=max(p[-1]for p in a)
    print(n,mask,float(max(z))**(.5/n),math.sqrt(float(max(z))),digits[k],h,flush=True)
    out={'per_digit_word':[[*d,*r]for d,r in zip(digits,a,strict=True)],'max_gram_sq':Qlist(max(z)),'max_standard':h}
    f=P/f'sparse{n}_{mask}.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==out
    else:f.write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
