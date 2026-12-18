"""Full 26-delta C17 audit using raw exact files and a separate parser."""
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction
import csv,gzip,hashlib,math,json
D=Path(__file__).resolve().parent
R=D.parents[2]
C=D.parent/'astra-C'
L={r['format']:r for r in csv.DictReader(open(R/'results.csv'))}
final=json.load(open(C/'C-FMM-17-final-summary.json'))['certificates']
def read(p):
    data=gzip.decompress(p.read_bytes()); h,*rows=data.splitlines();hdr=tuple(h.split())
    assert len(hdr)==5 and hdr[0]==b'FMMQ1'
    dims=tuple(map(int,hdr[1:4]));assert len(rows)==int(hdr[-1]);m,n,k=dims
    A=Counter()
    for r in rows:
        l=list(map(int,r.split())); w=Fraction(l[0],l[1]); i=2;Fs=[]
        assert w and l[1]>0
        for N in (m*n,n*k,k*m):
            s=l[i];i+=1
            q=l[i:i+2*s];i+=2*s;assert len(q)==2*s and s
            I=q[::2];U=q[1::2]
            assert I[0]>=0 and I[-1]<N and all(a<b for a,b in zip(I,I[1:])) and all(U)
            g=math.gcd(*U)*(1 if U[0]>0 else -1)
            w*=g
            Fs.append(tuple(zip(I,(x//g for x in U))))
        assert i==len(l)
        A[w,*Fs]+=1
    return dims,A,hashlib.sha256(data).hexdigest()
dst=[]
for qry,c in sorted(final.items()):
    x=L[qry]
    p=R/'schemes'/f"{qry}_m{x['products']}_Q.txt.gz";q=C/c['file']
    d,B,h=read(p);d2,A,h2=read(q)
    assert d==d2 and h==x['sha256_uncompressed'] and h2==c['sha256_uncompressed']
    assert sum(B.values())-sum(A.values())==1
    old=list((B-A).elements());new=list((A-B).elements())
    if (len(old),len(new))!=(5,4):raise RuntimeError('unexpected changed rows')
    den=math.lcm(*(w.denominator for w,*_ in old+new));M=defaultdict(int)
    for i,X in ((1,new),(-1,old)):
        for f,u,v,w in X:
            sc=i*int(den*f)
            for x,a in u:
                for y,b in v:
                    ac=sc*a*b
                    for z,c0 in w:
                        M[x,y,z]+=ac*c0
    assert not any(M.values())
    dst.append(dict(shape=list(d),old_sha=h,new_sha=h2,changed=[len(old),len(new)],
        touched=len(M),old_count=sum(B.values()),new_count=sum(A.values())))
    print(q.name,len(M),flush=True)
(D/'audit_C17_delta_all26_result.json').write_text(json.dumps(dst,indent=2)+'\n')
print('TOTAL',len(dst),sum(a['touched'] for a in dst),flush=True)
