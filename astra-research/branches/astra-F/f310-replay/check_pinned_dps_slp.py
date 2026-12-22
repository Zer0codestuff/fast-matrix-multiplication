from fractions import Fraction as F
from collections import Counter
from itertools import product
from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parents[2]/'astra-D'
BLOB={'L':('87e1f9b73b78f25b79c1866895a13dc4d952b069','2d2e8761b768d06c7c8e6784f2b05b970ad7a7fa'),
      'R':('ed8f4a1785713a2180d632d0717b435c8fffb249','9f000c1c2aad07494fb48ed66499de4dfb415f5d'),
      'P':('5e66ababef1c123ad5bcf59a343286a26205c6df','4eda43ad3a0452ceaed5675d7489a587b03e9ab9')}
def digest(p):
    z=p.read_bytes()
    return hashlib.sha1(f'blob {len(z)}'.encode()+b'\0'+z).hexdigest()
def sms(p):
    r=p.read_text().splitlines();a,b,_=r[0].split()
    out=[[F(0)]*int(b) for _ in range(int(a))]
    for row in r[1:]:
        if not row.strip():continue
        i,j,x=row.split();i,j=map(int,(i,j))
        if i and j:out[i-1][j-1]=F(x)
    return out
def slp(p,n,r):
    tab={};ops=Counter()
    for i in range(n):
        v=tuple(F(i==j) for j in range(n))
        tab[f'i{i}']=v,v,0
    for line in p.read_text().splitlines():
        y,expr=line.strip().split(':=')
        assert y not in tab and expr[-1]==';'
        expr=expr[:-1].replace(' ','')
        t=re.findall(r'[ioxzy][0-9]+|[0-9]+|[+\-*/()]',expr)
        assert ''.join(t)==expr
        pos=0
        def term():
            nonlocal pos
            sign=1
            if t[pos] in ('+','-'):
                if t[pos]=='-':ops['sign']+=1;sign=-1
                pos+=1
            if t[pos]=='(':
                pos+=1;v,a,b=expr1();assert t[pos]==')';pos+=1
            else:
                v,a,b=tab[t[pos]];pos+=1
            while pos<len(t) and t[pos] in ('*','/'):
                op=t[pos];q=int(t[pos+1]);pos+=2
                assert q>0 and q.bit_count()==1
                w=F(q) if op=='*' else F(1,q)
                v=tuple(x*w for x in v);a=tuple(x*w for x in a);ops['scale']+=1
            if sign==-1:v=tuple(-x for x in v)
            return v,a,b
        def expr1():
            nonlocal pos
            v,a,b=term()
            while pos<len(t) and t[pos] in ('+','-'):
                s=1 if t[pos]=='+' else -1; pos+=1
                x,y,z=term()
                v=tuple(i+s*j for i,j in zip(v,x)); a=tuple(i+j for i,j in zip(a,y));b=1+max(b,z)
                ops['add']+=1
            return v,a,b
        tab[y]=expr1()
        assert pos==len(t)
    v,a,b=zip(*(tab[f'o{i}'] for i in range(r)))
    return list(map(list,v)),list(map(list,a)),max(b),dict(ops)
def exact_macro():
    H=[];PATH=[];rec=[]
    for z,n,r in [('L',16,48),('R',16,48),('P',48,16)]:
        a=P/f'D818-public-accurate48-{z}.slp'; b=P/f'd801-dps-public-4x4x4-accurate_{z}.sms'
        assert (digest(a),digest(b))==BLOB[z]
        u,v,d,cs=slp(a,n,r)
        assert u==sms(b)
        ens=sum(abs(x)<y for o,p in zip(u,v) for x,y in zip(o,p))
        rec.append(dict(tag=z,shape=[n,r],ops=cs,depth=d,strict_envelope_entries=ens))
        if z=='P':
            u=[[col[4*j+i] for i,j in product(range(4),repeat=2)] for col in zip(*u)]
            v=[[col[4*j+i] for i,j in product(range(4),repeat=2)] for col in zip(*v)]
        H.append(u);PATH.append(v)
    assert [r['ops']['add'] for r in rec]==[80,68,108]
    assert [r['ops']['scale'] for r in rec]==[4,8,16]
    assert [r['depth'] for r in rec]==[6,7,8]
    assert PH_equal(H[2],PATH[2])
    for ij,jk,ki in product(range(16),repeat=3):
        q=sum(a[ij]*b[jk]*c[ki] for a,b,c in zip(*H))
        assert q==int(ij%4==jk//4 and jk%4==ki//4 and ki%4==ij//4)
    return rec
def PH_equal(H,P):return all(abs(x)==y for u,v in zip(H,P) for x,y in zip(u,v))
def finite(rec):
    Z=json.loads((P/'verify-D820-dps48-mixed-signed-public-program.json').read_text())
    roots=Z['mixed_max_entry_eigen_roots']
    rootsF=[F(z['Q']) for z in Z['mixed_Frobenius_eigen_roots']]
    out=[]
    for d,fr,mr,fp,mp in ((1024,'3.548','2.728',61,60),(256,'3.829','2.924',65,63)):
        u=F(1,d)
        A,B,C=[(1+u)**r['depth']-1 for r in rec]
        es=[];hs=[];gs=[]
        for (l,ll),(r,rr) in roots:
            l,ll,r,rr=map(lambda z:F(z['Q']),(l,ll,r,rr))
            g=l*r; f=(1+C)*(l+A*ll)*(r+B*rr)
            gs.append(g);es.append(f);hs.append(f-g)
        g,f,h=max(gs),max(es),max(hs)
        assert h>=f-g and f<F(mr)**2 and 1+h/(u*(g-1))<mp
        c,cc,p,p01,p10,p11=rootsF
        gf=c*p;ff=(c+C*cc)*(p+A*p10+B*p01+A*B*p11);hf=ff-gf
        assert ff<F(fr)**2 and 1+hf/(u*(gf-1))<fp
        out.append(dict(u=str(u),Frobenius_finite_cap=float(1+hf/(u*(gf-1))),max_finite_cap=float(1+h/(u*(g-1))),
                        difference_between_two_h_choices=float(h-(f-g))))
    return out
if __name__=='__main__':
    rec=exact_macro()
    print(json.dumps(dict(status='PASS',pinned_Git_blob_object_hashes=BLOB,path_maps=rec,
                          coefficient_entries=2304,signed_Brent=4096,
                          D820_independent_envelope_recurrence=finite(rec)),indent=2))
