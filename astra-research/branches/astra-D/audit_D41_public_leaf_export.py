"""Public leaf source/layout/hash conversion for the 48×63×75 D41 exact witness."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,gzip,sys,json
from math import gcd,lcm,prod
D=Path('D41-pinned-public-leaves')
sha={
 '18x24x25-r5870.json':('aba56906ff1ad1d822453e5258d1a8d50c8ebfd5ad8e9fcc5bf30c64c75ac688',None),
 '22x24x25_m6615_Q.json.gz':('6df56ae4701caae5f20b5ce14dee238285689f44bea2be62db1e632c2643ff6f','c0baf2f154e6ba173099d587d8ba13731baff0882c8dfbd9ce43f355fdfd7785'),
 '23x24x25_m6698_Q.json.gz':('ee7c549d9a526aacf3f2be8de2c7bf0b2a5cbaa3eab8033445ad1bc0275c95e7','8067079b22cbf8fcc9fc71379c4d837772ba0337d2b02cbfd77725e28bc00f79'),
}
def normal(V):
 V=sorted((i,v)for i,v in V if v)
 if not V:return F(0),()
 assert len(set(i for i,v in V))==len(V)
 d=lcm(*(q.denominator for i,q in V));W=[(i,int(v*d))for i,v in V];h=gcd(*(q for i,q in W))
 if W[0][1]<0:h=-h
 return F(h,d),tuple((i,v//h)for i,v in W)
def encode(w,U):
 return (' '.join(map(str,[w.numerator,w.denominator,*[n for V in U for n in [len(V),*(q for e in V for q in e)]]]))+'\n').encode()
def run(P):
 a=P.read_bytes();s0=hashlib.sha256(a).hexdigest();assert s0==sha[P.name][0]
 if P.suffix=='.gz':
    raw=gzip.decompress(a)
    s1=hashlib.sha256(raw[raw.index(b'"u":['):]).hexdigest()
    assert s1==sha[P.name][1]
    J=json.loads(raw);T=[tuple(tuple((v['index'],F(v['value']))for v in z)for z in U)for U in zip(*(J[k]for k in 'uvw'),strict=True)]
 else:
    J=json.loads(a);s1=None
    T=[tuple(tuple(zip(J[k+'_sparse'][str(j)]['i'],map(F,J[k+'_sparse'][str(j)]['c']),strict=True))for k in 'uvw')for j in range(J['m'])]
 Q=tuple(J['n']);m=J['m'];assert len(T)==m and (J.get('z2',False)is False)
 out='x'.join(map(str,Q))+f'_m{m}_Q_D41-pinned-leaf.txt.gz';path=D/out;h0=hashlib.sha256();D0=1
 with gzip.GzipFile(filename=str(path),mode='wb',mtime=0,compresslevel=3)as z:
   h=f'FMMQ1 {Q[0]} {Q[1]} {Q[2]} {m}\n'.encode();h0.update(h);z.write(h)
   for V in T:
     w,N=zip(*(normal(L)for L in V),strict=True);w=prod(w)
     assert w and all(0<=i<Q[j]*Q[(j+1)%3]for j,R in enumerate(N)for i,v in R)
     D0=lcm(D0,w.denominator);h=encode(w,N);h0.update(h);z.write(h)
 O=dict(source=P.name,source_archive_sha256=s0,source_published_factor_payload_sha256=s1,shape=Q,active=m,output=out,sha256_uncompressed=h0.hexdigest(),denominator_lcm_bits=D0.bit_length())
 print(O,flush=True);return O
if __name__=='__main__':
 O=[]
 for p in (map(Path,sys.argv[1:])if len(sys.argv)>1 else [D/a for a in sha]):
   O.append(run(p));Path('audit_D41_public_leaf_export_result.json').write_text(json.dumps(O,indent=2)+'\n')
