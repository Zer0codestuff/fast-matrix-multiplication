"""Independently replay saved exact sparse linear tapes against all FMMQ factors."""
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,time,hashlib,io
from install_E51_column_aggregate import normalize,load,read

def replay(J):
    n=J['n'];code={i+1:{i:F(1)}for i in range(n)};code[0]={};gates={};ops={'A':0,'S':0};p=0
    def vec(i):return code[i]if i>=0 else {j:-v for j,v in code[-i].items()}
    for k,o,a,b in J['gates']:
        assert k>max(p,n)
        p=k;P=vec(a);gates[k]=(o,a,b)
        if o=='S':
            b=F(b);assert b not in (0,-1,1);code[k]={j:b*v for j,v in P.items()}
        else:
            assert o=='A'
            Q=vec(b);S=P.copy()
            for j,v in Q.items():
                w=S.get(j,0)+v
                if w:S[j]=w
                else:S.pop(j,None)
            code[k]=S
        ops[o]+=1
    Q=set(map(abs,J['outputs']))
    for k,(o,a,b) in reversed(gates.items()):
        assert k in Q
        Q.add(abs(a))
        if o=='A':Q.add(abs(b))
    reached=sum(0<i<=n for i in Q);assert all(vec(i)for i in J['outputs'])
    return [normalize(vec(i))for i in J['outputs']],ops,reached

def run(name):
    t0=time.monotonic();p=Path(name)
    with gzip.open(p,'rt')as f:J=json.load(f)
    assert J['FMM_linear_tape_format']==1 and len(J['shape'])==len(J['phases'])==3
    Z=[replay(P)for P in J['phases']];h=hashlib.sha256();S=tuple(J['shape']);rank=J['rank'];count=0
    assert all(len(q[0])==rank and len(J['masks'][k])<=J['phases'][k]['n']==S[k]*S[(k+1)%3]for k,q in enumerate(Z))
    A=[tuple(Z[k][0])for k in range(3)]
    with gzip.open(p.with_name(J['source_archive']),'rb')as f:
        header=f.readline();h.update(header);assert load(io.StringIO(header.decode()))==(S,rank)
        for i,line in enumerate(f):
            h.update(line);w,V=read(line.decode());b,c,d=(A[k][i]for k in range(3))
            assert w==b[0]*c[0]*d[0] and list(map(tuple,V))==list(map(tuple,(b[1],c[1],d[1]))),i
            for k,raw in enumerate(V):assert not {j for j,x in raw}&set(J['masks'][k])
            count+=1
    assert h.hexdigest()==J['source_archive_uncompressed_sha256'] and count==rank
    linear=sum(sum(ops.values())for _,ops,_ in Z)+rank-Z[2][2];assert linear==J['linear']
    O=dict(shape=S,products=rank,linear=linear,checked_factors=3*rank,phase_counts=[q[1] for q in Z],adjoint_adds=rank-Z[2][2],seconds=time.monotonic()-t0,scope='independent live tape exact Q expansion against every factor of already independently Brent-verified archive')
    p.with_name(p.name.removesuffix('.json.gz')+'-audit.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(sys.argv[1])
