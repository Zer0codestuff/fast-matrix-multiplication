#!/usr/bin/env python3
"""Same exact sparse CSE arithmetic comparison; scalar product counts are unchanged."""
from pathlib import Path
import gzip,json,hashlib,sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral720-schedule'))
from linear import cse,reverse,validate,transpose_rows
from freeze import orientation,executable,actual_output
from replay import symbolic,run_linear,add4,sub4,mul4
import random,itertools
def exe(p):
    z=json.loads(gzip.decompress(p.read_bytes()));n=z.get('n')or z['shape'][0];w=n*n;r=len(z['factors'])
    A=[list(map(dict,t))for t in zip(*z['factors'],strict=True)]
    src=[];info=[]
    for a,M in enumerate(A):
        C=[]
        for mode,normal in [(1,1),(2,2)]:
            v=cse(M,w,mode,2,normalize=normal)
            if a==2:v=reverse(v)
            C.append((len(v['gates']),mode,normal,v))
        k,mode,normal,T=min(C,key=lambda t:t[:3])
        validate(T,M if a<2 else transpose_rows(M,w))
        src.append(T);info.append([mode,normal]); print(n,r,a,k,flush=True)
    T=actual_output(src[2],[1 if u*v>0 else -1 for u,v in zip(src[0]['outputs'],src[1]['outputs'],strict=True)])
    g,e=orientation(T,tries=3)
    X=[executable(dict(t,outputs=list(map(abs,t['outputs']))))for t in src[:2]]+[executable(T,g)]
    def sgn(a,b):
        if a==b:return 1
        assert a=={i:-v for i,v in b.items()};return -1
    Y=[symbolic(t)for t in X]
    Y[2]=transpose_rows(Y[2],r)
    for U,V in zip(zip(*A,strict=True),zip(*Y,strict=True),strict=True):assert sgn(U[0],V[0])*sgn(U[1],V[1])*sgn(U[2],V[2])==1
    zero=(0,0,0,0);rng=random.Random(236433)
    for c in range(3):
        F,G=([tuple(rng.randint(-6,6)for i in range(4))for j in range(w)]for u in range(2))
        u=run_linear(X[0],F,zero,add4,sub4);v=run_linear(X[1],G,zero,add4,sub4)
        w0=run_linear(X[2],[mul4(a,b)for a,b in zip(u,v,strict=True)],zero,add4,sub4)
        for i,j in itertools.product(range(n),repeat=2):
            c=zero
            for k in range(n):c=add4(c,mul4(F[n*i+k],G[n*k+j]))
            assert c==w0[n*i+j]
    ops=[len(x['gates'])for x in X]
    row=dict(size=n,products=r,add_sub_by_stage=ops,add_sub_total=sum(ops),extra_sign_ops=e,
             exact_products_matched_up_to_redistribution=r,noncommutative_M2Z_dense_fixtures=3,shared_pair_settings=info,
             source=p.name,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest())
    f=H/f'executable-{n}-m{r}.json.gz'
    obj=dict(info=row,stages=dict(A=X[0],B=X[1],out=X[2]))
    f.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0))
    row.update(executable=f.name,executable_sha256=hashlib.sha256(f.read_bytes()).hexdigest())
    print(row,flush=True)
    return row
def main():
    out=[]
    for p in sys.argv[1:]:out.append(exe(H/p))
    f=H/('arithmetic-'+('-'.join(str(t['products'])for t in out))+'.json')
    f.write_text(json.dumps(out,indent=2)+'\n');print(f,hashlib.sha256(f.read_bytes()).hexdigest())
if __name__=='__main__':main()
