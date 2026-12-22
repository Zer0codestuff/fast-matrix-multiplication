#!/usr/bin/env python3
"""Same two-stage exact CSE compiler for the two pinned square-24 tapes."""
from square import *
from literal_layers import kronecker_maps
from itertools import product
import random
sys.path.insert(0,str(H.parent/'integral720-schedule'))
from linear import Tape,cse,multiply_tapes,reverse,validate,transpose_rows,best_linear
from freeze import orientation,executable,actual_output
from importlib.util import spec_from_file_location,module_from_spec
sp=spec_from_file_location('independent_rectangular_linear',H.parent/'integral720-schedule'/'replay.py')
rl=module_from_spec(sp);sp.loader.exec_module(rl)
symbolic,run_linear,add4,sub4,mul4=rl.symbolic,rl.run_linear,rl.add4,rl.sub4,rl.mul4

def sparse(M):
    return [{i:int(c)for i,c in enumerate(v)if c}for v in M]
def rep(T,m):
    k=T['inputs'];A=Tape(m*k)
    y=[]
    for h in range(m):
        z=[0]+[h*k+j+1 for j in range(k)]
        def v(w):return z[abs(w)] if w>=0 else -z[-w]
        for u,w in T['gates']:z.append(A.add(v(u),v(w)))
        y.extend(v(w)for w in T['outputs'])
    return A.prune(y)

def exact_signed(A,P):
    T=[];info=[]
    for a,items in enumerate(P):
        N,l=A[a][0].size,len(items)
        B=np.concatenate([W for W,Q in items])
        k=items[0][0].shape[0]
        Q=items[0][1]
        assert all(np.array_equal(Q,P)for W,P in items)
        target=sparse(A[a].reshape(len(A[a]),N))
        outer=sparse(B);search=[(1,2,1),(2,2,2)]
        pr,p=best_linear(outer,N,search)
        leaf,q=best_linear(sparse(Q),k,search)
        local=rep(leaf,l)
        v=multiply_tapes(pr,local)
        validate(v,target)
        T.append(reverse(v)if a==2 else v)
        info.append(dict(outer_gates=len(pr['gates']),per_leaf_gates=len(leaf['gates']),orientation_outer=p,orientation_leaf=q))
        print('stage',len(A[0]),a,len(T[-1]['gates']),info[-1],flush=True)
    return T,info

def freeze(A,T,info):
    Q=actual_output(T[2],[1 if a*b>0 else -1 for a,b in zip(T[0]['outputs'],T[1]['outputs'],strict=True)])
    gamma,extras=orientation(Q,tries=3)
    W=[executable(dict(t,outputs=list(map(abs,t['outputs']))))for t in T[:2]]+[executable(Q,gamma)]
    F,G,H=(symbolic(t)for t in W)
    HH=transpose_rows(H,len(F))
    def sign(x,y):
        if x==y:return 1
        assert x=={k:-c for k,c in y.items()};return -1
    U,V,S=[sparse(Z.reshape(len(Z),-1))for Z in A]
    for u,v,w,a,b,c in zip(F,G,HH,U,V,S,strict=True):assert sign(u,a)*sign(v,b)*sign(w,c)==1
    rng=random.Random(23064)
    zer=(0,0,0,0)
    for k in range(4):
        A,B=([tuple(rng.randint(-6,6)for i in range(4))for j in range(576)]for x in range(2))
        u=run_linear(W[0],A,zer,add4,sub4);v=run_linear(W[1],B,zer,add4,sub4)
        w=run_linear(W[2],[mul4(a,b)for a,b in zip(u,v,strict=True)],zer,add4,sub4)
        for i,j in product(range(24),repeat=2):
            c=zer
            for k in range(24):c=add4(c,mul4(A[24*i+k],B[24*k+j]))
            assert c==w[24*i+j]
    r=len(F)
    q0=[len(t['gates'])for t in W];counts=dict(products=r,add_sub_by_stage=q0,total_add_sub=sum(q0),physical_extra_sign_ops=extras,
     all_terms_redistributed_sign_verified=r,M2Z_dense_fixtures=4,compiler=info)
    P0=Path(__file__).resolve().parent
    q=P0/f'square24-executable-{r}.json.gz'
    obj=dict(info=counts,stages=dict(A=W[0],B=W[1],out=W[2]))
    q.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0))
    counts.update(file=q.name,sha256=sh(q));print(counts,flush=True)
    return counts

def main():
    job=int(sys.argv[1])if len(sys.argv)>1 else 0
    data=load();Q,_=source(6,data)
    if job in (0,7344):
       A,P=expanded((6,6,6),Q,with_maps=True);q=freeze(A,*exact_signed(A,P));p=Path(__file__).resolve().parent/'square24-compiled-7344.json';p.write_text(json.dumps(q,indent=2)+'\n')
    if job in (0,7476):
       Z,_=source(2,data);B,_=source(12,data);A=kron(Z,B);P=kronecker_maps(Z,B)
       q=freeze(A,*exact_signed(A,P));p=Path(__file__).resolve().parent/'square24-compiled-7476.json';p.write_text(json.dumps(q,indent=2)+'\n')
if __name__=='__main__':main()
