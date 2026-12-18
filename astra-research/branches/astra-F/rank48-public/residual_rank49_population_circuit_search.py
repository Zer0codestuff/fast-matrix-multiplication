#!/usr/bin/env python3
"""Optimize shears plus exact addition circuits across certified integer rank17 cells."""
from residual_rank49_sparse_isotopies import *
sys.path.insert(0,str(D.parent))
from integer_addition_circuit import optimize,basis_maps,check
from residual_binary_rank_lift import evaluate as eval_residual
from collections import Counter
import os
def embed(R,P):
    assert eval_residual(P)==R['residual']
    Y=[[[sum(c*d for c,d in zip(r,f)) for r in R['ambient_integer_embeddings'][m]] for m,f in enumerate(row)] for row in P]
    FF=[[[int(x) for x in f] for f in row] for row in R['frozen_tensor_factorization']]
    Z=[None]*49
    for i,t in zip(R['frozen_ids'],FF):Z[i]=t
    for i,t in zip(R['residual_ids']+[48],Y):Z[i]=t
    return np.asarray(Z,dtype=np.int64).reshape(-1,3,4,4)
def greedy(S,moves):
    path=[];best=met(S)
    for i in range(80):
        rec=min(((met(T),a,T) for a in moves if (T:=move(S,*a)) is not None),key=lambda q:q[0])
        if rec[0]>=best:break
        best,a,S=rec;path.append(a)
    return S,path
def anneal(S,moves,n,rng):
    best=S;bp=[];P=[];E=loss(S);bestm=met(S)
    for k in range(n):
        temp=max(.2,5*(1-(k%1100)/1100)**1.6)
        if k%1100==0:S=best;P=bp.copy();E=loss(S)
        a=rng.choice(moves);R=move(S,*a)
        if np.max(np.abs(R))>8:continue
        L=loss(R)
        if L<=E or rng.random()<exp((E-L)/temp):
            S=R;E=L
            if P and P[-1]==(a[0],a[1],a[2],-a[3]):P.pop()
            else:P.append(a)
            if (m:=met(S))<bestm:bestm=m;best=S;bp=P.copy()
    return best,bp
def main(name,n=4500):
    P=json.loads((D/(name+'_residual_rank17_integer_population_verified.json')).read_text())
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())
    K=json.loads((D/(name+'_verified_anchored_integer_rank49_sparse_isotope.json')).read_text())['shears']
    A=[(m,i,j,s) for m in range(3) for i in range(4) for j in range(4) if j!=i for s in (-1,1)]
    rng=Random(2353310);B=[];S0=set()
    for k,src,met0,v,Q in P['cells_with_small_Z_points']:
        T=embed(R,Q)
        if (key:=T.tobytes()) in S0:continue
        S0.add(key)
        U=T
        for a in K:U=move(U,*a)
        V=loss(U)<loss(T)
        O,L=greedy(U if V else T,A)
        B.append((met(O),k,src,O,(K if V else [])+L))
    B.sort(key=lambda x:x[0]);print('unique initial schemes',len(B),'best after local descent',B[0][:3],flush=True)
    U=list(B[16:]);best=None;pop=[]
    for met0,k,src,T,route in B[:16]:
        Z,p=anneal(T,A,n,rng)
        U.append((met(Z),k,src,Z,route+p))
        print('anneal cell',k,'raw',met0,'reduced',met(Z),flush=True)
    U.sort(key=lambda x:x[0])
    path=D/(name+'_integer_rank49_population_best_circuit')
    for metr,k,src,Z,p in U[:32]:
        T=Z.reshape(-1,3,16).tolist();rr=optimize(T,8)
        m=(rr['addin_total'],metr)
        if best is None or m<best:
            best=m;verify(Z)
            for x,y in zip(basis_maps(T),rr['maps']):check(x,y)
            d={'cell_index':k,'from_run':src,'rank':49,'ring':'Z','nonzeros':metr[0],'max_coefficient':metr[1],'ell1':metr[2],
              'factors':T,'shears':p,'verified_circuit':rr}
            path.with_suffix('.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
            with gzip.open(str(path)+'_FMMQ1.txt.gz','wt') as f:
                f.write('FMMQ1 4 4 4 49\n')
                for t in T:f.write(fmmrow([[F(x) for x in v] for v in t],F(1))+'\n')
            print('record cell',k,'additions',rr['additions_by_map'],'total',rr['addin_total'],'score',metr,flush=True)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 4500)
