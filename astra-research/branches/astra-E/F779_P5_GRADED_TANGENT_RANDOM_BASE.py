#!/usr/bin/env python3
"""New polar base from exact graded pair kernel; vary one leg, then lift row3 tangent."""
import F778_P5_TANGENT_CLUSTER_GRADED_REPAIR as C
from random import Random
import json,sys
def randcomb(K,r):
 D={}
 for w in K:C.add(D,w,r.randrange(C.p))
 return D
if __name__=='__main__':
    r=Random(5659)
    i=C.mid[0];rr=C.P0[i]
    cols=[{j:z for j,(b,c) in enumerate(rr) if (z:=C.get(B,b)*C.get(D,c)%C.p)} for A,B,D in C.X]
    _,K=C.basis(cols,len(rr));p=C.p
    trials=int(sys.argv[1]);sols=0;cnt=0;best=6;bestbase=None
    for _ in range(trials):
        for j in range(len(C.X)): C.X[j][0]={}
        for i in C.mid:
            A=randcomb(K,r)
            for j,u in A.items():C.X[j][0][i]=u
        seed,ker,keys=C.scen(set(),1)
        if seed is None:continue
        sols+=1
        for mode in range(10):
            D=seed.copy()
            if mode:C.add(D,randcomb(ker,r),1)
            q,Z=C.fit(D,keys);cnt+=1
            if q<best:
                best=q;bestbase=[t[0].copy() for t in C.X]
            if Z:
                print(json.dumps(dict(trials=_,base_solved=sols,checked=cnt,terms=len(Z),tape=[[[i,e,v]for (i,e),v in f.items()]for t in Z for f in t])))
                sys.exit(0)
    print(json.dumps(dict(trials=trials,base_solved=sols,checked=cnt,best=best,bestbase=bestbase,terms=None)))
