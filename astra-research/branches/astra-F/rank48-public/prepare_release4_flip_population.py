#!/usr/bin/env python3
from pathlib import Path
import numpy as np
import json,itertools,sys
D=Path(__file__).resolve().parent
def mask(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
def main(n,selector):
    G=json.loads((D/(n+'_anchor_release4_orbit_candidates.json')).read_text())['orbit_reps']
    S=G[selector][0]
    D0=json.loads((D/(n+'_residual_8cube.json')).read_text())
    X=json.loads((D/(n+'_residual_rank17_integer_population_verified.json')).read_text())['cells_with_small_Z_points']
    I=[i for i in D0['frozen_ids'] if i not in S]
    F={i:[mask(f) for f in t] for i,t in zip(D0['frozen_ids'],D0['frozen_tensor_factorization'])}
    done=set()
    for k,data in enumerate(X):
        T=data[4]
        Z=[[mask([sum(Eij*fj for Eij,fj in zip(row,f)) for row in E]) for E,f in zip(D0['ambient_integer_embeddings'],t)] for t in T]
        Z.extend(F[i] for i in S)
        key=tuple(sorted(map(tuple,Z)))
        if key in done:continue
        done.add(key)
        print(len(Z))
        for t in Z:print(*t)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
