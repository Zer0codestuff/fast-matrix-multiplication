#!/usr/bin/env python3
'''Representatives of all nonzero AB dyads under exact slice-preserving similarities.''' 
import json,sys
from residual_structure import mat_trans,mix
from find_rank3_completion import system,solve
from residual_complete_offblock_lifts import D

def main(light,n='4x4x4_48_201'):
    G=json.loads((D/(n+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']
    def dual(U):return mat_trans([solve(system(U),1<<j) for j in range(8)])
    S=[g['induced'][0] for g in G if mix(dual(g['induced'][2]),light)==light]
    assert len(S)=={4:48,7:4}[light]
    T=[([0]+[mix(A,x) for x in range(1,256)],[0]+[mix(dual(A),x) for x in range(1,256)]) for A in S]
    seen=set();reps=[]
    for a in range(1,256):
        for b in range(1,256):
            x=(a<<8)|b
            if x in seen:continue
            v={(A[a]<<8)|B[b] for A,B in T}; assert x in v and not (v&seen)
            seen|=v;reps.append(x)
    assert len(seen)==65025
    print(light,len(reps),*reps)
if __name__=='__main__':main(int(sys.argv[1]),*sys.argv[2:])
