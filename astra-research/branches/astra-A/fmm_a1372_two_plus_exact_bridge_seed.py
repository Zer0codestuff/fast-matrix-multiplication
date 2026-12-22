"""Export real first cross flips for the minimal four-singleton global-envelope starts."""
import json,gzip,itertools as it
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1371_realize_connected_contact_cascade import plus,flip
def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);O=[next(j for j,X in enumerate(P)if i in X['I'])for i in range(153)]
 A=json.loads(Path('FMM-A1370-smallest-exact-global-two-plus-envelope-result.json').read_text())['global_envelopes']
 F=[]
 for z in A:
    I=[i for X in z['slots']for i in X]
    assert len(I)==4
    for h in range(3):
        _,ks=dependencies([S[i][h]for i in I])
        for e in ks:
            if len(e)!=4:continue
            for b in range(1,4):
                z0=[0,b];z1=[i for i in range(1,4)if i!=b]
                u=plus(S[I[z0[0]]],S[I[z0[1]]],h,e[z0[0]],-e[z0[1]])
                v=plus(S[I[z1[0]]],S[I[z1[1]]],h,-e[z1[0]],e[z1[1]])
                U,V=flip(u[0],v[0],h)
                C=[U,*u[1:],V,*v[1:]]
                K=[i for i in range(153)if i not in I]
                S0=[*(S[i]for i in K),*C]
                assert len(S0)==155 and m.brent(S0)==36**3
                F.append(dict(origin=I,plus_axis=h,partition=[[I[j]for j in t]for t in [z0,z1]],relation={I[j]:str(v)for j,v in e.items()},
                              active=[[[[i,str(z)]for i,z in o.items()]for o in V]for V in C]))
 print('full first-bridge certificates',len(F),flush=True)
 with Path('FMM-A1372-two-plus-exact-first-bridge-seeds-result.json').open('x')as file:json.dump(F,file);file.write('\n')
if __name__=='__main__':main()
