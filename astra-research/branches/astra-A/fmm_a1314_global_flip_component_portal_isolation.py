"""Global flip-only isolation from exact fixed packet marginals; verify all pairs."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import fmm_a1237_portal_native_shears as m
from fmm_a1302_native_germ_packet_direct_sum_pilot import blocks,pick,capacities
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1296_global_ray_circuit_rankone_transfer import intersect
def main():
    S=m.evaluation(m.A['base']);L,_=m.labels(S)
    P=blocks(L,set(range(48)));H=[]
    C=co.Counter()
    for h in range(3):
        W=[pick([S[i][h]for i in I])for I in P];cert=[]
        for i,j in it.combinations(range(len(P)),2):
            A,B=W[i],W[j]
            X=intersect(A,B)
            if X:
                print('cross',h,P[i],P[j],X,flush=True)
                C['cross']+=1
                cert.append([i,j,[sorted((k,str(v))for k,v in V.items())for V in X]])
            else:C['zero']+=1
        H.append(dict(h=h,cross=cert))
    print('packets',len(P),'pair counts',dict(C),flush=True)
    F=json.loads(Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').read_text())
    V=next(Z for Z in F if Z['mode']=='zero'and Z['face_count']==64)
    assert list(map(tuple,V['partition']))==P
    assert all(len(I)==T['rank_lower']for I,T in V['packets'])
    assert all(len(T['grids'])==len(T['certificate']['pivots'])for T in V['grids'])
    m.brent(S)
    with Path('FMM-A1314-global-portal-flip-isolation-result.json').open('x')as file:
        json.dump(dict(partition=P,counts=C,certificate=H),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
