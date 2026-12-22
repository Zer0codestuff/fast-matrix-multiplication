"""Balanced physical cyclic projections span the full order outside ANY finite native face."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
import fmm_a1263_exact_tuple_portal_pivots as p
from fmm_a1304_all_finite_native_faces_packet_certificate import restrict,solve
def main():
    H=json.loads(Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').read_text())
    out=[]
    for T in H:
        mode,d,P=T['mode'],T['disabled'],T['partition']
        F=restrict(p.local({'zero':0,'one':1,'ord':None}[mode]),d)
        A=[]
        for h in range(3):
            U={}
            for j,B in enumerate(P):
                Q0=co.defaultdict(dict)
                for i in B:
                    S=p.matrixproduct(p.matrixproduct(F[i][h],F[i][(h+1)%3]),F[i][(h+2)%3])
                    for k,L in S.items():p.add(Q0[k],L)
                U[j]={k:L for k,L in Q0.items()if L}
            U[len(P)]={7*i:{p.ZERO:Q(1)}for i in range(6)}
            B0=p.prep;p.prep=lambda *ignore:U
            R=p.run(mode,h,'order');p.prep=B0
            print('packet physical order',mode,T['face_count'],h,len(R['pivots']),flush=True)
            A.append(R)
        out.append(dict(mode=mode,disabled=d,partition=P,face_count=T['face_count'],physical_order=A))
    with Path('FMM-A1309-native-packet-physical-order-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
