"""Universal cross-packet marginal contact screen on the full finite native faces."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,gzip
import fmm_a1237_portal_native_shears as m
from fmm_a1302_native_germ_packet_direct_sum_pilot import blocks
from fmm_a1304_all_finite_native_faces_packet_certificate import restrict
import fmm_a1263_exact_tuple_portal_pivots as p
def elim(L,mode):
    A={i:p.normalize(V,mode)[0]for i,V in L.items()};R=[]
    while A:
        D=co.defaultdict(set)
        for j,C in A.items():
            for i in C:D[i].add(j)
        opt=None;k0=None
        for j,C in A.items():
            n=len(C)
            for i,u in C.items():
                dr=len(D[i]);key=((n-1)*(dr-1),len(u),n,i,j)
                if (k0 is None or key<k0)and p.unit(u,mode):k0=key;opt=i,j,u
        if not opt:break
        i,j,u=opt;V=A.pop(j)
        for k in D[i]-{j}:
            Z=A[k];w=Z[i]
            U={l:P for l in Z.keys()|V.keys() if l!=i if (P:=p.sub(p.mul(u,Z.get(l,{})),p.mul(w,V.get(l,{}))))}
            A[k]=p.normalize(U,mode)[0]
        R.append([i,j])
    return R,A
def main():
    H=json.loads(Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').read_text())
    S=m.evaluation(m.A['base']);L,_=m.labels(S)
    P0={i:q for q,B in enumerate(blocks(L,set(range(48))))for i in B}
    out=[]
    for T in H:
        mode,d,P=T['mode'],T['disabled'],T['partition']
        F=restrict(p.local({'zero':0,'one':1,'ord':None}[mode]),d)
        lookup={tuple(I):Z for I,Z in T['packets']}
        C=co.Counter();fail=[];success=[]
        for h in range(3):
            W=[(I if len(I)==1 else lookup[tuple(I)]['cols'][h])for I in P]
            for i,j in it.combinations(range(len(P)),2):
                I,J=P[i],P[j]
                if P0[I[0]]==P0[J[0]]:continue
                if len(I)==len(J)==1:continue # checked separately in A1265/68, no cross-coarse edge
                Z={k:F[k][h]for k in W[i]+W[j]}
                K,D=elim(Z,mode)
                C[('ok' if not D else 'not_excluded',h)]+=1
                if D:
                    fail.append(dict(h=h,I=I,J=J,bases=[W[i],W[j]],pivots=K,
                         residual=[[j,[[i,[[e,str(v)]for e,v in sorted(Z.items())]]for i,Z in V.items()]]for j,V in D.items()]))
                else:success.append([h,i,j,K])
        print(mode,T['face_count'],dict(C),'sample unresolved',[(X['h'],X['I'],X['J'])for X in fail[:12]],flush=True)
        out.append(dict(mode=mode,disabled=d,partition=P,face_count=T['face_count'],
                        success=success,unresolved=fail,counts=[[list(k),v]for k,v in sorted(C.items())]))
    with gzip.open('FMM-A1313-symbolic-cross-packet-marginal-contacts-result.json.gz','xt')as file:
        json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
