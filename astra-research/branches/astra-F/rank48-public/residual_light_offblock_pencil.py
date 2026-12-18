#!/usr/bin/env python3
"""Project along rank4 idempotents of a light slice; a full-rank octad cannot touch the cross blocks."""
from residual_blockdiag_octad_screen import *
def main(n):
    D0=json.loads((D/(n+'_residual_8cube.json')).read_text());Q=[x%2 for x in D0['residual']]
    S=slices(Q,2); O=[]
    for light in (4,7):
        M=json.loads((D/(n+'_idempotent_light_'+str(light)+'.json')).read_text())
        I=inv(choose_comb(S,light))
        W=[prod(v,I) for v in S]
        for row in M['idempotent_subspaces']:
            if row['dimension']!=2:continue
            K=row['eigenspaces'];C=[]
            for U in K:
                B=[]
                for x in U:
                    if rank(B+[x])>len(B):B.append(x)
                assert len(B)==4;C.extend(B)
            Z=[conjugate(x,C) for x in W]
            T=[sum((x&240)<<(4*i-4) if i else (x&240)>>4 for i,x in enumerate(v[:4])) | (sum((x&15)<<(4*i) for i,x in enumerate(v[4:]))<<16) for v in Z]
            assert all(x<1<<32 for x in T)
            F0=[p for p,a in system(T).values()]
            O.append({'light':light,'idempotent':next(x for x in row['masks'] if x not in (0,light)),'offblock_dim':len(F0),'offblock_basis':F0})
    print('offblock projected slice span dimensions',Counter((a['light'],a['offblock_dim']) for a in O),flush=True)
    (D/(n+'_idempotent_offblock_pencils.json')).write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
