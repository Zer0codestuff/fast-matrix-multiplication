"""Exact binary necessary test for the fixed-W 55D rational affine slice."""
from pathlib import Path
import json
from itertools import product
from binary312_trade_census import bits
A=Path('../astra-A')
def pack(v):
    return int.from_bytes(bytes(c&1 for c in v),'little') # one bit per byte, linear bitset encoding
def saturate(G):
    history=[]
    while True:
        K={}
        for i,v in enumerate(G):
            w=pack(v);g=1<<i
            while w:
                h=w.bit_length()-1
                q=K.get(h)
                if q is None:K[h]=(w,g);break
                w^=q[0];g^=q[1]
            else:
                I=list(bits(g))
                assert max(I)==i
                W=[sum(G[j][k]for j in I)for k in range(len(G[0]))]
                assert all(x%2==0 for x in W)
                G[i]=[x//2 for x in W]
                history.append(I)
                break
        else:return G,history
        if len(history)>500:raise RuntimeError('saturation loop')

def affine(t,participants,axes):
    m=len(axes[0]);f=[]
    for ax,S in participants:
        for i in range(len(t[ax][0])):
            p=0;rhs=0
            for j in S:
                rhs^=t[ax][j][i]&1
                p^=axes[ax][j][i]
            f.append((p,rhs))
    K={};P=0
    for i,(p,r) in enumerate(f):
        proof=1<<i
        while p:
            h=p.bit_length()-1
            q=K.get(h)
            if q is None:K[h]=(p,r,proof);break
            p^=q[0];r^=q[1];proof^=q[2]
        else:
            if r:
                check=0;rhs=0
                for j in bits(proof):
                    p,r=f[j];check^=p;rhs^=r
                assert not check and rhs
                return dict(feasible=False,inconsistent_rows=list(bits(proof)),rank_so_far=len(K),num_rows=len(f))
    z=0
    for i,(p,r,_) in sorted(K.items()):z|=((p&z).bit_count()%2^r)<<i
    assert all((p&z).bit_count()%2==r for p,r in f)
    return dict(feasible=True,particular_hex=hex(z),rank=len(K),num_rows=len(f))
if __name__=='__main__':
    A255=json.loads((A/'FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json').read_bytes())
    G=json.loads((A/'FMM-A254-native313-four-even-fixed-W-tangent.json').read_bytes())['local_fixed_W_orbit_support_generators']
    D=[49,63];total=38*sum(D);flat=[]
    for W in G:
        U=[0]*total
        for i,x in W:U[i]=x
        flat.append(U)
    flat,history=saturate(flat)
    offsets=[0,38*49]
    bitsG=[]
    for h in range(2):
        bitsG.append([[0 if j<275 else sum((x[offsets[h]+(j-275)*D[h]+i]&1)<<g for g,x in enumerate(flat))for i in range(D[h])]for j in range(313)])
    O=[]
    for r in json.loads(Path('binary312_A255_nine_template_contacts_result.json').read_bytes())['compatible']:
        J=r['five_same_U']
        P=[(0,[J[0],j])for j in J[1:]]
        P += [(1,list(bits(int(m,16)))) for m in r['required_B_kernel_masks']]
        X=affine([A255[k]for k in 'uv'],P,bitsG)
        p0=q0=X
        xu=affine([A255[k]for k in 'uv'],P[:4],bitsG)
        xv=affine([A255[k]for k in 'uv'],P[4:],bitsG)
        if X['feasible']:print('SAT',r['slots'],r['five_same_U'],r['five_B_rank2'],X,flush=True)
        O.append(dict(contact=r,combined=X,five_U_only=xu,five_V_only=xv))
    print('saturation enlargements',len(history),'total',len(O),'U',sum(q['five_U_only']['feasible']for q in O),'V',sum(q['five_V_only']['feasible']for q in O),'combined',sum(q['combined']['feasible']for q in O),flush=True)
    Path('binary312_A255_nine_template_affine_mod2_result.json').write_text(json.dumps(dict(saturation=history,linear_tests=O),indent=2))
