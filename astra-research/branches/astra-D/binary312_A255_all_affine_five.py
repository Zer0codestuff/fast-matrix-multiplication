"""Enumerate all simultaneously common U/V five-groups in the 55D integral-affine envelope."""
from binary312_A255_nine_template_affine_mod2 import *
from binary312_trade_census import *
from collections import Counter

def axes():
    M=json.loads((A/'FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json').read_bytes())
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
    return M,bitsG,history

def run(opt):
    T,G,H=axes();M=[T[k]for k in 'uv'];R=[]
    for h in range(2):
        L=[0]*313
        S=set()
        for i,j in combinations(range(313),2):
            ok=True
            for x,y,z,w in zip(M[h][i],M[h][j],G[h][i],G[h][j]):
                if ((x^y)&1)and z==w:ok=False;break
            if not ok:continue
            if not affine(M,[(h,[i,j])],G)['feasible']:continue
            L[i]|=1<<j;L[j]|=1<<i
        n=sum(x.bit_count()for x in L)//2
        print('axis',h,'edges',n,flush=True)
        cand=0;good=[]
        def rec(Q,S):
            nonlocal cand
            if len(Q)==5:
                cand+=1
                K=affine(M,[(h,[Q[0],j])for j in Q[1:]],G)
                if K['feasible']:good.append(dict(slots=Q,linear=K))
                return
            while S:
                z=(S&-S).bit_length()-1;S^=1<<z
                if S.bit_count()<4-len(Q):break
                rec(Q+[z],S&L[z])
        for i in range(313):rec([i],L[i]&~((1<<(i+1))-1))
        print('axis',h,'K5',cand,'joint',len(good),flush=True)
        R.append(dict(axis=h,edges=n,k5=cand,joint=good))
    opt.output.write_text(json.dumps(dict(results=R,saturation=H),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);run(P.parse_args())
