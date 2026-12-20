"""Rebuild literal multi-star macro-price benchmark over Q."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from hashlib import sha256
import bz2,json,re,numpy as np
from compare_Cstar_opposite_multistar_macro import plan,L
import materialize_B_E35_76_nested_public_leaves as B
from materialize_E35_Cstar_cap96_nested import incomp,outer_cost,stencil
from replay_Cstar_opposite_d16_macro_split import incomp_actual
from E35_odd_triangle_star_potential_materialize import verify
from verify_even_star_large_ordinary import run as verify_many

def lille():
    path=Path('16x16x30_LRP-B-OPPOSITE-MULTISTAR-source.mpl.bz2')
    raw=path.read_bytes();s=bz2.decompress(raw).decode().split('LRP:=',1)[1]
    matches=list(re.finditer(r'Matrix\((\d+),\s*(\d+),\s*\[\[',s));assert len(matches)==3
    T=[]
    for i,x in enumerate(matches):
        a,b=map(int,x.groups());e=s.index(']])',x.end())
        h=s[x.end():e].replace('[','').replace(']','')
        den=48
        def exact(z):
            p,_,q=z.partition('/');q=int(q) if q else 1
            assert den%q==0
            return int(p)*(den//q)
        U=np.fromiter(map(exact,h.split(',')),dtype=np.int64,count=a*b).reshape(a,b)
        assert np.min(U)>=-97*den and np.max(U)<=97*den
        T.append(U)
    S=(16,16,30);T[2]=T[2].T;r=4325
    rr=np.random.default_rng(180612);Y=[tuple(rr.integers(-9,10,size=n)for n in S)for i in range(2)]
    trials=[tuple(rr.integers(-4,5,size=(S[k],S[(k+1)%3]),dtype=np.int64)for k in range(3))for j in range(3)]
    use=[]
    for I in product((False,True),repeat=3):
        U=[W.reshape(r,S[(k+1)%3],S[k]).transpose(0,2,1).reshape(r,-1)if I[k]else W for k,W in enumerate(T)]
        if all(int(np.sum((U[0]@A.ravel())*(U[1]@B0.ravel())*(U[2]@C.ravel())))==den**3*int(np.trace(A@B0@C))for A,B0,C in trials):use.append((I,U))
    assert use and all(all(np.array_equal(W,Q)for W,Q in zip(use[0][1],U,strict=True))for I,U in use)
    from replay_E35_Cstar_nonlocal_bulk_physical import term
    I,U=use[0]
    V=[term([{int(i):F(int(Z[j,i]),den) for i in np.flatnonzero(Z[j])}for Z in U])for j in range(r)]
    assert all(V)
    J=B.emit(S,V,'OPPOSITE-MULTISTAR-LILLE-R4325');verify_many([J['archive']])
    J.update(lille_url='https://fmm.univ-lille.fr/16x16x30_LRP.mpl.bz2',source_sha256=sha256(raw).hexdigest(),transposes=I)
    return J

def run():
    A={};sources=[]
    for S,r,f in (((2,4,4),26,'known/section4/2x4x4-r26-perminov_cr92_cn130_ZT_reduced-8dabbe0.json'),((2,4,5),32,'known/section5/2x4x5-r32-alphaevolve-6216e15.json'),((2,5,5),40,'known/section5/2x5x5-r40-perminov_ZT-8aea8c8.json')):
        T=B.orient(B.cat(f),S);J=B.emit(*T,'OPPOSITE-MULTISTAR-R'+str(r));assert J['rank']==r
        verify_many([J['archive']]);A[S]=r,J['archive'];sources.append(J)
    for S,r,axis in (((8,16,17),1344,2),((8,17,20),1664,1)):
        T,f=stencil(21,(0,0,0));T=B.permute(T,(0,2,1)) if axis==1 else T
        choices=[]
        for i in range(4):
            W=[[n//4]*4 for n in S];W[axis][i]+=1
            q=outer_cost(*T,W,A)
            if q and q[0]==r:choices.append(W)
        assert choices,(S,r,f)
        J=incomp_actual(*T,choices[0],A,r,'OPPOSITE-MULTISTAR-R'+str(r));assert J and J['rank']<=r
        A[S]=J['rank'],J['archive'];sources.append(J)
    J=lille();A[16,16,30]=J['rank'],J['archive'];sources.append(J)
    p=Path('17x24x33_m7302_Q_B-C-lower76-CSTAR-CAP96-OPPOSITE-d16-MACRO-R7302.txt.gz');assert p.is_file();A[17,24,33]=7302,str(p)
    d,m,s=16,8,3;S=(32,33,33);r,V=plan(d,m,s);assert r==14635
    W=((range(0,m),range(m,2*m),range(2*m,S[0])),(range(0,2*m-s),range(2*m-s,2*m),range(2*m,S[1])),(range(0,2*m),range(2*m,S[2])))
    M=[{i*S[1]+j for i in W[0][0]for j in W[1][0]},{i*S[2]+j for i in W[1][1]for j in W[2][0]},{i*S[0]+j for i in W[2][0]for j in W[0][1]}]
    P='32x33x33_m13977_Q_B-E35-OPPOSITE-MULTISTAR-NONLOCAL-m8-a1-s3-certificate.json';K=json.loads(Path(P).read_bytes());assert K['masks']==list(map(sorted,M))
    out=[];parts=[]
    for Q,H,b0 in V:
        X=[tuple(i for h in T for i in W[k][h])for k,T in enumerate(Q)]
        a=tuple(sorted(H));u,p=A[a];_,U=B.orient(B.raw(p),H);assert len(U)==u<=b0
        for w,Z in U:
            R=[]
            for j,T in enumerate(Z):
                k=(j+1)%3;I=tuple(sorted((X[j][i//H[k]]*S[k]+X[k][i%H[k]],c)for i,c in T));assert not any(i in M[j]for i,c in I);R.append(I)
            out.append((w,tuple(R)))
        parts.append(dict(shape=H,rank=u,macro_category=Q,archive=p))
    assert len(out)<=r
    stem=f'32x33x33_m{len(out)}_Q_B-E35-OPPOSITE-MULTISTAR-EXACT-MACRO-SPLIT'
    D=verify(S,out,stem,M)
    J=dict(shape=S,rank=len(out),nominal=r,parts=parts,source_leaves=sources,contender=P,physical=D,masks=[sorted(Q)for Q in M],scope='exact same physical masks, cheapest macro split given pinned prices replayed; not unrestricted masked optimality')
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2,default=str)+'\n');print({k:v for k,v in J.items()if k not in ('source_leaves','masks')},flush=True)
if __name__=='__main__':run()
