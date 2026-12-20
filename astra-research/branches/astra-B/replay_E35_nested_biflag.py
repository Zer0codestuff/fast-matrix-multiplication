"""All ordered angles containing a protected vertex, exact physical even replay."""
from itertools import product, permutations, combinations
from pathlib import Path
from fractions import Fraction as F
import json
from replay_E35_opposite_biflag_overlap import raw_even, lin, term, compressed, verify, update_edge

def crossprice(l,p):return min(l*(l-1)+2*l*bool(p),3*l+1+2*bool(p))

def residual(V,W,Y,U,I,bad,crown11=False):
    J=json.loads(Path('B-E35-OPPOSITE-BIFLAG-MIXED-VWW-EXACT-v3.json').read_bytes())['coefficients'][2]
    def G(x,i,j,ch=False):return lin(*[(F(v),Y[(2 if ch else 1)*int(k),i,j])for k,v in x.items()])
    updates={};lost=[];reb=[]
    # Only the unprotected final block can have nonzero old receiver pairs.
    # All earlier contributions to protected cross arcs become pure moments.
    for i,j in permutations(W,2):
        for a,X0,X1,g,out,inc,same in J:
            b,c=(a+1)%3,(a+2)%3
            U0,V0=G(X0,i,j),G(X1,i,j)
            W0=lin(*[(1,G(out,j,k,True))for k in V],*[(1,G(inc,k,i))for k in V],(len(V),G(same,i,j)))
            if not (U0 and V0 and W0):continue
            R0=('edge',(i,j),g)
            if R0 in I:
                z=I[R0];assert z not in updates and z not in bad;updates[z]=update_edge(U[z],(a,b),U0,V0,W0)
            else:
                Z=[{}, {}, {}];Z[a],Z[b],Z[c]=U0,V0,W0
                T=term(Z)
                if T:reb.append(T)
                if g is not None:lost.append(R0)
    CROWN=json.loads(Path('B-E35-CROWN-3-WEIGHTED-11-EXACT.json').read_bytes())['chosen']if crown11 else {}
    rank_by_vertex=[]
    for h,i in enumerate(V):
        H=V[h+1:]+W;p=h;l=len(H);q0=len(reb)
        if not l:continue
        A={j:lin((1,Y[0,i,j]),(1,Y[1,i,j]))for j in H}
        B={j:lin((1,Y[0,j,i]),(1,Y[2,j,i]))for j in H}
        for j in H:
            # The fixed WW dyads from all earlier rounds vanish,
            # and their rank-one same-arc remainder is the raw D or P.
            assert A[j]==lin((1,Y[0,i,j]),(-1,Y[3,i,j]))
            assert B[j]==lin((1,Y[0,j,i]),(-1,Y[3,j,i]))
        def add(P,c=1):
            t=term([P]*3,c)
            if t:reb.append(t)
        if l==3 and str(p) in CROWN:
            Q=(*A.values(),*B.values())
            for w,X in CROWN[str(p)]['terms']:add(lin(*[(F(c),P)for c,P in zip(X,Q,strict=True)]),F(w))
        elif l*(l-1)+2*l*bool(p) <= 3*l+1+2*bool(p):
            for j,k in permutations(H,2):add(lin((1,A[j]),(1,B[k])))
            if p:
                for P in (*A.values(),*B.values()):add(P,p)
        else:
            assert l+p==len(V)+len(W)-1;lam=l+p
            a=lin(*[(1,P)for P in A.values()]);b=lin(*[(1,P)for P in B.values()])
            for j in H:
                add(lin((1,A[j]),(F(1,lam),b)),lam)
                add(lin((1,B[j]),(F(1,lam),a)),lam)
                add(lin((1,A[j]),(1,B[j])),-1)
            add(lin((1,a),(1,b)),-F(1,lam))
            if p:
                add(a,F(p,lam*lam));add(b,F(p,lam*lam))
        assert len(reb)-q0<=crossprice(l,p)
        rank_by_vertex.append((i,l,p,len(reb)-q0))
    return updates,reb,lost,rank_by_vertex

def run(d,m,l,adapt=1,guard_full=0,skip=0,crown11=0):
    S,V,W,M,U,I,Y=raw_even(d,m,l,guard_full=bool(guard_full),adapt=adapt,nested=True)
    Z=V+W;V0=set(V);bad=set();old_faces=[];face_ct=0
    for A in combinations(Z,3):
        if not (set(A)&V0):continue
        for C0 in (A,A[::-1]):
            T=[('cube',C0,b)for b in (0,1)]+[('tri',C0[k:]+C0[:k],b)for k,b in product(range(3),(0,1))]
            X=[I[t]for t in T if t in I];assert not set(X)&bad
            bad.update(X);R,_=compressed([U[x]for x in X]);old_faces.extend(R);face_ct+=1
    control,c0=compressed([X for i,X in enumerate(U)if i not in bad]+old_faces)
    p='x'.join(map(str,S));s=f'-m{m}-l{l}'+('-adapt'if adapt else '')+('-fullguard'if guard_full else '')+('-crown11'if crown11 else '')
    oldstem=p+f'_m{len(control)}_Q_B-E35-NESTED-BIFLAG-LOCAL'+s
    updates,reb,lost,rank_by_vertex=residual(V,W,Y,U,I,bad,crown11)
    assert all(t not in updates for t in bad)
    X=[updates.get(i,R)for i,R in enumerate(U)if i not in bad];X=[R for R in X if R]
    P0,c1=compressed(X+reb)
    checked=0
    # Uniform ordinary stock charge, using three dead prototypes in each
    # of two oriented packets, no overlap with eligible raw recipients.
    for h,i in enumerate(V):
        for j in V[h+1:]+W:
            for J,K,slots in ((i,j,(0,1,2,6,7,8,9,10,11)),(j,i,(0,1,2,3,4,5,6,7,8))):
                assert all(('edge',(J,K),q)not in I for q in slots),(i,j,J,K)
                checked+=9
    n=m+l
    assert face_ct==2*(len(list(combinations(range(n),3)))-len(list(combinations(range(l),3))))
    assert checked==9*(m*(m-1)+2*m*l)
    stem=p+f'_m{len(P0)}_Q_B-E35-NESTED-BIFLAG-NONLOCAL'+s
    D=dict(shape=S,protected=V,free=W,mask_counts=list(map(len,M)),masks=[sorted(Q)for Q in M],native_rank=len(U),cut_angles=len(bad),face_count=face_ct,local_tail=len(old_faces),before_compression=len(X)+len(reb),old_rank=len(control),new_rank=len(P0),both_compressions=[c0,c1],rebates=len(reb),charged_stock=checked,updated_receivers=len(updates),recipient_unavailable=lost,rank_by_vertex=rank_by_vertex,scope='same literal cyclic masks, strongest completed common-leg local face baseline plus same global compressor; no unmasked frontier claim')
    print({k:v for k,v in D.items()if k not in ('recipient_unavailable','masks')},flush=True)
    if not skip:
        D.update(physical=verify(S,P0,stem,M),baseline=verify(S,control,oldstem,M))
        Path(stem+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n')
    return D

if __name__=='__main__':run(*map(int,__import__('sys').argv[1:]))
