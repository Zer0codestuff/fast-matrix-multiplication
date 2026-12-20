"""One physical A×B hole; two eigenvalue cores plus six repeated-arc dyads."""
from itertools import product, permutations, combinations
from pathlib import Path
from fractions import Fraction as F
import gzip,json,sys
from replay_E35_Cstar_nonlocal_bulk_physical import norm
from replay_E35_opposite_biflag_overlap import raw_even, lin, term, compressed, verify, update_edge, load, read, construct, ROOT
def lift_core(m,V,Y,source=None):
    if source is None:
        mod=construct.read_lita(ROOT/'.local/ref/lita.py');I=construct.square(mod,m);source=Path(f'{m}x{m}x{m}_m{I.rank}_Q_B-E35-ONEBLOCK-TRIANGULAR-INNER-LITA.txt.gz')
        if not source.exists():I.write(source)
    with gzip.open(source,'rt')as f:S,r=load(f);U=list(map(read,f));assert S==(m,m,m) and r==len(U)
    def diag(k,h,i,j):return lin((1,Y[0,i,j]),(1,Y[h,i,j]))if i!=j else {}
    E=[]
    for h in (1,2):
        v=[diag(0,h,i,j)for i,j in product(V,repeat=2)]
        for w,L in U:
            X=term([lin(*[(c,v[i])for i,c in W])for W in L],w)
            if X:E.append(X)
    return E,dict(source=str(source),inner_rank=r,projected_core=len(E))

def run(d,m,adapt=1,skip=0,source=None):
    S,V,W,M,U,I,Y=raw_even(d,m,1,adapt=adapt,oneblock=True)
    killed=set();old=[];angles=0
    for A in combinations(V,3):
        for C0 in (A,A[::-1]):
            T=[('cube',C0,b)for b in (0,1)]+[('tri',C0[k:]+C0[:k],b)for k,b in product(range(3),(0,1))]
            X=[I[t]for t in T if t in I];assert not set(X)&killed;killed.update(X);R,_=compressed([U[x]for x in X]);old.extend(R);angles+=1
    control,c0=compressed([X for i,X in enumerate(U)if i not in killed]+old)
    core,C=lift_core(m,V,Y,source)
    K=json.loads(Path('B-E35-ONEBLOCK-TRIANGULAR-BULK-EXACT.json').read_bytes())['coefficients']
    def G(x,i,j):return lin(*[(F(v),Y[int(k),i,j])for k,v in x.items()])
    updates={};lost=[];reb=[];stock_pairs=0
    for i,j in permutations(V,2):
        H=tuple(k for k in V if k not in (i,j))
        for a,X0,X1,g,out,inc,same in K:
            b,c=(a+1)%3,(a+2)%3
            U0,V0=G(X0,i,j),G(X1,i,j)
            W0=lin(*[(1,G(out,j,k))for k in H],*[(1,G(inc,k,i))for k in H],(len(H),G(same,i,j)))
            if not (U0 and V0 and W0):continue
            R0=('edge',(i,j),g)
            if R0 in I:
                z=I[R0];assert z not in updates and z not in killed;updates[z]=update_edge(U[z],(a,b),U0,V0,W0)
            else:
                Z=[{}, {}, {}];Z[a],Z[b],Z[c]=U0,V0,W0
                T=term(Z)
                if T:reb.append(T)
                if g is not None:lost.append(R0)
        for a in range(3):
            L=('edge',(i,j),(0-a)%3);R=('edge',(i,j),6+(8-a)%3);b=(a+1)%3
            if L in I and R in I:
                assert all(norm(U[I[L]][1][j])[0]==norm(U[I[R]][1][j])[0]for j in (a,b)),(i,j,a,L,R)
            stock_pairs+=1
    X=[updates.get(i,R)for i,R in enumerate(U)if i not in killed];X=[R for R in X if R]
    P0,c1=compressed(X+reb+core)
    p='x'.join(map(str,S));s=f'-m{m}'+('-adapt'if adapt else '')
    oldstem=p+f'_m{len(control)}_Q_B-E35-ONEBLOCK-TRIANGULAR-LOCAL'+s
    stem=p+f'_m{len(P0)}_Q_B-E35-ONEBLOCK-TRIANGULAR-NONLOCAL'+s
    J=dict(shape=S,marked=V,mask_counts=list(map(len,M)),masks=[sorted(Q)for Q in M],native_rank=len(U),cut_angles=len(killed),face_count=angles,local_tail=len(old),before_compression=len(X)+len(reb)+len(core),old_rank=len(control),new_rank=len(P0),both_compressions=[c0,c1],rebates=len(reb),updated_receivers=len(updates),fused_stock_pairs=stock_pairs,recipient_unavailable=lost,core=C,scope='same identical one-block triangular mask per phase; exact local per-face then global compression comparator; no unmasked frontier claim')
    print({k:v for k,v in J.items()if k not in ('recipient_unavailable','masks')},flush=True)
    if not skip:
        J.update(physical=verify(S,P0,stem,M),baseline=verify(S,control,oldstem,M))
        Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n')
    return J
if __name__=='__main__':run(*map(int,sys.argv[1:5]),*sys.argv[5:])
