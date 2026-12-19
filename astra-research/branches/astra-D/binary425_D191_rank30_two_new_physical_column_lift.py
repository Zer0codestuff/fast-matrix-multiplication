"""Complete parallel-column lift when the 30-term projected AB rank is 27."""
from binary425_D189_rank32_no_new_physical_column_lift import *
from operator import xor
from functools import reduce
from itertools import permutations,combinations

def gauge3(G):
    H=list(G)
    L=set(submask(G))
    H.append(next(x for x in (1,2,4,8)if x not in L))
    A=[sum((sum((a>>(2*j+h))&1 for j in bits(t))%2)<<(2*i+h)for i,t in enumerate(H)for h in range(2))for a in range(256)]
    W0={xorall(H[j]for j in bits(i)):i for i in range(16)}
    W=lambda w:sum(W0[w>>(4*k)&15]<<(4*k)for k in range(4))
    return A,W
PLANES3={}
for G in combinations(range(1,16),3):
    K=submask(G)
    if len(set(K))==8:PLANES3.setdefault(frozenset(K),G)
assert len(PLANES3)==15
ISOS=[G for G in permutations(range(1,8),3)if len(set(submask(G)))==8]
assert len(ISOS)==168

def check(T):
    assert len(T)==30 and cap28(T)
    _,K,dim=solve_lin([rank1(a,b,8)for a,b,w in T],0)
    assert dim==27 # the scanned charts have exactly three orphan degrees
    SK=submask(K)
    cnt=Counter()
    for P in PLANES3.values():
        A,W=gauge3(P)
        U=[A[a] for a,b,w in T];W0=[W(w)for a,b,w in T]
        _,L,_=solve_lin([rank1(a&63,w,16)for a,w in zip(U,W0)],0)
        ag=[sum(1<<j for j in range(30)if U[j]>>q&1)for q in range(6)]
        K0=[[sum(((x&k&l).bit_count()%2)<<q for q,x in enumerate(ag)) for l in L]for k in SK]
        for n in ISOS:
            cnt['orphan_maps']+=1
            X=[sum(K0[k][j]<<(6*i)for i,k in enumerate(n))for j in range(len(L))]
            rhs=[sum(1<<(6*i+2*i+t)for i in range(3))for t in range(2)]
            P0=[solve_lin(X,z)for z in rhs]
            if any(x[0] is None for x in P0):continue
            cnt['satisfies_orphan_rows']+=1
            Q=[SK[k]for k in n]
            W1=[w|sum(((k>>j)&1)<<(16+i)for i,k in enumerate(Q))for j,w in enumerate(W0)]
            # Expand the exact affine solution spaces for the two colors
            # as base assignments plus homogeneous directions.
            y=[xorall(L[j]for j in bits(p))for p,N,r in P0]
            N0=[[xorall(L[j]for j in bits(v))for v in N]for p,N,r in P0]
            order=[(h,g)for h in range(2)for g in N0[h]]
            M=[[sum(1<<j for j in range(30)if (U[j]>>i)&(W1[j]>>w)&1) for w in range(20)]for i in (6,7)]
            base_rhs=[];cols=[0]*len(order)
            for F in combinations((1,2,3),2): # both quotient dyads necessarily independent
                rows=[];rhs0=0
                for ii,rho in enumerate(F):
                    b=rho;h={1:2,2:1,3:3}[b]
                    for w in range(20):
                        q=xorall(M[k][w]for k in bits(rho))
                        rhs0|=(sum((q&y[t]).bit_count()%2 for t in bits(h))%2)<<(20*ii+w)
                        rows.append((h,q))
                J=[sum(((q&g).bit_count()%2)*((h>>t)&1)<<i for i,(h,q)in enumerate(rows))for t,g in order]
                a,N,r=solve_lin(J,rhs0)
                if a is None:continue
                for j in bits(a):
                    t,g=order[j];y[t]^=g
                V=[]
                for j,(aa,bb,ww)in enumerate(T):
                    b=pack(bb)|((y[0]>>j&1)<<4)|((y[1]>>j&1)<<9)
                    V.append((U[j],b,W1[j]))
                for i,b in enumerate(F):
                    q=next(z for z in range(4)if all(((z&r).bit_count()%2)==(j==i)for j,r in enumerate(F)))
                    c=(b&-b).bit_length()-1
                    w=(1<<19)
                    for aa,bb,ww in V[:30]:
                        if ((aa>>6)&b).bit_count()%2 and bb>>(4+5*c)&1:w^=ww
                    V.append((q<<6,sum(1<<(4+5*c)for c in bits(b)),w))
                assert len(V)==32 and calc(V)==target
                return {'status':'EXACT','terms':V,'counts':cnt,'orphan_plane':P}
    assert cnt['orphan_maps']==2520
    return {'status':'excluded','counts':cnt}

if __name__=='__main__':
    Seen=set();C=Counter()
    with Path('binary425-D191-rank30-physical-two-new.jsonl').open('w')as f:
      for label in ('D166','D142'):
        for _,s,v,T in chart_read(Path(f'binary425-D187-projected-capacity-census-{label}.log')):
            if len(T)!=30 or tuple(T) in Seen:continue
            Seen.add(tuple(T))
            z=check(T);z.update({'origin':label,'seed':s,'direction':v})
            C[z['status']]+=1
            print(json.dumps(z),file=f,flush=True)
            if 'terms'in z:
                Path('binary425-D191-RANK32-PHYSICAL-TWO-NEW-EXACT.json').write_text(json.dumps(z,indent=2)+'\n')
                print('EXACT RANK',32,label,s,v,flush=True);raise SystemExit(0)
            if len(Seen)%10==0:print('checked',len(Seen),C,flush=True)
    print('done',len(Seen),C,flush=True)
