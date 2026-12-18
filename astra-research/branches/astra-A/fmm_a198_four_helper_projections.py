"""Generalized simultaneous/sequential projection tests for the 102 four-helper cores."""
from fmm_a194_sequential_helper_projections import *
from functools import lru_cache

@lru_cache(maxsize=32)
def subspaces(d,r):
    H=set()
    for C in combinations(range(1,1<<d),r):
        if rank(C)!=r:continue
        H.add(tuple(sorted(xor(C[i] for i in range(r) if b>>i&1) for b in range(1,1<<r))))
    return sorted(H)

def check(J,S,Q,D,h):
    V=[S[i] for i in J];W=[Q[i] for i in J];a=[]
    for k in range(3):
        l,m=(k+1)%3,(k+2)%3;q0=rank(w[k] for w in W)
        if q0!=h or rank(pair(w[l],w[m],D[m]) for w in V)<h:continue
        for b in range(1<<h):
            X=[i for i in range(h) if b>>i&1];Y=[i for i in range(h) if not b>>i&1]
            if rank(W[i][l] for i in X)==rank(V[i][l] for i in X) and rank(W[i][m] for i in Y)==rank(V[i][m] for i in Y):
                return dict(kind='simultaneous',initial=k,allocation_mask=b)
    for k,l,m in permutations(range(3)):
        d=rank(t[l] for t in W)
        if rank(t[m] for t in W)!=rank(t[m] for t in V):continue
        pp=(k+1)%3;qq=(k+2)%3
        Z=[pair(w[pp],w[qq],D[qq]) for w in V];A=[]
        for i in range(D[k]):A.append(xor(Z[j] for j in range(h) if W[j][k]>>i&1))
        r0=rank(A);want=h-r0
        if want>d:continue
        if want<=0:return dict(kind='initial+transverse',order=[k,l,m],initial_eliminated=r0)
        base=[]
        for b in range(1,1<<h):
            if not xor(W[i][k] for i in range(h) if b>>i&1):base.append((b,xor(V[i][k] for i in range(h) if b>>i&1)))
        P=pivots([[w[l]>>j&1 for j in range(D[l])] for w in W]);assert len(P)==d
        coords=[sum(((t[l]>>j)&1)<<i for i,j in enumerate(P)) for t in W]
        b0={z:[(q&z).bit_count()%2 for q in coords] for z in range(1,1<<d)}
        E={z:{sum((F0[i]&((V[i][m]>>j)&1))<<i for i in range(h)) for j in range(D[m])}-{0} for z,F0 in b0.items()}
        S0=subspaces(d,d-want+1);bad=0;data=[]
        for U in S0:
            B=sorted(set().union(*(E[z] for z in U)))
            ok=all(soluble([(i,0) for i in B]+[(i,(v>>j)&1) for i,v in base]) for j in range(D[k]));bad+=ok
            data.append([list(U),B,int(ok)])
        a.append(dict(order=[k,l,m],initial_eliminated=r0,second_required=want,systems=len(S0),bad=bad,linear_data=data,
            first_constraints=[[i,hex(v)] for i,v in base]))
        if not bad:return dict(kind='sequential',certificate=a[-1])
    return dict(kind='open',tested_orders=a)

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('anchor_cert',type=Path);p.add_argument('cores',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));A=json.loads(a.anchor_cert.read_bytes())['native_anchors'];L=[{} for _ in range(3)];D=[len(w) for w in T[0]];S=[tuple(vbits(w) for w in x) for x in T]
 for i in A:
    for k in range(3):incl(L[k],S[i][k])
 Q=[tuple(normal(L[k],v) for k,v in enumerate(w)) for w in S];U=a.cores.read_text().splitlines();cand,n=map(int,U[0].split());J=[list(map(int,x.split())) for x in U[1:]];assert len(J)==n==len({tuple(z) for z in J})
 F=[];sumrank=Counter()
 for I in J:
    assert all(sum(rank(Q[i][k] for i in I)==rank(Q[i][k] for i in I if i!=t) for k in range(3))>=2 for t in I)
    H=check(I,S,Q,D,4);F.append(dict(helpers=I,**H));sumrank[H['kind']]+=1
 with a.out.open('x') as q:json.dump(dict(native_anchors=A,total_helper_sets=math.comb(len(S)-len(A),4),candidate_last_helpers=cand,four_helper_cores=n,
    certificates=sumrank,results=F,scope='Exhaustive core extraction by A197 implies all non-cores peel to the closed triple theorem; direct core projections certified here, unresolved core cases remain open. No chance of treating core list as global rank bound.'),q,indent=2);q.write('\n')
 print(sumrank,flush=True)
if __name__=='__main__':main()
