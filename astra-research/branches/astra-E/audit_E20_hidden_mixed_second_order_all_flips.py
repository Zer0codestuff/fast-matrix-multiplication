"""Whether a quadratic correction can join the pure and mixed edge branches."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read,norm
from scout_one_vertex_pair_kernels import trace_post_e20
from obstruction_collision_packet_ranks import fixed_basis,P
from abstract_bulk_Jacobian_sparse import sparse_add
from rankone_slice_locus_packets import kernel
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();s=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=s['ids'];Y={i:k for k,i in enumerate(I)};L=trace_post_e20(27);G={}
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f)
        for i,L0 in enumerate(f):
            if i in Y:G[Y[i]]=read(L0)
    T=[G[k] for k in range(len(I))]
    axes=[fixed_basis(T,j)[1] for j in range(3)];R=[{i:k for k,i in enumerate(S)} for S in axes]
    def e(v):a=F(v);return a.numerator*pow(a.denominator,-1,P)%P
    A=[[{R[j][k]:e(x) for k,x in f if k in R[j]} for j,f in enumerate(V)] for w,V in T];weights=[e(w) for w,V in T]
    edge={((t[1]),t[2][0]):Y[i] for i in I for t,_ in (L[i],) if t[0]=='edge'}
    H={}
    for (V,k),i in edge.items():
        rr,kk=divmod(k,3)
        if rr not in (1,3):continue
        j=(-kk)%3;s0=edge[(tuple(reversed(V)),3+(1-j)%3)]
        H[i]=(j,{k:e(x if rr==1 else -x) for k,x in A[s0][j].items()})
    D=[{Y[i]:(j,{R[j][k]:e(F(x)) for k,x in U if k in R[j]}) for i,j,U in E} for E in s['directions']]
    dims=list(map(len,R));B=sum(dims);offs=[0,dims[0],dims[0]+dims[1]];r=len(T);N=B*r
    J=defaultdict(dict)
    for i,V in enumerate(A):
        w=weights[i]
        for j in range(3):
            a,b=(j+1)%3,(j+2)%3
            for z in range(dims[j]):
                col=B*i+offs[j]+z;W=[0,0,0];W[j]=z
                for (u,s1),(v,t) in product(V[a].items(),V[b].items()):
                    W[a]=u;W[b]=v;p=(W[0]*dims[1]+W[1])*dims[2]+W[2]
                    q=w*s1*t%P
                    if q:J[p][col]=q
    M={}
    for q in sorted(J.values(),key=len):sparse_add(M,q)
    base_r=len(M);K=[]
    for E in [H,*D]:
        X={B*i+offs[j]+k:v%P for i,(j,Q) in E.items() for k,v in Q.items() if v%P}
        assert all(not sum(v*X.get(i,0) for i,v in row.items())%P for row in J.values())
        K.append(X)
    U=defaultdict(dict)
    for ii,E in enumerate(D):
        for i in E.keys()&H.keys():
            j,V=E[i];k,W=H[i]
            if j==k:continue
            R0=A[i].copy();R0[j]=V;R0[k]=W
            for (p,a),(q,b),(r0,c) in product(*(U0.items() for U0 in R0)):
                k0=(p*dims[1]+q)*dims[2]+r0;v=U[k0].get(N+ii,0);u=(v+weights[i]*a*b*c)%P
                if u:U[k0][N+ii]=u
                else:U[k0].pop(N+ii,None)
    M0={}
    for u in sorted(J.keys()|U.keys(),key=lambda z:len(J.get(z,{}))+len(U.get(z,{}))):sparse_add(M0,J.get(u,{})|U.get(u,{}))
    aug_r=len(M0);C={}
    for i,V in enumerate(A):
        for j in (0,1):
            X={B*i+offs[j]+q:x%P for q,x in V[j].items()};X.update({B*i+offs[2]+q:-x%P for q,x in V[2].items()})
            sparse_add(C,X)
    flips=[]
    for j in range(3):
        F0=defaultdict(list);a,b=(j+1)%3,(j+2)%3
        S=[norm(tuple((R[j][k],x) for k,x in V[j] if k in R[j]))[0] for w,V in T]
        for i,U0 in enumerate(S):F0[U0].append(i)
        for Q in F0.values():
            if len(Q)<2:continue
            for i,h in combinations(Q,2):
                for i0,h0 in ((i,h),(h,i)):
                    X,Y=A[i0],A[h0];q=next(iter(X[j]));a0=X[j][q]*pow(Y[j][q],-1,P)%P;w=weights[i0]*a0*pow(weights[h0],-1,P)%P
                    V={B*i0+offs[a]+q:x%P for q,x in Y[a].items()};V.update({B*h0+offs[b]+q:-w*x%P for q,x in X[b].items()})
                    assert all(not sum(v*V.get(i,0) for i,v in row.items())%P for row in J.values())
                    sparse_add(C,V);flips.append({i0:{a:Y[a]},h0:{b:{k:-w*u%P for k,u in X[b].items()}}})
    known=len(C)
    for X in K:sparse_add(C,X)
    C0=defaultdict(dict);nonzero=0
    E0=[{i:{j:U0} for i,(j,U0) in L0.items()} for L0 in [H,*D]];F0=flips+E0
    for i,X in enumerate(flips):
        for Y in F0[i:]:
            Q0=defaultdict(int)
            for k in X.keys()&Y.keys():
                for j,V0 in X[k].items():
                    for l,W0 in Y[k].items():
                        if j==l:continue
                        V=A[k].copy();V[j]=V0;V[l]=W0
                        for (a0,u),(b0,v),(c0,w) in product(*(U0.items() for U0 in V)):
                            p=(a0*dims[1]+b0)*dims[2]+c0
                            Q0[p]=(Q0[p]+weights[k]*u*v*w)%P
            Q0={k:v for k,v in Q0.items() if v}
            if not Q0:continue
            for p,q in Q0.items():C0[p][N+len(D)+nonzero]=q
            nonzero+=1
    def append_rank(add0):
        A0={}
        all0=J.keys()|C0.keys()|(U.keys() if add0 else set())
        for y in sorted(all0,key=lambda z:len(J.get(z,{}))+len(C0.get(z,{}))+(len(U.get(z,{})) if add0 else 0)):
            sparse_add(A0,J.get(y,{})|C0.get(y,{})|(U.get(y,{}) if add0 else {}))
        return len(A0)
    extra_rank=append_rank(False);all_rank=append_rank(True)
    S=dict(flip_cross_columns=nonzero,flip_augmented_rank=extra_rank,all_second_order_cross_rank=all_rank,
           pure_mixed_cross_rank_mod_quotient_by_all_flip_cross=all_rank-extra_rank,factor_dims=dims,variables=N,Jacobian_rows=len(J),Jacobian_rank_lower=base_r,known_gauges_flips=known,known_with_edge_directions=len(C),augmented_rank=aug_r,
           provided_Jacobian_rank_exact=N-len(C)==base_r,obstructed_cross_dimensions=aug_r-base_r,prime=P,seconds=round(perf_counter()-t0,1))
    (HERE/'d27-E20-pure-v-mixed-second-order-with-all-flips.json').write_text(json.dumps(S,indent=2));print(S,flush=True)
if __name__=='__main__':run()
