"""Express the concrete mixed edge directions in terms of native raw factor forms."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,combinations
from pathlib import Path
import gzip,json
from time import perf_counter
from flint import fmpq,fmpq_mat
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from replay_global_pair_kernel import remaining
from orbit_dependency_transport import active_order
from obstruction_collision_packet_ranks import basis,P
from five_cut_symbolic import decode,eval_at
from five_cut_transport import symbolic
from edge_pair_symbolic_universal import setup
HERE=Path(__file__).resolve().parent

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])

def qf(x):return F(int(x.numerator),int(x.denominator))

def sparse_coeff(B,Z,kmax=8):
    I=sorted(set(Z).union(*(q.keys() for q in B)));Vs=[]
    for i,X in enumerate(B):
        if not X.keys() & Z.keys():continue
        loss=(len(Z.keys()-X.keys())+len(X.keys()-Z.keys()))
        Vs.append((loss,i))
    C=[i for v,i in sorted(Vs)]
    def test(Q):
        L=[B[k] for k in Q];J=sorted(set().union(*(q.keys() for q in L)))
        if not Z.keys()<=set(J):return
        W=[[q.get(r,0) for q in L] for r in J];I0=basis([[int(F(x).numerator)*pow(int(F(x).denominator),-1,P)%P for x in R] for R in W])
        if len(I0)!=len(Q):return
        M=mat([W[i] for i in I0]);y=mat([[Z.get(J[i],0)] for i in I0]);v=M.inv()*y
        a=[qf(v[r,0]) for r in range(len(Q))]
        if any(sum(x*q for x,q in zip(a,r))!=Z.get(i,0) for i,r in zip(J,W)):return
        return [(p,q) for p,q in zip(Q,a) if q]
    for k in range(1,4):
        for Q in combinations(C[:min(len(C),20 if k<3 else 14)],k):
            p=test(Q)
            if p is not None:return p
    M=[[X.get(r,0) for X in B] for r in I];Z0=[[int(F(x).numerator)*pow(int(F(x).denominator),-1,P)%P for x in u] for u in M];I0=basis(Z0);U=basis(list(zip(*(Z0[i] for i in I0))))
    q=test(U)
    return q

def run():
    t0=perf_counter();d=27;s=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=s['ids'];Y={i:k for k,i in enumerate(I)};L=trace_post_e20(d);R=remaining(d)
    f=setup();A=[];shape=tuple(map(len,R));G={}
    with gzip.open(HERE/s['source'],'rt') as s0:
        load(s0)
        for i,E in enumerate(s0):
            if i in Y:G[i]=read(E)
    def coeff(i,j,x,x1):
        raw0,tag=L[i];T=decode(tag);oo=active_order(raw0,d)
        def c(i):
            u,v=divmod(i,d)
            return (u,v if v<5 else 5 if v==d-1 else (13-(v+1) if tuple(oo)==(6,5) and v in (5,6) else v+1))
        return f(j,T,c(x),c(x1))
    Sf=defaultdict(list);Sg=defaultdict(list)
    for i in I:
        w,V=G[i];scale=[]
        for j,L0 in enumerate(V):
            b=(j+1)%3
            k,x=L0[0];u,v=divmod(k,shape[b]);q=qf(eval_at(coeff(i,j,R[j][u],R[b][v]),21))/x
            assert q,(i,j)
            for k,x in L0[::max(1,len(L0)//3)]:
                u,v=divmod(k,shape[b]);assert qf(eval_at(coeff(i,j,R[j][u],R[b][v]),21))==q*x,(i,j,k)
            Sf[j].append({k:q*x for k,x in L0});scale.append(q)
        Sg[i]=scale
        assert scale[0]*scale[1]*scale[2]==w,(i,w,scale)
    out=[]
    for r,E in enumerate(s['directions']):
        A=[]
        for i,j,D0 in E:
            Z={k:Sg[i][j]*F(w) for k,w in D0};V=sparse_coeff(Sf[j],Z)
            assert V is not None
            A.append(dict(term=i,mode=j,relation=[[I[k],str(x)] for k,x in V]))
        print('direction',r,[(q['term'],q['mode'],len(q['relation']),[x for _,x in q['relation']]) for q in A],'sec',round(perf_counter()-t0,1),flush=True)
        out.append(A)
    (HERE/'d27-mixed-edge-raw-form-template-candidates.json').write_text(json.dumps(dict(d=d,raw_ids=I,candidate_directions=out),indent=2))
if __name__=='__main__':run()
