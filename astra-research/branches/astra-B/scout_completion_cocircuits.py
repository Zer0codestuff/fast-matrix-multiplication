"""Loss-aware rank-one changes to a free column's completion, over exact Q."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import product,combinations
import gc,json,sys
from e12_circuit import circuit
from complete_fmm_crop import complete,rows,diff
from specialize_fmm_crop import projection,sparse_zeros
from compose_e20_additive import perm
from fast_exact_trace_merge import merge


def flow(d,rev=False,i=0,j=1,v=F(1)):
    ss,T,O,W,synthetic,front=circuit(d,variant='e20')
    if rev:
        ss,T,O,W=perm((ss,T,O,W),(0,2,1));synthetic=[False]*len(W);front=set()
    a,b,c=ss
    A,Oa,_=projection(T[0],O[0],[h!=i for h,k in product(range(a),range(b))])
    C0,Oc,_=projection(T[2],O[2],[k!=i for h,k in product(range(c),range(a))],
                   {h*a+i:(h*a+j,v) for h in range(c)})
    Q,Oq,_=projection(T[2],O[2],[k==i for h,k in product(range(c),range(a))])
    q=rows(Q)
    za,_=sparse_zeros(A,Oa);zc,_=sparse_zeros(C0,Oc)
    keep=[t for t,w in enumerate(W) if w and Oa[t] and abs(Oa[t]) not in za]
    dead=[t for t in keep if not Oc[t] or abs(Oc[t]) in zc]
    survive=[t for t in keep if Oc[t] and abs(Oc[t]) not in zc]
    L=[merge(P,[o[t] for t in survive],False)[1:3] for P,o in ((A,Oa),(T[1],O[1]),(C0,Oc))]
    U,R=L[2];q0=[q(Oq[t]) for t in survive];paired=set();cost=[]
    for p in (0,1,2):
        X,Y=(p+1)%3,(p+2)%3
        H=defaultdict(list)
        for k,t in enumerate(survive):H[abs(L[X][0][k]),abs(L[Y][0][k])].append(k)
        for group in H.values():
            if len(group)<=1:continue
            u0=group[0];j0=survive[u0]
            for u1 in group[1:]:
                j1=survive[u1]
                if p!=2:
                    a0=R[u0]*(1 if U[u0]>0 else -1);a1=R[u1]*(1 if U[u1]>0 else -1)
                    z=diff(q0[u1],q0[u0],a1/a0)
                    if z:cost.append(z)
                paired.add(u0);paired.add(u1)
    cost.extend(q(Oq[t]) for t in dead)
    # Index the varying C coefficient for every rank-relevant raw term and
    # every old relation that might be sacrificed.
    hit=[{} for _ in range(c)];obs=[{} for _ in range(c)]
    for k,z in enumerate(q0):
        if k in paired:continue
        for h,a in z.items():hit[h][k]=a
    for k,z in enumerate(cost):
        for h,a in z.items():obs[h][k]=a
    E=[]
    for k,d0 in enumerate(hit):
        E.append(({k:F(1)},d0,obs[k]))
    for k,h in combinations(range(c),2):
        for a in (F(1),F(-1),F(2),F(-2),F(1,2),F(-1,2)):
            E.append(({k:F(1),h:a},None,None))
    seen=[];max_cohort=0
    for w,hits,pen in E:
        if hits is None:
            (g,a),(h,b)=tuple(w.items());hits=diff(hit[g],hit[h],-b);pen=diff(obs[g],obs[h],-b)
        d0=defaultdict(list)
        for k,γ in hits.items():
            w0=R[k]*(1 if U[k]>0 else -1)/γ
            d0[abs(U[k]),w0].append(k)
        if not d0:continue
        max_cohort=max(max_cohort,max(len(x) for x in d0.values()))
        for Q0 in sorted(d0.values(),key=lambda z:(-len(z),z))[:2]:
            t=survive[Q0[0]]
            seen.append((len(Q0)-len(pen),len(Q0),len(pen),t,w))
    # "net" is conservative for an atom: broken old C matches are taxed
    # independently even where their rank merge overlaps. Distinct nulls
    # killed by a new shear could overlap; exact full compiler decides.
    seen.sort(key=lambda t:(-t[0],-t[1],t[2],t[3],list(t[4])))
    print(dict(d=d,rev=rev,candidates=len(E),cohorts=len(seen),max_cohort=max_cohort,best=seen[:4]),flush=True)
    D=[]
    for score,gain,loss,t,w in seen[:3]:
        z=complete(d,i,j,v,'sparse',1,prepared=(ss,T,O,W,synthetic,front),rank_one=(t,w))
        D.append(dict(conservative_gain=score,cohort=gain,broken_relations=loss,replay=z));gc.collect()
    Path(f'CROP-COCIRCUIT-d{d}-{"reverse" if rev else "forward"}.json').write_text(json.dumps(D,indent=2)+'\n')

if __name__=='__main__':flow(int(sys.argv[1]),'--reverse' in sys.argv)
