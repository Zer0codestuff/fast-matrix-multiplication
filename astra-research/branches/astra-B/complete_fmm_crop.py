"""Exploit a freely chosen cut column while preserving existing exact pair merges."""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import json,sys
from itertools import product

from e12_circuit import circuit,Tape,N
from fast_exact_trace_merge import merge
from specialize_fmm_crop import cropped,projection,sparse_zeros


def rows(T):
    @lru_cache(maxsize=16384)
    def row_signed(j):
        if j==0:return {}
        if j<0:return {i:-v for i,v in row_signed(-j).items()}
        if j<=T.n:return {j-1:F(1)}
        k,a,b=T.code[j]
        if k=='S':return {i:v*b for i,v in row_signed(a).items()}
        r=dict(row_signed(a))
        for i,v in row_signed(b).items():
            z=r.get(i,F(0))+v
            if z:r[i]=z
            elif i in r:del r[i]
        return r
    return row_signed

def diff(r,s,c):
    x=dict(r)
    for i,v in s.items():
        w=x.get(i,F(0))-v*c
        if w:x[i]=w
        elif i in x:del x[i]
    return x

class System:
    def __init__(self,C):self.C=C;self.eq={}
    def add(self,r,rhs):
        r=dict(r)
        while r:
            j=min(r);a=r[j]
            if j not in self.eq:
                self.eq[j]=({i:v/a for i,v in r.items()},rhs/a if rhs.x else self.C.zero)
                return True
            q,s=self.eq[j];r=diff(r,q,a);rhs=rhs-a*s
        # Dependence means no additional independent assignment. In the
        # candidate loop its RHS is not an imposed constraint unless accepted.
        return False
    def solve(self,n):
        x=[self.C.zero]*n
        for j,(r,b) in sorted(self.eq.items(),reverse=True):
            assert r[j]==1 and min(r)==j
            x[j]=b-sum((v*x[i] for i,v in r.items() if i!=j),self.C.zero)
        return x

def preserve_residual(A,Oa,B,Ob,C,V,Q,Oq,W):
    q=rows(Q)
    za,_=sparse_zeros(A,Oa);zc,_=sparse_zeros(C,V)
    present=[i for i in range(len(W)) if W[i] and Oa[i] and abs(Oa[i]) not in za]
    dead=[i for i in present if not V[i] or abs(V[i]) in zc]
    survive=[i for i in present if V[i] and abs(V[i]) not in zc]
    S=System(C);S.empty=C.zero
    for i in dead:S.add(q(Oq[i]),C.zero)
    zrank=len(S.eq)
    keys=[merge(t,[o[i] for i in survive],False)[1:3] for t,o in ((A,Oa),(B,Ob),(C,V))]
    U,R=keys[-1]
    matches=0;paired=set()
    for p in (0,1):
        H=defaultdict(list)
        for k,t in enumerate(survive):H[abs(keys[p][0][k]),abs(U[k])].append(k)
        for J in H.values():
            if len(J)<=1:continue
            i0=J[0];r0=R[i0]*(1 if U[i0]>0 else -1)
            for i1 in J[1:]:
                r1=R[i1]*(1 if U[i1]>0 else -1)
                S.add(diff(q(Oq[survive[i1]]),q(Oq[survive[i0]]),r1/r0),C.zero);matches+=1
                paired.add(i0);paired.add(i1)
    free=sorted(set(range(Q.n))-set(S.eq));info=dict(after_exact_deaths_rank=zrank,pair_constraints=matches,
                                                       after_pair_preservation_rank=len(S.eq),free=free)
    if not free:return info,None
    cand=[]
    for f in free:
        v=[F(0)]*Q.n;v[f]=F(1)
        for j,(row,rhs) in sorted(S.eq.items(),reverse=True):
            v[j]=-sum(a*v[i] for i,a in row.items() if i!=j)
        G=defaultdict(list)
        for k,i in enumerate(survive):
            if k in paired:continue
            d=sum(a*v[h] for h,a in q(Oq[i]).items())
            if d:G[abs(U[k]),R[k]*(1 if U[k]>0 else -1)/d].append((i,d))
        if G:
            q0=max(G.values(),key=len);cand.append((len(q0),q0,v))
    info['cohorts']=[n for n,_,_ in cand]
    if not cand:return info,None
    n,g,v=max(cand,key=lambda q:q[0]);i,d=g[0]
    info['extra_target_indices']=[j for j,_ in g]
    return info,[-N(C,V[i])*a/d for a in v]

def complete(d,i=0,j=1,v=F(1),order='sparse',trials=1,catalog=None,fillmap=None,structfile=None,prepared=None,reusable=False,slope=F(0),rank_one=None,exploit_residual=False):
    if prepared is None:ss,T,O,W,synthetic,front,tags=circuit(d,variant='e20',meta=True)
    else:
        ss,T,O,W,synthetic,front=prepared
        tags=[('compiled',(),j) for j in range(len(W))]
    a,b,c=ss
    assert 0<=i<a and 0<=j<a and i!=j
    A,Oa,_=projection(T[0],O[0],[h!=i for h,k in product(range(a),range(b))],
                   {i*b+k:(j*b+k,slope) for k in range(b)} if slope else None)
    fixed={h*a+i:(h*a+j,v) for h in range(c)}
    if slope and v:fixed.update({h*a+j:(h*a+j,1-slope*v) for h in range(c)})
    C0,Oc,_=projection(T[2],O[2],[k!=i for h,k in product(range(c),range(a))],fixed)
    Q,Oq,_=projection(T[2],O[2],[k==i for h,k in product(range(c),range(a))],
                   {h*a+j:(h*a+i,-slope) for h in range(c)} if slope else None)
    q=rows(Q)
    za,na=sparse_zeros(A,Oa);zc,nc=sparse_zeros(C0,Oc)
    keep=[t for t,w in enumerate(W) if w and Oa[t] and abs(Oa[t]) not in za]
    dead=[t for t in keep if not Oc[t] or abs(Oc[t]) in zc]
    survive=[t for t in keep if Oc[t] and abs(Oc[t]) not in zc]
    labels=[merge(P,[o[t] for t in survive],False)[1:3] for P,o in ((A,Oa),(T[1],O[1]),(C0,Oc))]
    U0,R0=labels[2];G=System(C0)
    zero_basis=[t for t in dead if G.add(q(Oq[t]),C0.zero)]
    zero_basis_count=len(zero_basis)
    pair_basis_count=0;paired=set();constraint_count=0
    for p in (0,1):
        H=defaultdict(list)
        for k,t in enumerate(survive):H[abs(labels[p][0][k]),abs(U0[k])].append(k)
        for group in H.values():
            if len(group)<=1:continue
            u0=group[0];j0=survive[u0]
            for u1 in group[1:]:
                j1=survive[u1]
                a0=R0[u0]*(1 if U0[u0]>0 else -1);a1=R0[u1]*(1 if U0[u1]>0 else -1)
                row=diff(q(Oq[j1]),q(Oq[j0]),a1/a0)
                pair_basis_count+=G.add(row,C0.zero);constraint_count+=1
                paired.add(j0);paired.add(j1)
    pool=[t for t in survive if t not in paired and Oq[t]]
    if order=='sparse':pool.sort(key=lambda t:(len(q(Oq[t])),t))
    elif order=='dense':pool.sort(key=lambda t:(-len(q(Oq[t])),t))
    elif order=='late':pool.reverse()
    elif order=='basic':pass
    elif order.startswith('shuffle'):
        import random
        random.Random(int(order[7:])).shuffle(pool)
    else:raise ValueError(order)
    # Choosing independent coefficient rows is constructive and preserves
    # every old relation, rather than trading a new kill for a broken merge.
    # A kill already grouped on the A/B pair isn't necessarily a rank gain.
    seen=Counter(tuple(abs(labels[p][0][k]) for p in (0,1)) for k in range(len(survive)))
    avoid={t for k,t in enumerate(survive) if seen[abs(labels[0][0][k]),abs(labels[1][0][k])]>1}
    selected=[];original_rank=len(G.eq)
    for t in pool:
        if len(G.eq)==c:break
        if t in avoid:continue
        row=q(Oq[t])
        if not row:continue
        if G.add(row,-N(C0,Oc[t])):selected.append(t)
    info=dict(d=d,anchor=i,partner=j,coefficient=str(v),anchor_row_slope=str(slope),order=order,
              preserve_zero_count=len(dead),preserve_pair_edges=constraint_count,preserved_row_rank=original_rank,
              zero_row_rank=zero_basis_count,pair_added_rank=pair_basis_count,free_directions=c-original_rank,
              proposed=[tags[t] for t in selected],proposed_indices=selected)
    if rank_one is not None:
        selected0,vector=rank_one
        assert selected0 in survive and all(0<=j<c for j in vector)
        den=sum(q(Oq[selected0]).get(h,F(0))*w for h,w in vector.items())
        assert den
        X=[-N(C0,Oc[selected0])*(vector.get(h,F(0))/den) for h in range(c)]
        selected=[selected0];info['rank_one']={'target':selected0,'vector':dict((i,str(c)) for i,c in vector.items())}
    elif not selected:
        print('no preserved completion',info,flush=True)
        return (info,None) if reusable else info
    else:X=G.solve(c)
    if fillmap:
        assert not slope,'fill-map sidecar assumes a zeroed A row'
        ar=rows(C0)
        map0=dict(d=d,source_shape=ss,cut_axis=0,deleted_coordinate=i,partner_coordinate=j,
                  completion_rows=[[(k,str(q)) for k,q in sorted(ar((v*C0.atom(h*(a-1)+j-int(j>i))+X[h]).x).items())] for h in range(c)],
                  ordinary_tags='E20 native physical: retained labels from finite_e20_d13_orbit_kernel.axes(d)',
                  parent_coordinate_order='old row-major C, all retained C columns in original order')
        Path(fillmap).write_text(json.dumps(map0,indent=2)+'\n')
    def build(X):
        Z=[C0.zero]
        for h,k in product(range(c),range(a)):
            if k==i:z=v*C0.atom(h*(a-1)+j-int(j>i))+X[h]
            elif k==j and slope:z=(1-slope*v)*C0.atom(h*(a-1)+j-int(j>i))-slope*X[h]
            else:z=C0.atom(h*(a-1)+k-int(k>i))
            Z.append(z)
        def val(k):return Z[k] if k>=0 else -Z[-k]
        for op,k,l in T[2].code[1+T[2].n:]:Z.append(val(k)+val(l) if op=='A' else val(k)*l)
        return Z,[val(k).x for k in O[2]]
    Z,V=build(X)
    if exploit_residual:
        info['residual'],delta=preserve_residual(A,Oa,T[1],O[1],C0,V,Q,Oq,W)
        if delta:
            X=[x+d for x,d in zip(X,delta,strict=True)]
            Z,V=build(X)
            selected+=info['residual']['extra_target_indices']
    z2,n2=sparse_zeros(C0,V)
    assert all(not V[t] or abs(V[t]) in z2 for t in selected)
    R=([a-1,b,c],[A,T[1],C0],[Oa,O[1],V],W,synthetic,{abs(Z[l].x) for l in front if Z[l].x})
    q=cropped(R,d,[set(),set(),set()],'merge',trials,True,catalog=catalog,structure=bool(structfile),reusable=reusable)
    if reusable:q,pack=q
    if structfile:
        H=q['stats'];inp=dict(d=d,protected_basis=[tags[t] for t in zero_basis],kill_selected=info['proposed'],
               vanish=[(tags[t],m) for t,m in H.pop('vanished_source_indices')],
               groups=[dict(mode=r['leg'],pairs=[([tags[t] for t in I],z) for I,z in r.pop('source_indices')]) for r in H['groups']])
        Path(structfile).write_text(json.dumps(inp,indent=2)+'\n')
    info['profile']=q; print({k:v for k,v in info.items() if k not in ('proposed','proposed_indices')},flush=True)
    return (info,pack) if reusable else info

if __name__=='__main__':
    args=[a for a in sys.argv[1:] if not a.startswith('--')];d=int(args[0]);i=int(args[1]) if len(args)>1 else 0;j=int(args[2]) if len(args)>2 else 1;v=F(args[3]) if len(args)>3 else F(1)
    data=complete(d,i,j,v,args[4] if len(args)>4 else 'sparse',2,next((a.split('=',1)[1] for a in sys.argv if a.startswith('--catalog=')),None),next((a.split('=',1)[1] for a in sys.argv if a.startswith('--fill-map=')),None),next((a.split('=',1)[1] for a in sys.argv if a.startswith('--structure=')),None), exploit_residual=('--exploit-residual' in sys.argv))
    fn=Path(f'CROP-COMPLETION-E20-d{d}-i{i}-j{j}'+('-v0' if not v else '')+('-residual' if '--exploit-residual' in sys.argv else '')+'.json')
    fn.write_text(json.dumps(data,indent=2)+'\n')
