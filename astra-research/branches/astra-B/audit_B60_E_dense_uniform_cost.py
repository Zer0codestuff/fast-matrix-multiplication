"""Count uniform local-gate overhead for four cumulative E pair pivots after B60."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import json
from sympy import Matrix, sympify, Symbol, simplify, expand
from e12_circuit import canonical as canonical_old
from e20_shared_updates import marked as marked_old

HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'
data=json.load(open(E/'E20-B1-symbolic-extra-pair-kernels.json'))['relations']
data += [json.load(open(E/f'E20-B1-symbolic-extra-pair-kernel-{x}.json')) for x in ('j1-index2','j2-index0')]
proof=json.load(open(E/'E20-B1-symbolic-compatibility.json'));assert proof['cumulative_extra']==4 and proof['domain']=='d>=13'
def key(t):return t[0],tuple(t[1]),t[2]
def canon(t):
    k,V,b=t
    def names(Q):
        L={}
        return tuple(x if x<6 else L.setdefault(x,6+len(L)) for x in Q)
    n=min(names(V[i:]+V[:i]) for i in range(3)) if k=='triangle_cube' else names(V)
    return k,n,b
def idx(V):return len({v for v in V if v>=6})
def arc(t,phase):
    k,V,b=t;i,j,l=V;a,c=(2,1) if b==0 else (1,2)
    if k=='triangle_cube':return [(b,i,j,1),(b,j,l,1),(b,l,i,1)]
    if phase==1:return [(a,i,j,1),(c,j,l,1),(b,l,i,-1)]
    assert phase==2
    return [(a,l,i,1),(c,i,j,1),(b,j,l,-1)]
def vf(a):return tuple(simplify(q) for q in a)
def signed(q):
    t=next((x for x in q if x),None)
    return tuple(-x for x in q) if t is not None and t.could_extract_minus_sign() else q
d0=19
def old_phys(t):
    k,V,b=t
    return k,tuple(d0 if v==-1 else d0-1 if v==5 else v if v<5 else v-1 for v in V),b
def relfile(path):return {key(t):sympify(q) for t,q in json.load(open(E/path))['relation']}
old_B_dense=relfile('dense-global-pivot-symbolic-relation.json')
old_B_fixed=relfile('fixed-global-symbolic-relation-from-D.json')
old_B_marks=[{key(t):sympify(q) for t,q in z['relation']} for z in json.load(open(E/'marked-symbolic-relations.json'))]
old_C_raw=next(q for q in json.load(open(E/'five-cut-symbolic-relations.json')) if q.get('factor')==2)
old_C_coef={key(t):sympify(q) for t,q in old_C_raw['relation']}
old_C_covers=json.load(open(HERE/'E12-SHIFTED-TABLE-BUDGET.json'))['proof']
old_C_cover={(*row[:3],sympify(row[3])) for q in old_C_covers if q['side']==2 for row in q['cover']}
def old_shifts(t,p,arcs):
    Q=old_phys(t);k,V,b=t;n=idx(V);result=[[] for _ in arcs];h=canonical_old(Q,d0)
    if p==2:
        if n!=2:return result
        w=old_C_coef.get(h,0)
        if not w:return result
        for z,(col,u,v,s) in enumerate(arcs):
            if (u>=6)==(v>=6):continue
            f=u if u<6 else v;fix=f
            if (int(u>=6),fix,col,-w/s) in old_C_cover:
                result[z].append(('C-fixed',simplify(-w/s)));return result
        raise AssertionError((t,w,arcs))
    delta=old_B_dense.get(h,0);fp=old_B_fixed.get(h,0)
    if n==1:
        z=next(i for i,(_,a,b,s) in enumerate(arcs) if a<6 and b<6)
        for t0,v in (('B-dense',delta),('B-fixed',fp)):
            if v:result[z].append((t0,simplify(-v/arcs[z][3])))
    else:
        pos={a if a>=6 else b:i for i,(k,a,b,s) in enumerate(arcs) if (a>=6)!=(b>=6)}
        if delta:
            z=next(i for i in pos.values() if arcs[i][1]<6)
            result[z].append(('B-dense',simplify(-delta/arcs[z][3])))
        for f,i in pos.items():
            f0=f-1;k0=marked_old(Q,d0,f0)
            for k,rel in enumerate(old_B_marks):
                v=rel.get(k0,0)
                if v:result[i].append((f'B-mark{k}',simplify(-v/arcs[i][3])))
    return result

def min_cover(edges):
    E0={}
    for x,y in edges:E0.setdefault(x,set()).add(y)
    match={}
    def reach(x,seen):
        for y in E0[x]:
            if y in seen:continue
            seen.add(y)
            if y not in match or reach(match[y],seen):match[y]=x;return True
        return False
    for x in E0:reach(x,set())
    back={x:y for y,x in match.items()};AL=set(E0)-set(back);AR=set();todo=list(AL)
    while todo:
        x=todo.pop()
        for y in E0[x]:
            if back.get(x)==y or y in AR:continue
            AR.add(y)
            if y in match and match[y] not in AL:AL.add(match[y]);todo.append(match[y])
    L,R=set(E0)-AL,AR
    assert len(L)+len(R)==len(match) and all(x in L or y in R for x,y in edges)
    return L,R

m=Symbol('m');stats=[];addm=0;add0=0;frontm=0;front0=0
for p,pk in ((1,proof['first_axis_pivots']),(2,[proof['other_axis']])):
    C=[{key(t):sympify(w) for t,w in r['raw_weight_absorbed_relation']} for r in data if r['mode']==p]
    piv=[key(t) for t in pk]
    N=Matrix([[C1.get(h,0) for h in piv] for C1 in C]).inv();Z=(0,)*len(C)
    R={t:vf([-sum(N[l,k]*C1.get(t,0) for k,C1 in enumerate(C)) for l in range(len(C))])
       for t in set().union(*C)-set(piv)}
    for t,q in R.items():assert t==canon(t)
    R={t:q for t,q in R.items() if any(q)}
    pure={t:q for t,q in R.items() if idx(t[1])==3};assert len(pure)==4
    beta=tuple(sympify(x)/3 for x in pure['triangle_cube',(6,7,8),0])
    def colour(k):return vf((1 if k in (0,3) else -1)*x for x in beta)
    for t,q in pure.items():
        a=arc(t,p);assert vf(sum(s*colour(k)[j] for k,_,_,s in a) for j in range(len(C)))==q
    delta={b:R.get(('edge',(6,7),b),Z) for b in range(12)}
    if p==1:
        assert set(b for b,w in delta.items() if any(w))=={3,6,10}
        pi,b3,b0=delta[3],delta[1],delta[6];assert delta[10]==pi
    else:
        assert set(b for b,w in delta.items() if any(w))=={0,5,8,9}
        pi,b3,b0=delta[5],delta[0],delta[8];assert delta[9]==pi
    # Raw two-colour pairs are unchanged. Restore ordinary row and column
    # contributions at their indexed tables; pi and the two Hoffsets then
    # have intrinsic changes -2 beta, +2 beta, +2 beta respectively.
    gpi=vf(-2*x-y for x,y in zip(beta,pi))
    h3=vf(y-2*x for x,y in zip(beta,b3));h0=vf(y-2*x for x,y in zip(beta,b0))
    restore=vf((m-1)*x for x in beta)
    quad={}
    for f in (-1,0,1,2,3,4,5):
        for k,V,b in ((k,v,b) for k,v,b in __import__('itertools').product(
                        ('triangle','triangle_cube'),permutations((f,6,7)),(0,3))):
            t=canon((k,V,b))
            if t in quad:continue
            u=[(k,u,v,s) for k,u,v,s in arc(t,p) if u>=6 and v>=6];assert len(u)==1
            k,u0,v,s=u[0];w=R.get(t,Z);res=vf(h-s*x for h,x in zip(w,colour(k)))
            if any(res):quad[t]=res
    COV=[]
    for t,q in quad.items():
        arcs=arc(t,p);prior=old_shifts(t,p,arcs);options=[None,None]
        for (c,u,v,s),z in zip(arcs,prior,strict=True):
            if (u>=6)==(v>=6):continue
            f=u if u<6 else v
            options[int(u>=6)]=(f,c,tuple(z),vf(w/s for w in q))
        assert all(options);COV.append(tuple(options))
    L,R0=min_cover(COV);quad_tables=len(L)+len(R0)
    small={t:q for t,q in R.items() if idx(t[1])<=1};h=Counter(idx(t[1]) for t in small)
    combo={signed(q) for q in (*small.values(),*quad.values(),beta,gpi,h3,h0,restore) if any(q)}
    cache=0
    for q in combo:
        t=[x for x in q if x]
        cache+=sum(x not in (1,-1) for x in t)+len(t)-1
    # Each quad residual modifies a cached fixed–ordinary arc indexed by its
    # one ordinary endpoint, not one gate for each distinct ordinary pair.
    # Require exactly 1 beta + 8 restores + 2 Hoffset add per ordinary index.
    slope=11+quad_tables+h[1];const=1+h[0]+cache
    stats.append(dict(mode=p,pivot_determinant=str(N.det()**-1),beta=list(map(str,beta)),
                      ordinary_edge_slots={b:list(map(str,w)) for b,w in delta.items() if any(w)},
                      edge_gPi=list(map(str,gpi)),edge_H3=list(map(str,h3)),edge_H0=list(map(str,h0)),
                      fixed_anchor_quadratic_residual_orbits=len(quad),fixed_anchor_quadratic_residual_tables=quad_tables,low_degree_fixed=h[0],
                      low_degree_ordinary=h[1],cached_pivot_combinations=len(combo),
                      pivot_precompute_ops=cache,linear_add_m=slope,fixed_ops=const))
    fixed_triangle1=sum(idx(t[1])==1 and t[0] in ('triangle','triangle_cube') for t in small)
    # A triangle with one ordinary vertex has one purely fixed arc. Its
    # pivot offset is constant on the orbit, so precompute that fixed edge
    # once instead of paying an update at each occurrence.
    fixed_keys=set()
    for t,q in small.items():
        if idx(t[1])!=1 or t[0] not in ('triangle','triangle_cube'):continue
        arcs=arc(t,p);prior=old_shifts(t,p,arcs)
        z=next(i for i,(c,u,v,s) in enumerate(arcs) if u<6 and v<6)
        c,u,v,s=arcs[z];fixed_keys.add((c,u,v,tuple(prior[z]),vf(w/s for w in q)))
    addm+=slope-fixed_triangle1;add0+=const+len(fixed_keys)
    stats[-1]['fixed_arc_triangle_degree1_orbits']=fixed_triangle1
    stats[-1]['fixed_arc_triangle_degree1_tables']=len(fixed_keys)
    if p==2:
        # Only the output leg uses the deferred t=d-2 scale. On the synthetic
        # channel all modified triangles/cubes can use three arc leaves
        # (plus the previously budgeted pivot); their changed arc values
        # are the only new stops. A 1-ordinary tag uses its fixed–fixed arc.
        is_syn=lambda q:q[0] in ('triangle','triangle_cube') and -1 in q[1]
        frontm=sum(k[0]==-1 for k in L)+sum(k[0]==-1 for k in R0)
        synthetic_low=Counter(idx(t[1]) for t in small if is_syn(t))
        front0=synthetic_low[0]+sum(-1 in k[1:3] for k in fixed_keys)
        stats[-1]['synthetic_frontier_extra_m']=frontm
        stats[-1]['synthetic_frontier_extra_fixed']=front0
        stats[-1]['synthetic_degree1_folded_orbits']=synthetic_low[1]
# Rebuild from unweighted source maps and conventional product weights to
# avoid assuming deferred-weight amortization survives the changed C DAG.
# E20 naive: 7*r0-d³+46d²+780d-23.  B60 adds at most d-17 in
# that model, including its transposition adjustment (see the proof note).
# Four additional deleted products save four transpose additions.
d=Symbol('d');r=Symbol('r');R0=7*(r+12*d+3)-d**3+46*d**2+780*d-23
bound=expand(R0+d-17-4+addm*(d-6)+add0)
deferred=expand(bound-(4*d*d-16*d+18)+frontm*(d-6)+front0)
out=dict(domain='d>=13',rank='R_LITA(2d)-60d-7',new_pivot_extra_m=addm,new_pivot_extra_fixed=add0,
         linear_non_deferred=str(bound),linear_deferred=str(deferred),added_weight_frontier_m=frontm,added_weight_frontier_fixed=front0,phase_ledgers=stats)
(HERE/'B60-E-DENSE-UNIFORM-COST.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
