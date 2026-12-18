"""Small-specialization audit of E20's uniform dense pair relation, independently from D's sum-fill layer."""
from collections import Counter, defaultdict
from functools import lru_cache as memo
from itertools import permutations, product
from pathlib import Path
import json
import sympy as sp
from flint import fmpq
import audit_E_pairmerge_symbolic as A
from audit_E27_global_symbolic import column, visible, canon
from audit_E_partial_C17 import S,E,D,tagify

def tag(v): return v[0],tuple(v[1]),v[2]
def orbit(t):
    typ,u,r=t
    def rep(v):
        z={};return tuple(i if i<6 else z.setdefault(i,6+len(z)) for i in v)
    v=rep(u)
    if typ=='triangle_cube':
        v=min(rep(u[k:]+u[:k]) for k in range(len(u)))
    return typ,v,r

def main():
    dense=json.loads((E/'dense-global-pivot-symbolic-relation.json').read_text())
    sparse=json.loads((D/'audit_E27_global_symbolic_result.json').read_text())
    marked=json.loads((E/'marked-symbolic-relations.json').read_text())
    dn={tag(t):S.K.from_expr(sp.sympify(s)) for t,s in dense['relation']}
    assert len(dn)==len({orbit(t) for t in dn})==436 and all(dn.values())
    x=sp.Symbol('m')
    poles=set()
    for c in dn.values():
        u=sp.Poly(c.denom.as_expr(),x,domain=sp.QQ)
        for q,_ in u.factor_list()[1]:
            z=q.monic().as_expr()
            assert z in (x+4,x+5)
            poles.add(str(z))
    p=tag(dense['pivot'])
    q=tag(sparse['pivot'])
    r=set(orbit(tag(t['pivot'])) for t in marked)
    pivots={p,q}|r
    assert len(pivots)==4 and dn[p]==S.one
    assert set(map(orbit,dn))&pivots=={p}
    assert p not in {tag(t) for t,_ in sparse['relation']}
    assert all(p not in {tag(t) for t,_ in a['relation']} for a in marked)
    alive=set(map(orbit,dn))
    assert not alive & {orbit(t) for t in A.prior|A.B}
    # The emitter names the retained tag "src=L", removed tag "dst=R".
    retained={orbit(a['src']) for a in A.rows}
    removed={orbit(a['dst']) for a in A.rows}
    assert not removed & retained and not pivots & (removed|retained) and not alive&removed
    assert len(alive&retained)==7
    prior_pivot_support=[{orbit(tag(k)) for k,_ in sparse['relation']},*(
      {orbit(tag(k)) for k,_ in a['relation']} for a in marked)]
    assert not set.union(*prior_pivot_support)&removed
    assert all(r0['factor']==1 for r0 in json.loads((E/'partial-a2-merge-certificate-e12.json').read_text())['steps'])
    data={}
    out=dict(pivot=p,pole_factors=sorted(poles),disjoint_pivots=sorted(pivots),zero_prior_kills_intersection=True,
             e16_retained_overlap=sorted(alive&retained),e16_removed_overlap=[],dense_support_after_merges=len(dn),
             small_specializations_direct_exact=data)
    (D/'audit_E20_dense_drop_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='small_specializations_direct_exact'},flush=True)
    for m in (0,1):
        q0=direct(m,dn,p)
        data[m]=q0
        print(m,q0,flush=True)
        (D/'audit_E20_dense_drop_result.json').write_text(json.dumps(out,indent=2)+'\n')


def q(v,n):
    r=S.eval_at(v,n)
    return fmpq(int(r.numerator),int(r.denominator))

def distinct_expansion(t,m):
    typ,v,r=t
    V=sorted(S.vs(*v))
    seen=set()
    for z in permutations(range(6,6+m),len(V)):
        lam=dict(zip(V,z))
        w=tuple(lam.get(i,i) for i in v)
        if typ=='triangle_cube':w=min(w[k:]+w[:k] for k in range(len(w)))
        a=typ,w,r
        if a in seen:continue
        seen.add(a);yield a

def direct(m,dn,pivot):
    cc={ax:[w for w in visible(ax) if w[1]<6+m] for ax in range(3)}
    zero=fmpq(0)
    Z=defaultdict(fmpq)
    base=[{14:-1,16:-1},{14:1}], [{15:1},{15:1}], [{15:1,23:1},{15:1}]
    def vals(f,t):
        out=[]
        for a,b in product(cc[f],cc[(f+1)%3]):
            if t[0]=='C17':
                v=sum((c*S.co(6,f,('boundary',(2,),k),a,b) for k,c in base[t[2]][f//2].items()),S.zero)
            else:
                v=A.val(f,t,a,b)
            if v:
                vv=q(v,m)
                if vv: out.append((a,b,vv))
        return out
    n=0;p_terms=None
    for t,w in dn.items():
        w=q(w,m)
        if not w:continue
        for tt in distinct_expansion(t,m):
            n+=1
            L,R=vals(2,tt),vals(0,tt)
            if t==pivot:p_terms=[len(L),len(R)]
            for a,b,x in L:
                z=w*x
                for c,d,y in R:Z[a,b,c,d]+=z*y
    assert p_terms is not None and min(p_terms)>0
    assert not any(Z.values()), (m,sum(bool(v) for v in Z.values()),next(((k,str(v)) for k,v in Z.items() if v),None))
    return dict(concrete_source_terms=n,paired_rows_zero=len(Z),pivot_pair_factor_support=p_terms)
if __name__=='__main__':main()
