#!/usr/bin/env python3
"""Finite literal face-incidence and supplied support identities only."""
from collections import Counter, defaultdict
from itertools import product, combinations
from math import comb
import json

C=Counter()

def powerset(s):
    z=tuple(sorted(s))
    for i in range(len(z)+1):
        for p in combinations(z,i):
            yield frozenset(p)

def facet_model(d,r,t,mode):
    cycles=[tuple(range(2*t*i,2*t*(i+1))) for i in range(r)]
    k=2*r*t+2*(d-2*r)
    factors=[]
    for v in cycles:
        factors.append([frozenset((v[i],v[(i+1)%len(v)])) for i in range(len(v))])
    for j in range(d-2*r):
        factors.append([frozenset((2*r*t+2*j,)),frozenset((2*r*t+2*j+1,))])
    F=[frozenset().union(*p) for p in product(*factors)]
    assert len(set(F))==len(F) and all(len(f)==d for f in F)
    S=[frozenset(p) for p in product(*[v[::2] for v in cycles])]
    assert len(S)==t**r and len(set(S))==len(S)
    chosen=S if mode==0 else S[::2] if mode==1 else S[:max(1,len(S)//3)]
    choice={s:k+i for i,s in enumerate(chosen)}
    old_faces=set(); new_faces=set(); new_facets=[]
    for f in F:
        local=list(powerset(f))
        old_faces.update(local)
        contain=[s for s in S if s<=f]
        assert len(contain)<=1
        C['original_facet_single_choice']+=1
        s=contain[0] if contain else None
        if s not in choice:
            new_facets.append(f)
        else:
            for i in sorted(s):
                new_facets.append((f-{i})|{choice[s]})
    assert len(set(new_facets))==len(new_facets)
    ridges=Counter()
    for f in new_facets:
        assert len(f)==d and len(f-frozenset(range(k)))<=1
        for i in f:
            ridges[f-{i}]+=1
            C['literal_ridge_incidence']+=1
        for T in powerset(f):
            new_faces.add(T)
            C['literal_face_visits']+=1
    assert all(v==2 for v in ridges.values())
    old_actual={f for f in new_faces if all(i<k for i in f)}
    old_expected={f for f in old_faces if not any(s<=f for s in chosen)}
    assert old_actual==old_expected
    C['old_face_retention']+=len(old_faces)
    E={f for f in old_faces if len(f)==2}
    for s,w in choice.items():
        N={u for u in range(k) if s|{u} in old_faces}
        actual_N={u for u in range(k) if frozenset((u,w)) in new_faces}
        assert N==actual_N
        for T in powerset(N):
            clique=all(frozenset(p) in E for p in combinations(T,2))
            expected=clique and not s<=T
            assert ((T|{w}) in new_faces)==expected
            C['literal_new_vertex_link_guard']+=1
        assert s not in new_faces and all(s-{x} in new_faces for x in s)
        C['literal_subdivided_missing_faces']+=1
    for a,b in combinations(choice.values(),2):
        assert frozenset((a,b)) not in new_faces
        C['new_vertex_independence']+=1
    return {'d':d,'r':r,'t':t,'mode':mode,'old_vertices':k,'new_vertices':len(chosen),'facets':len(new_facets)}

examples=[]
for d in range(4,9):
    for r in range(2,d//2+1):
        for t in (2,3):
            for mode in (0,1,2):
                examples.append(facet_model(d,r,t,mode))

# Explicit cross-polytope faces and their known outward support formulae.
# Vertices scaled to common positive integer denominator D=4*r*r.
# No facet discovery, affine fitting, convex hull, or numeric geometry.
for d in range(4,9):
  for r in range(2,d//2+1):
    signs=list(product((-1,1),repeat=r)); D=4*r*r; a=4*r+1;b=3*r+1
    U={(j,s):tuple(D*s if i==j else 0 for i in range(d)) for j in range(d) for s in (-1,1)}
    W={S:tuple(a*S[i] if i<r else 0 for i in range(d)) for S in signs}
    for chosen in (set(signs),set(signs[::2]),set(signs[:1])):
      # Old facet sets are all signed coordinate bases. The literal support
      # normal is sigma if untouched, otherwise a*sigma with one b*sigma.
      pts=dict(U);pts.update({('w',S):W[S] for S in chosen})
      for sigma in product((-1,1),repeat=d):
        F={(j,sigma[j]) for j in range(d)}; S=sigma[:r]
        cases=[(sigma,D,F)] if S not in chosen else [
          (tuple((b if i==j else a)*sigma[i] for i in range(d)),D*a,
           (F-{(j,sigma[j])})|{('w',S)}) for j in range(r)]
        for ell,h,E in cases:
          eq=set()
          for key,v in pts.items():
            z=sum(x*y for x,y in zip(ell,v)); assert z<=h
            if z==h:eq.add(key)
            C['literal_integer_support_inequality']+=1
          assert eq==E
          C['literal_supplied_facet_support']+=1
      # Nonzero integral functionals test the strict visibility invariant
      # and common support cone for every selected missing face.
      for ell in product((-2,-1,0,1,2) if d<=5 else (-2,0,2),repeat=d):
        if not any(ell):continue
        h=D*max(map(abs,ell))
        above=[S for S in chosen if sum(x*y for x,y in zip(ell,W[S]))>h]
        assert len(above)<=1
        C['literal_visibility_direction']+=1
        for S in chosen:
          if all(D*ell[j]*S[j]==h for j in range(r)):
            assert above==[S]
            C['literal_support_cone_association']+=1

# Exact all-order surplus and rounding, no approximate roots.
for d in range(4,15):
    for q in range(2,d+2):
        r=min(q,d//2)
        for t in range(2,80):
            k=2*r*t+2*(d-2*r)
            for n in ((t-1)**r+1,t**r):
                if n>=k:
                    assert (t-1)**r<n<=t**r and 0<=n-k<=t**r
                    C['integer_all_order_guard']+=1
            assert t**r<=sum(comb(k,j) for j in range(2,min(q,k)+1))
            C['binomial_capacity_guard']+=1

print(json.dumps({'checks':dict(sorted(C.items())),'examples':examples},indent=2,sort_keys=True))
