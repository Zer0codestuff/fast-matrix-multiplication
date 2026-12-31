#!/usr/bin/env python3
"""Exact finite probability and hom-density controls for stationary entropy bridges."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
from math import prod
import json

C=Counter()

def compare(a,b,name):
    assert a==b, name
    C[name]+=1

def sumv(xs):
    return sum(xs,F(0))

def coord(P,idx):
    out=defaultdict(F)
    for x,p in P.items():
        assert p>0
        out[tuple(x[i] for i in idx)]+=p
    return dict(out)

def same(A,B,name):
    for k in A.keys()|B.keys():
        compare(A.get(k,F(0)),B.get(k,F(0)),name)

def one(d):
    return {(x,):p for x,p in d.items()}

def proba_host(n,r,weights):
    raw={x:weights.get(tuple(sorted(x)),0) for x in product(range(n),repeat=r)}
    total=sum(raw.values())
    assert total>0
    H={x:F(v,total) for x,v in raw.items() if v}
    compare(sumv(H.values()),F(1),'host_mass')
    T=coord(H,(0,1,2))
    w=coord(T,(0,1))
    d={x[0]:p for x,p in coord(T,(0,)).items()}
    for i,j in combinations(range(r),2):
        same(coord(H,(i,j)),w,'host_pair_marginal')
    for i in range(r):
        same(coord(H,(i,)),one(d),'host_vertex_marginal')
    for x,y,z in product(range(n),repeat=3):
        v=T.get((x,y,z),0)
        compare(v,T.get((z,x,y),0),'triple_symmetry')
        compare(v,T.get((y,x,z),0),'triple_symmetry')
    return raw,total,H,T,w,d

def check_admissible(L,v,edges,w,d):
    compare(sumv(L.values()),F(1),'joint_mass')
    assert all(len(x)==v and p>0 for x,p in L.items())
    for i in range(v):
        same(coord(L,(i,)),one(d),'literal_vertex_marginal')
    for i,j in edges:
        same(coord(L,(i,j)),w,'literal_edge_marginal')

def stationary_paths(n,w,d,Lmax):
    trans={x:{y:w.get((x,y),0)/d[x] for y in range(n) if w.get((x,y),0)}
           for x in d}
    for x,ls in trans.items():
        compare(sumv(ls.values()),F(1),'transition_mass')
    P={0:one(d)}
    Q={}
    for j in range(1,Lmax+1):
        p={}
        for labels,v in P[j-1].items():
            for y,t in trans[labels[-1]].items():
                p[labels+(y,)]=v*t
        P[j]=p
        check_admissible(p,j+1,[(i,i+1) for i in range(j)],w,d)
        q=coord(p,(0,j))
        Q[j]=q
        for (x,y),v in q.items():
            compare(v,q.get((y,x),0),'endpoint_reversal')
        for labels,v in p.items():
            wd=prod(w[(labels[i],labels[i+1])]*n*n for i in range(j))
            dd=prod(d[labels[i]]*n for i in range(1,j))
            compare(v*n**(j+1),wd/dd,'path_density_product')
        if j>1:
            law={}
            ref={}
            for (x,y),v in Q[j-1].items():
                for z,t in trans[y].items():
                    law[(x,y,z)]=v*t
                    ref[(x,y,z)]=d[x]*d[y]*t
                    compare(law[(x,y,z)]/ref[(x,y,z)],
                            v/(d[x]*d[y]),'information_ratio_literal')
            same(coord(law,(0,2)),q,'endpoint_data_processing_projection')
            # The full product-stationary reference need not have the same support
            # as the law, so check it on all its positive mass cells.
            fullref={(x,y,z):px*py*t for x,px in d.items()
                     for y,py in d.items() for z,t in trans[y].items()}
            expected={(x,z):px*pz for x,px in d.items() for z,pz in d.items()}
            same(coord(fullref,(0,2)),expected,'endpoint_reference_projection')
            compare(sumv(fullref.values()),F(1),'endpoint_reference_mass')
    return P,Q,trans

def K_joint(n,T,w,d,Q,m):
    J={}
    for (u,x,y),h in T.items():
        for z in range(n):
            q=Q[m].get((u,z),0)
            if q:
                J[(u,x,y,z)]=h*q/d[u]
                compare(J[(u,x,y,z)]/(h/F(n)), q*n/d[u],
                        'triangle_smoothing_conditional_ratio')
    compare(sumv(J.values()),F(1),'triangle_joint_mass')
    same(coord(J,(0,1,2)),T,'triangle_original_projection')
    same(coord(J,(0,3)),Q[m],'triangle_walk_projection')
    ref={(u,x,y,z):h/F(n) for (u,x,y),h in T.items() for z in range(n)}
    same(coord(ref,(1,2,3)),{(x,y,z):h/F(n) for (x,y),h in w.items()
                           for z in range(n)},'triangle_reference_projection')
    K=coord(J,(1,2,3))
    same(coord(K,(0,1)),w,'K_original_edge')
    same(coord(K,(0,2)),Q[m+1],'K_first_long_endpoint')
    same(coord(K,(1,2)),Q[m+1],'K_second_long_endpoint')
    for i in range(3):
        same(coord(K,(i,)),one(d),'K_vertex_marginal')
    return K

def group_paths(P):
    out=defaultdict(list)
    for x,p in P.items():
        out[(x[0],x[-1])].append((x,p))
    return out

def cyc_edges(L):
    return [(i,(i+1)%L) for i in range(L)]

def even_law(n,w,d,P,Q,a):
    groups=group_paths(P[a])
    L={}
    for (x,y),q in Q[a].items():
        for p1,u in groups[x,y]:
            for p2,v in groups[x,y]:
                labels=p1+tuple(reversed(p2[1:-1]))
                prob=u*v/q
                assert len(labels)==2*a and labels not in L
                L[labels]=prob
                compare(prob*n**(2*a),
                        (u*n**(a+1))*(v*n**(a+1))/(q*n*n),
                        'even_bridge_density_product')
    check_admissible(L,2*a,cyc_edges(2*a),w,d)
    same(coord(L,tuple(range(a+1))),P[a],'even_first_literal_path')
    same(coord(L,(0,)+tuple(range(2*a-1,a-1,-1))),P[a],'even_second_literal_path')
    same(coord(L,(0,a)),Q[a],'even_shared_endpoint')
    return L

def odd_law(n,w,d,T,P,Q,m,K):
    j=m+1
    groups=group_paths(P[j])
    L={}
    for (x,y,z),k in K.items():
        for py,v in groups[y,z]:
            for px,u in groups[x,z]:
                labels=(x,)+py+tuple(reversed(px[1:-1]))
                vv=2*j+1
                prob=k*u*v/(Q[j][x,z]*Q[j][y,z])
                assert len(labels)==vv and labels not in L
                L[labels]=prob
                compare(prob*n**vv,
                        (k*n**3)*(u*n**(j+1))*(v*n**(j+1))/
                        (Q[j][x,z]*n*n*Q[j][y,z]*n*n),
                        'odd_bridge_density_product')
    check_admissible(L,2*j+1,cyc_edges(2*j+1),w,d)
    same(coord(L,(0,1,j+1)),K,'odd_original_triangle_walk_projection')
    same(coord(L,tuple(range(1,j+2))),P[j],'odd_first_literal_path')
    same(coord(L,(0,)+tuple(range(2*j,j,-1))),P[j],'odd_second_literal_path')
    return L

def grouped(P,s):
    out=defaultdict(list)
    for x,p in P.items():
        out[x[:s]].append((x,p))
    return out

def glue(n,w,d,L1,v1,e1,L2,v2,e2,s):
    assert s in (0,1,2)
    shared=coord(L1,tuple(range(s)))
    same(shared,coord(L2,tuple(range(s))),'join_shared_law')
    if s==2:
        assert (0,1) in e1 and (0,1) in e2
        same(shared,w,'join_shared_edge_law')
    elif s==1:
        same(shared,one(d),'join_shared_vertex_law')
    G1,G2=grouped(L1,s),grouped(L2,s)
    L={}
    for x,p in shared.items():
        for a,u in G1[x]:
            for b,v in G2[x]:
                labels=a+b[s:]
                p0=u*v/p
                assert labels not in L
                L[labels]=p0
                compare(p0*n**(v1+v2-s),(u*n**v1)*(v*n**v2)/(p*n**s),
                        'joined_density_product')
    reindex=lambda i:i if i<s else v1+i-s
    e=set(e1)|{(reindex(i),reindex(j)) for i,j in e2}
    compare(len(e),len(e1)+len(e2)-(s==2),'joined_edge_count')
    vv=v1+v2-s
    check_admissible(L,vv,sorted(e),w,d)
    same(coord(L,tuple(range(v1))),L1,'join_first_input_projection')
    same(coord(L,tuple(reindex(i) for i in range(v2))),L2,'join_second_input_projection')
    same(coord(L,tuple(range(s))),shared,'join_literal_shared_projection')
    return L,vv,sorted(e)

def raw_paths(n,w,maxj):
    # Literal finite path integrals, not a spectral or numerical routine.
    W={(x,y):v*n*n for (x,y),v in w.items()}
    S={1:W}
    for j in range(2,maxj+1):
        S[j]={(x,y):sumv(S[j-1].get((x,z),F(0))*W.get((z,y),F(0))/n
                         for z in range(n))
              for x,y in product(range(n),repeat=2)}
    return W,S

def density_formula(n,W,S,lengths,s):
    if s==0:
        return prod(sumv(S[L].get((x,x),0) for x in range(n))/n
                    for L in lengths)
    if s==1:
        return sumv(prod(S[L].get((x,x),0) for L in lengths)
                    for x in range(n))/n
    return sumv(W.get((x,y),0)*prod(S[L-1].get((x,y),0) for L in lengths)
                for x,y in product(range(n),repeat=2))/(n*n)

def literal_graph_density(n,W,v,edges):
    acc=F(0)
    for labels in product(range(n),repeat=v):
        C['literal_graph_assignments']+=1
        val=F(1)
        for i,j in edges:
            val*=W.get((labels[i],labels[j]),0)
            if not val:
                break
        acc+=val
    return acc/n**v

def literal_expansion_density(n,raw,r,v,edges):
    assert r==3 # full expansion literal bank uses two labels and arity three
    acc=0
    for labels in product(range(n),repeat=v+len(edges)):
        C['literal_expansion_assignments']+=1
        val=1
        for k,(i,j) in enumerate(edges):
            val*=raw[(labels[i],labels[j],labels[v+k])]
            if not val: break
        acc+=val
    return F(acc,n**(v+len(edges)))

def glue_pattern(lengths,s):
    v=lengths[0]
    E=set(cyc_edges(v))
    for L in lengths[1:]:
        ix=lambda i:i if i<s else v+i-s
        E|={(ix(i),ix(j)) for i,j in cyc_edges(L)}
        v+=L-s
    return v,sorted(E)

def run_host(n,r,weights,tag,full=False,deep=False,expand=False):
    raw,total,_,T,w,d=proba_host(n,r,weights)
    C['hosts']+=1
    maxm=5 if deep else 4
    P,Q,_=stationary_paths(n,w,d,maxm+1)
    K={m:K_joint(n,T,w,d,Q,m) for m in range(2,maxm+1)}
    W,S=raw_paths(n,w,2*maxm+3)
    patterns=[]
    # Distinct and repeated odd lengths; common-edge, common-vertex, disjoint.
    lens=[[4,7],[4,9],[4,7,9],[4,4,7,7],[6,9,11]]
    if deep:
        lens.extend([[4,7,9,11,13],[6,9,11,13],[8,11,13],
                     [4,4,7,7,9,9,11,13]])
    for ls in lens:
        for s in (0,1,2):
            f=density_formula(n,W,S,ls,s)
            compare(f>=1,True,'actual_hom_density_lower_bound')
            v,E=glue_pattern(ls,s)
            compare(len(E),sum(ls)-(len(ls)-1)*(s==2),'pattern_edge_count')
            patterns.append({'lengths':ls,'shared':s,'density':str(f)})
    if full:
        ev=even_law(n,w,d,P,Q,2)
        od=odd_law(n,w,d,T,P,Q,2,K[2])
        for s in (0,1,2):
            if n>2 and s!=2: continue
            L,v,E=glue(n,w,d,od,7,cyc_edges(7),ev,4,cyc_edges(4),s)
            # Direct full label enumeration for the base figure-eight/theta.
            observed=literal_graph_density(n,W,v,E)
            expected=density_formula(n,W,S,[7,4],s)
            compare(observed,expected,'literal_hom_density_agrees')
            if expand and s==2:
                p=F(total,n**3)
                actual=literal_expansion_density(n,raw,r,v,E)
                compare(actual,p**len(E)*expected,'literal_private_leaf_expansion')
                compare(actual>=p**len(E),True,'literal_expansion_sidorenko')
        if deep and n==2:
            # One C4 pays for TWO different odd lengths; build the actual
            # common-edge graph distribution, not just its density formula.
            od9=odd_law(n,w,d,T,P,Q,3,K[3])
            L,v,E=glue(n,w,d,od,7,cyc_edges(7),ev,4,cyc_edges(4),2)
            L,v,E=glue(n,w,d,L,v,E,od9,9,cyc_edges(9),2)
            compare(literal_graph_density(n,W,v,E),density_formula(n,W,S,[7,4,9],2),
                    'literal_distinct_length_density')
    return {'tag':tag,'n':n,'arity':r,'positive_degrees':len(d),
            'total_ordered_weight':total,'patterns':patterns}

def telescoping_controls():
    # Abstract exact nonnegative decreasing sequences, testing the finite
    # debit accounting for distinct indices and repeat counts.
    for seq in combinations_with_replacement(range(7),7):
        D=list(reversed(seq))
        for a in range(4):
            for subset_bits in range(1<<(6-a)):
                M=[j for j in range(a,6) if subset_bits>>(j-a)&1]
                pos=sum(max(0,D[j]-2*D[j+1]) for j in M)
                compare(pos<=D[a],True,'telescoping_distinct_debit')
                reps=[(j, 1+(j+a)%3) for j in M]
                q=max([r for _,r in reps],default=0)
                tot=sum(r*max(0,D[j]-2*D[j+1]) for j,r in reps)
                compare(tot<=q*D[a],True,'telescoping_multiset_debit')

def main():
    rows=[]
    keys=list(combinations_with_replacement(range(2),3))
    for vals in product(range(3),repeat=len(keys)):
        if not any(vals): continue
        tag='binary-'+''.join(map(str,vals))
        # One exact full private-leaf expansion on a nonregular weighted host.
        full=vals in ((1,1,1,1),(1,0,2,0),(0,1,0,1),(2,0,0,1))
        rows.append(run_host(2,3,dict(zip(keys,vals)),tag,full=full))
    rows.append(run_host(2,3,dict(zip(keys,(2,1,3,0))),'binary-nonregular-direct',
                         full=True,deep=True,expand=True))
    for r in (4,5):
        ks=list(combinations_with_replacement(range(2),r))
        for z in range(4):
            vals=[(3*i*i+5*i*z+z*z+1)%5 for i in range(len(ks))]
            rows.append(run_host(2,r,dict(zip(ks,vals)),f'arity-{r}-{z}',deep=z==0))
    ks=list(combinations(range(4),3))
    for bits in range(1,1<<len(ks)):
        vals=[int(bool(bits>>i&1)) for i in range(len(ks))]
        rows.append(run_host(4,3,dict(zip(ks,vals)),f'simple-4-{bits}'))
    rows.append(run_host(3,3,{(0,1,2):1},'single-simple-edge',full=True))
    ks=list(combinations_with_replacement(range(3),3))
    for z in range(5):
        weights={k:(sum((i+1)*v for i,v in enumerate(k))+z*z+(k[0]+1)*z)%5
                 for k in ks}
        rows.append(run_host(3,3,weights,f'weighted-3-{z}',full=z==0))
    telescoping_controls()
    print(json.dumps({'status':'ALL_EXACT_STATIONARY_ENTROPY_BRIDGE_CONTROLS_PASS',
                      'counts':dict(C),'total_checks':sum(C.values()),
                      'hosts':rows},sort_keys=True,indent=2))

if __name__=='__main__':
    main()
