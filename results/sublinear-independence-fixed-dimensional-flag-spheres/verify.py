#!/usr/bin/env python3
"""Exact finite incidence checks for the stated abstract complexes only."""
from itertools import combinations
from collections import Counter
import json

def edge(u,v): return tuple(sorted((u,v)))
def cyc(k): return k,[edge(i,(i+1)%k) for i in range(k)]
def subdiv_base(q, length):
    E=[]; w=q
    for a,b in combinations(range(q),2):
        pts=[a]+list(range(w,w+length-1))+[b]
        w+=length-1
        E.extend(edge(x,y) for x,y in zip(pts,pts[1:]))
    return w,E
def allfaces(tets):
    return [set(tuple(x) for t in tets for x in combinations(t,k)) for k in range(5)]
def orientation_sign(xs):
    return (-1)**sum(xs[i]>xs[j] for i in range(len(xs)) for j in range(i+1,len(xs)))
def check(n,E,ms):
    neigh=[[] for _ in range(n)]
    for v,w in E: neigh[v].append(w);neigh[w].append(v)
    for j in range(n):
        neigh[j].sort(reverse=(j%2==1))
        assert len(neigh[j])>=2
    P=[];t=0
    for m in ms: P.append(list(range(t,t+m+2)));t+=m+2
    V=set(range(t)); ends={x for Pj in P for x in (Pj[0],Pj[-1])}
    pe=[list(zip(p,p[1:])) for p in P]
    sp=[[(P[u][-1],P[w][0]) for u,w in zip(ns,ns[1:]+ns[:1])] for ns in neigh]
    adj={x:set() for x in V}
    ed={edge(x,y) for es in pe for x,y in es}
    ed|={edge(x,y) for v,w in E for x in P[v] for y in P[w]}
    ed|={edge(x,y) for ss in sp for x,y in ss}
    for x,y in ed:adj[x].add(y);adj[y].add(x)
    ot={}
    for v,w in E:
        for a,b in pe[v]:
            for c,d in pe[w]:
                xs=(a,b,c,d);key=tuple(sorted(xs));assert key not in ot
                ot[key]=orientation_sign(xs)
    for v in range(n):
        for a,b in pe[v]:
            for c,d in sp[v]:
                xs=(a,b,c,d);key=tuple(sorted(xs));assert key not in ot
                ot[key]=orientation_sign(xs)
    fs=allfaces(ot)
    assert fs[2]==ed
    # Compare independently generated local common-neighborhood cliques.
    actual3={tuple(sorted((x,y,z))) for x,y in ed for z in adj[x]&adj[y] if y<z}
    assert actual3==fs[3]
    actual4={(*f,w) for f in actual3 for w in set.intersection(*(adj[x] for x in f)) if f[-1]<w}
    assert actual4==fs[4]
    assert all(not set.intersection(*(adj[x] for x in f)) for f in actual4)
    oc=Counter();bc=Counter()
    for f,sign in ot.items():
        for i in range(4):
            ridge=f[:i]+f[i+1:]
            oc[ridge]+=sign*((-1)**i)
            bc[ridge]+=1
    assert all(bc[f] in (1,2) and (abs(oc[f])==1 if bc[f]==1 else oc[f]==0) for f in bc)
    bdtris={f for f,k in bc.items() if k==1}
    assert bdtris=={f for f in fs[3] if set(f)<=ends}
    bdfs=allfaces(bdtris)
    assert bdfs[1]=={(x,) for x in ends}
    assert bdfs[2]=={f for f in fs[2] if set(f)<=ends}
    lkchecks=0
    for v in range(n):
        cycleedges={edge(x,y) for u in neigh[v] for x,y in pe[u]}|{edge(x,y) for x,y in sp[v]}
        cv={x for u in neigh[v] for x in P[u]}
        assert all(sum(x in e for e in cycleedges)==2 for x in cv)
        for j,x in enumerate(P[v]):
            expected=set()
            if 0<j<len(P[v])-1:
                for p in (P[v][j-1],P[v][j+1]):
                    expected|={tuple(sorted((p,*f))) for f in cycleedges}
            else:
                p=P[v][1 if j==0 else -2]
                expected|={tuple(sorted((p,*f))) for f in cycleedges}
                zz=[]
                for u in neigh[v]:
                    ns=neigh[u];idx=ns.index(v)
                    w=ns[(idx-1 if j==0 else idx+1)%len(ns)]
                    z=P[w][-1 if j==0 else 0];zz.append(z)
                    expected|={tuple(sorted((z,*f))) for f in pe[u]}
                assert len(set(zz))==len(zz)
            actual={tuple(y for y in f if y!=x) for f in fs[4] if x in f}
            assert actual==expected
            lkchecks+=len(expected)
    # All facets intersect the full interior complex (unit-path version is H).
    assert all(set(f)-ends for f in fs[4])
    if set(ms)=={1}:
        interiors={v:P[v][1] for v in range(n)}
        assert {f for f in ed if set(f).isdisjoint(ends)}=={edge(interiors[v],interiors[w]) for v,w in E}
        assert not any(set(f).isdisjoint(ends) for f in fs[3])
    return {"core_vertices":n,"vertices":t,"edges":len(ed),"triangles":len(fs[3]),"tetrahedra":len(fs[4]),"boundary_faces":len(bdtris),"link_incidence_checks":lkchecks,"boundary_euler":len(ends)-len(bdfs[2])+len(bdtris)}

def main():
    cases=[]
    for n,E in [cyc(6),cyc(7),cyc(10),subdiv_base(4,2),subdiv_base(4,3),subdiv_base(5,2),subdiv_base(6,2)]:
        for k in range(1,5):
            ms=[1]*n if k==1 else [k+(i%3) for i in range(n)]
            row=check(n,E,ms)
            assert row["boundary_euler"]==2-2*(len(E)-n+1)
            cases.append(row)
    print(json.dumps({"cases":cases,"num_cases":len(cases),"total_tetrahedra":sum(c["tetrahedra"] for c in cases),"total_link_incidence_checks":sum(c["link_incidence_checks"] for c in cases)},sort_keys=True,indent=2))
if __name__=="__main__":main()
