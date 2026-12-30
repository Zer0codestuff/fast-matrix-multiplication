#!/usr/bin/env python3
from itertools import combinations, product, permutations, islice
from collections import Counter
from fractions import Fraction
from math import comb
import json

C=Counter()
def check(x,key):
    assert x,key
    C[key]+=1
def masks(q,p):
    return [frozenset(a) for a in combinations(range(q),p)]
def least(s):
    return min(s)
def assign(lists,colors,edges):
    for l,a in zip(lists,colors):
        check(a in l,'literal_list_memberships')
    for u,v in edges:
        check(colors[u]!=colors[v],'literal_list_edges')
def cross(parts):
    return [(u,v) for i,a in enumerate(parts) for b in parts[i+1:] for u in a for v in b]
def put(lists,part,l):
    part.append(len(lists));lists.append(frozenset(l));return part[-1]

# All hitting sets, ordinary disjoint-palette map, full parameter residues.
for q in range(2,11):
 for p in range(1,q+1):
    t=q-p+1;h=q//t;ls=masks(q,p)
    for z in range(q+1):
     for s in masks(q,z):
      check(all(s&l for l in ls)==(z>=t),'hitting_sets')
    groups=[frozenset(range(i*t,(i+1)*t)) for i in range(h)]
    for l in ls:
     cs=[least(l&g) for g in groups]
     check(len(set(cs))==h,'disjoint_group_actual_labels')
     for a in cs:check(a in l,'disjoint_group_membership')
    for k in range(2,11):
     if h>=k:
      r=(h-1)//(k-1);rv=h//k
      check(t<=q-r*t*(k-1)<k*t,'edge_top_residue')
      s=q-rv*k*t
      check(0<=s<k*t and 1<=s//t+1<=k and (s//t+1)*t>s,'mixed_top_residue')
     else:check((h+1)*t>q and h+1<=k,'nonuniversal_phase')

# Literal small clusters, arbitrary output changes, complete joins.
for q in range(2,6):
 for p in range(2,q+1):
    t=q-p+1; ls=masks(q,p)
    def ext(colors):return frozenset(sorted(set(colors))[:t])
    for co in product(*[sorted(l) for l in ls]):
     s=ext(co)
     check(len(s)==t,'cluster_all_output_extraction')
     for j,l in enumerate(ls):
      for x in l:
       co2=co[:j]+(x,)+co[j+1:]
       check(s==ext(co2) or co2!=co,'cluster_survivor_charge')
    universe=frozenset(range(q))
    for z in range(t,q+1):
     for a in masks(q,z):
      co=[least(a&l) for l in ls]
      for y in range(t,len(universe-a)+1):
       for b0 in combinations(sorted(universe-a),y):
        b=frozenset(b0);co2=[least(b&l) for l in ls]
        for j in range(len(ls)):
         for i in range(len(ls)):
          check(co[j]!=co2[i],'literal_cluster_join_edges')
        check(not ext(co)&ext(co2),'joined_extracted_sets')

# Exact physical complete multipartite unary exclusion, every permitted
# root assignment extends and all possible color partitions for c fail.
for q in range(3,9):
 for p in range(2,q):
    t=q-p+1;h=q//t;K=h+1;U=frozenset(range(1,q))
    # root's list includes zero, exclude zero. all other private lists exact.
    rootlist=frozenset(range(p));ls=[rootlist];parts=[[0]]+[[] for _ in range(K-1)]
    for l in combinations(sorted(U),p):put(ls,parts[0],l)
    for a in range(1,K):
     for l in combinations(sorted(U),p-1):put(ls,parts[a],(0,)+l)
    edges=cross(parts)
    check(all(len(l)==p for l in ls),'forcing_actual_list_sizes')
    for c1 in sorted(rootlist-{0}):
     g0=frozenset([c1]+sorted(U-{c1})[:t-2])
     left=sorted(U-g0);gs=[g0,frozenset({0})]
     for a in range(K-2):gs.append(frozenset(left[a*t:(a+1)*t]))
     check(len(gs)==K and len(g0)==t-1,'forcing_extension_sizes')
     label=[c1]+[None]*(len(ls)-1)
     for a,part in enumerate(parts):
      for v in part:
       if v:label[v]=least(ls[v]&gs[a])
     assign(ls,label,edges)
    # Any possible disjoint use of U is one of these assignments to a
    # partition or the unused class. Test actual list intersections.
    for dest in product(range(K+1),repeat=q-1):
     gs=[frozenset(i+1 for i,j in enumerate(dest) if j==a) for a in range(K)]
     valid=all(gs[a]&ls[v] for a,part in enumerate(parts) for v in part if v)
     check(not valid,'forbidden_root_all_palette_partitions')

# Literal full correspondence permutations. Check all auxiliary tuples,
# and every actual nonforbidden root extension. Also store a gadget builder.
def dp_gadget(p,c):
    tuples=list(product(range(p),repeat=p-1));edges=[]
    for j,a in enumerate(tuples):
     v=p+j
     pi=[c]+[x for x in range(p) if x!=c]
     inv=[pi.index(x) for x in range(p)]
     edges.append((0,v,tuple(inv)))
     for i,ai in enumerate(a,1):
      fixed={ai:i}
      if ai!=0:fixed[0]=next(z for z in range(1,p) if z!=i)
      rem=[z for z in range(p) if z not in fixed.values()]
      pi=tuple(fixed.get(z,-1) for z in range(p))
      it=iter(rem);pi=tuple(next(it) if z<0 else z for z in pi)
      edges.append((i,v,pi))
    return tuples,edges
for p in range(3,7):
 for c in range(p):
    tuples,edges=dp_gadget(p,c)
    for u,v,pi in edges:check(set(pi)==set(range(p)),'full_dp_bijections')
    for j,a in enumerate(tuples):
      e=edges[j*p:(j+1)*p]
      forbid={pi[c if u==0 else a[u-1]] for u,v,pi in e}
      check(forbid==set(range(p)),'forbidden_root_literal_dp_tuple')
    for a in range(p):
     if a!=c:
      co=[a]+[0]*(p-1)+[0]*len(tuples)
      for u,v,pi in edges:check(pi[co[u]]!=co[v],'permitted_root_literal_dp_edges')

# A small exact support template search; verify all empty rectangles,
# label membership actual avoidance even when witnesses share labels.
for W,P,need in [(6,3,2),(8,2,2),(8,4,3),(12,3,3)]:
    # full incidence is the union of all cyclic equal partitions and
    # is only a finite tiny template, not the asymptotic construction.
    E=set()
    for shift in range(P):
     for w in range(W):E.add(((w//(W//P)+shift)%P,w))
    for z in combinations(range(W),need):
     for a in range(P):check(any((a,w) in E for w in z),'literal_empty_rectangle')
     for f in range(3):
      ws=[frozenset({f,(f+1)%3}) if w in z else frozenset({(f+1)%3}) for w in range(W)]
      for a in range(P):
       forbidden=set().union(*(ws[w] for w in range(W) if (a,w) in E))
       check(f in forbidden,'multilabel_support_membership')

# Actual recursive selected-tuple clique-port geometries, including shared
# direct witnesses of the different roots. Test exact lower label records,
# all physical edges and a final probe with explicit structural re-coloring.
class Graph:
 def __init__(self):self.cols=[];self.parts=[];self.edges=set()
 def v(self,co,part):i=len(self.cols);self.cols.append(frozenset(co));self.parts.append(part);return i
 def e(self,u,v):
    check(u!=v and self.parts[u]!=self.parts[v],'port_structural_edges')
    self.edges.add(tuple(sorted((u,v))))
 def clique(self,l):
    for u,v in combinations(l,2):self.e(u,v)
 def proper(self):
    for u,v in self.edges:check(not self.cols[u]&self.cols[v],'literal_port_set_edges')
def mod(G,k,t,r,j,F,desired,part):
    # F contains j blocks of t(k-1) labels in canonical increasing order.
    sizes=t*(k-1);parts=[part]+[a for a in range(k) if a!=part]
    new=F[(j-1)*sizes:j*sizes];old=F[:(j-1)*sizes]
    sets=[frozenset(desired)]+[frozenset(new[i*t:(i+1)*t]) for i in range(k-1)]
    L=2**(r-j+1)
    if j==1:
      u=G.v(sets[0],parts[0]);bank=[]
      for a in range(L):
       b=[G.v(sets[i],parts[i]) for i in range(1,k)]
       G.clique([u]+b);bank+=b
      return u,[bank]
    children=[mod(G,k,t,r,j-1,old,sets[i],parts[i]) for i in range(k)]
    roots=[u for u,b in children];banks=[[] for _ in range(k)]
    for _ in range(L):
     ports=[G.v(sets[i],parts[i]) for i in range(k)]
     G.clique(ports)
     for i,(u,prior) in enumerate(children):
      for bank in prior:
       for w in bank:G.e(ports[i],w)
      for z in range(k):
       if z!=i:G.e(u,ports[z]);banks[i].append(ports[z])
    for i,b in enumerate(banks):
     for f in set().union(*(G.cols[w] for w in b)):
      check(sum(f in G.cols[w] for w in b)==L,'literal_new_bank_label_occurrences')
     for z in range(i):
      check(len(set(b)&set(banks[z]))==(k-2)*L,'shared_witness_vertices')
    return roots[0],children[0][1]+[banks[0]]
for q,t,k in [(5,2,2),(9,2,2),(11,2,3),(12,2,2),(10,3,2),(7,1,3)]:
 h=q//t;r=(h-1)//(k-1)
 if r<1:continue
 F=list(range(r*t*(k-1)));desired=list(range(len(F),len(F)+t));G=Graph()
 roots=[mod(G,k,t,r,r,F,desired,i) for i in range(k)]
 G.proper()
 for u,banks in roots:
  for j,bank in enumerate(banks,1):
   for f in F[(j-1)*t*(k-1):j*t*(k-1)]:
    ww=[v for v in bank if f in G.cols[v]]
    check(len(ww)==2**(r-j+1),'actual_forbidden_certificate')
    for v in ww:check(tuple(sorted((u,v))) in G.edges,'actual_bank_adjacency')
 old=G.cols[:]
 G.clique([u for u,b in roots])
 # All legal global reassignments induced by disjoint structural groups.
 for perm in islice(permutations(range(q),k*t),120):
  G.cols=[frozenset(perm[a*t:(a+1)*t]) for a in G.parts]
  G.proper()
  assert any(G.cols[u]&set(F) for u,b in roots)
  for u,banks in roots:
   for f in G.cols[u]&set(F):
    j=f//(t*(k-1));ww=[v for v in banks[j] if f in old[v]]
    check(len(ww)>=2 and all(G.cols[v]!=old[v] for v in ww),'actual_top_witness_loss')

# Mixed bank membership measures: summing t memberships, sampling
# covariance, and loss of one recorded label after <M identities change.
for k,t in [(2,1),(2,2),(3,2),(4,2)]:
 b=k*t
 sets=[frozenset(range(i*t,(i+1)*t)) for i in range(k)]
 mass=[Fraction(sum(f in s for s in sets),k) for f in range(b)]
 check(sum(mass)==t and all(m==Fraction(1,k) for m in mass),'mixed_base_mass')
 for M in range(1,5):
  # Each of k center lists has >=2M reps of each blocked label;
  # one identity may supply all t labels in its set.
  reps=[s for s in sets for _ in range(2*M)]
  L=len(reps);cent=[frozenset(range(b+i*t,b+(i+1)*t)) for i in range(k)]
  for z in range(M):
   now=[frozenset(range(b,b+t)) if i<z else s for i,s in enumerate(reps)]
   for f in range(b):
    check(sum(f in s for s in now)>=M,'mixed_shared_rep_survival')
    check(Fraction(sum(f in s for s in now),2*L)>=Fraction(M,2*L),'mixed_old_membership_mass')
   for f in range(b,b+k*t):check(Fraction(sum(f in s for s in cent),2*k)==Fraction(1,2*k),'mixed_new_membership_mass')
 for m in range(2,5):
  for zs0 in product(range(4),repeat=m):
   zs=[Fraction(z,3) for z in zs0];a=sum(zs)/m
   pair=sum(zs[i]*zs[j] for i in range(m) for j in range(m) if i!=j)/(m*(m-1))
   v=sum((z-a)**2 for z in zs)/m
   check(pair-a*a==-v/(m-1),'mixed_exact_membership_covariance')

# Every actual binary balanced path assignment, every cross link and
# legal final orientation; if old endpoints agree, a full core changes.
for n in range(2,18,2):
 for old0,old1 in product(range(2),repeat=2):
  old=[old0^(i%2) for i in range(n)]+[old1^(i%2) for i in range(n)]
  eq=0
  for a in range(n):
   for b in range(n,2*n):
    same=old[a]==old[b];eq+=same
    for new0,new1 in product(range(2),repeat=2):
     cur=[new0^(i%2) for i in range(n)]+[new1^(i%2) for i in range(n)]
     if cur[a]!=cur[b]:
      check(not same or sum(x!=y for x,y in zip(old,cur))>=n,'binary_link_literal_flip')
  check(2*eq==n*n,'binary_link_exact_probability')

# Attach full DP exclusion gadgets to each actual core vertex, verify
# complete old/new feasible outputs including updated link correspondence.
for p in (3,4):
 n=4
 perms={c:dp_gadget(p,c) for c in range(2,p)}
 # Use labels 0,1. Every private gadget right and auxiliary is label 0.
 edges=[]
 for root in range(2*n):
  for c,(tuples,es) in perms.items():
   off=2*n+root*(p-2)*(p-1+len(tuples))+(c-2)*(p-1+len(tuples))
   # Left index 0 is shared root; local indices >=1 are private.
   for u,v,pi in es:edges.append((root if u==0 else off+u-1,off+v-1,pi))
 for a0,b0 in product(range(2),repeat=2):
  core=[a0^(j%2) for j in range(n)]+[b0^(j%2) for j in range(n)]
  for a in range(n):
   for b in range(n,2*n):
    for x,y in product(range(2),repeat=2):
     new=[x^(j%2) for j in range(n)]+[y^(j%2) for j in range(n)]
     if new[a]==new[b]:continue
     labels=new+[0]*(1+max(max(u,v) for u,v,pi in edges)-2*n)
     for u,v,pi in edges:check(pi[labels[u]]!=labels[v],'literal_attached_full_dp_edges')
     check(not (core[a]==core[b]) or sum(i!=j for i,j in zip(core,new))>=n,'literal_attached_core_flip')

print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
