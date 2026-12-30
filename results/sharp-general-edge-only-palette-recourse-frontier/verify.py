#!/usr/bin/env python3
import itertools,math,random,json,collections
from fractions import Fraction as F
C=collections.Counter()
def check(test,name):assert test,name;C[name]+=1

def incidence(ports,W):
    # Finite strong template from rotated equal-block partitions. Complete on
    # these small pools; the general proof uses the constant-D sparse existence.
    P=list(ports);W=list(W);n=len(P);assert len(W)%n==0;q=len(W)//n;E=set()
    for t in range(n):
        for i,u in enumerate(P):
            b=(t+i)%n;E.update(tuple(sorted((u,v))) for v in W[b*q:(b+1)*q])
    check(len(E)==len(P)*len(W),'literal_support_template_edges');return E

def support_probability():
    for L,J in ((4,2),(6,2),(6,3),(8,2),(8,4),(12,3),(12,4)):
        q=L//J;W=list(range(L));P=list(range(L,L+J));E=incidence(P,W)
        for k in range(1,L+1):
            for S in itertools.combinations(W,k):
                miss=[u for u in P if not any(tuple(sorted((u,v))) in E for v in S)]
                check(not miss,'actual_all_subset_support_property')
        for a in range(1,J+1):
            n=a*q
            for b in range(1,L):
                S=set(range(b));good=sum(not (set(U)&S) for U in itertools.combinations(W,n));den=math.comb(L,n)
                formula=F(math.comb(L-b,n) if L-b>=n else 0,den)
                check(F(good,den)==formula,'exact_empty_rectangle_hypergeometric')
                check(formula<=F(L-b,L)**n,'exact_without_replacement_rectangle_bound')
    # Actual finite k-port bundle colors from residual palettes; count distinct
    # new blocking colors at one adjacent chosen root using literal incidences.
    for k in range(2,6):
        for p in range(k,2*k+3):
            for j in range(1,(p-1)//(k-1)+1):
                old=(j-1)*(k-1);allowed=list(range(old,p));bs=list(itertools.combinations(allowed,k-1))
                for n in (2,3):
                    for bundle in itertools.combinations_with_replacement(bs,n):
                        cnt=collections.Counter(x for B in bundle for x in B)
                        check(sum(p*v>=n for v in cnt.values())>=k-1,'literal_new_block_label_counts')
                        check(all(x>=old for x in cnt),'actual_excluded_prior_labels')
                        if C['literal_new_block_label_counts']>240000:break
                    if C['literal_new_block_label_counts']>240000:break
                if C['literal_new_block_label_counts']>240000:break
            if C['literal_new_block_label_counts']>240000:break
        if C['literal_new_block_label_counts']>240000:break

def physical(k,p,m,seed,full):
    r=(p-1)//(k-1);L={j:m**(r-j+1) for j in range(1,r+1)};nr=k;n1=k**(r-1)*nr;nh=n1;nextid=nh;all_ports={};W1={};origin={};actual={};struct={};root_final={}
    for u in range(nh):
        W1[u]=list(range(nextid,nextid+(k-1)*L[1]));nextid+=len(W1[u])
        for w in W1[u]:origin[w]=u
        for j in range(2,r+1):
            for s in range((k**(j-2))**(k-1)):
                P=list(range(nextid,nextid+L[j]));nextid+=L[j];all_ports[u,j,s]=P
                for v in P:origin[v]=u
    owners={j:set() for j in range(1,r+1)};actualW={u:{1:[W1[u]]} for u in range(nh)};port_vertices=set(v for P in all_ports.values() for v in P)
    def add_owner(j,es):
        es=set(es)
        for h in owners:
            if h!=j:check(not (owners[h]&es),'literal_disjoint_level_edge_ownership')
        owners[j].update(es)
    def supports(u,l,W):
        for j in range(l+1,r+1):
            for ss in range((k**(j-2))**(k-1)):add_owner(l,incidence(all_ports[u,j,ss],W))
    for u in range(nh):
        for z in range(L[1]):
            group=W1[u][z*(k-1):(z+1)*(k-1)];add_owner(1,(tuple(sorted(e)) for e in itertools.combinations([u]+group,2)))
        supports(u,1,W1[u])
        # Targeted actual label fixture: each private bundle is block 1.
        for i,w in enumerate(W1[u]):actual[w]=i%(k-1)
    rng=random.Random(seed)
    groups=[{'roots':[u],'sides':{u:0},'rep':u,'cert':[W1[u]]} for u in range(nh)]
    for j in range(2,r+1):
        rng.shuffle(groups);new=[]
        for z in range(0,len(groups),k):
            children=groups[z:z+k];sides={};selected=tuple(g['rep'] for g in children);newrep=selected[0]
            for i,g in enumerate(children):
                perm=list(range(k));rng.shuffle(perm);old=g['sides'][g['rep']];pos=perm.index(i);perm[old],perm[pos]=perm[pos],perm[old]
                sides.update({u:perm[c] for u,c in g['sides'].items()})
            check(len({sides[u] for u in selected})==k,'actual_matching_rep_distinct_parts')
            # In proof every potential tuple is constructed; the targeted
            # actual color trajectory uses just the selected-tuple subgraph.
            combos=itertools.product(*(range(len(g['roots'])) for g in children))
            chosen=None
            for positions in combos:
                tu=tuple(g['roots'][t] for g,t in zip(children,positions))
                if len({sides[u] for u in tu})!=k or (not full and tu!=selected):continue
                pools=[]
                for i,u in enumerate(tu):
                    d=k**(j-2);slot=0
                    for t,z0 in enumerate(positions):
                        if t!=i:slot=slot*d+z0
                    pools.append(all_ports[u,j,slot]);check(len(pools[-1])==L[j],'literal_role_port_pool_lengths')
                for bundle in zip(*pools):
                    E={tuple(sorted(e)) for e in itertools.combinations(bundle,2)}|{tuple(sorted((u,w))) for i,u in enumerate(tu) for t,w in enumerate(bundle) if i!=t}
                    add_owner(j,E)
                for i,u in enumerate(tu):
                    W=list(itertools.chain.from_iterable(P for z,P in enumerate(pools) if z!=i));actualW[u].setdefault(j,[]).append(W);supports(u,j,W)
                    if tu==selected and i==0:chosen=W
                if tu==selected:
                    C['literal_matching_port_tuples']+=1
                    if not full:
                        # Each nonselected former rep stops at this level,
                        # hence receives one distinct color of the new block.
                        for i,u in enumerate(tu[1:]):root_final[u]=(j-1)*(k-1)+i
            check(chosen is not None,'actual_chosen_new_witness_bank');cert=children[0]['cert']+[chosen]
            new.append({'roots':list(itertools.chain.from_iterable(g['roots'] for g in children)),'sides':sides,'rep':newrep,'cert':cert})
        groups=new
    check(len(groups)==nr,'actual_constant_group_count')
    # All root structural colors chosen with fixed root order (top modules
    # separate). For full physical construction test structural outputs; for
    # targeted selected-tuple subgraph test all actual forbidden labels.
    for g in groups:
        u=g['rep'];q=g['sides'][u];perm=list(range(k));perm[q],perm[0]=perm[0],perm[q]
        for v,c in g['sides'].items():struct[v]=perm[c]
        if not full:root_final[u]=p-1
    check(len(struct)==nh,'literal_all_roots_have_parts')
    n=nextid;S=[-1]*n;A=[-1]*n
    for u in range(nh):S[u]=struct[u];A[u]=struct[u] if full else root_final[u]
    for u in range(nh):
        others=[c for c in range(k) if c!=S[u]]
        for z,w in enumerate(W1[u]):S[w]=others[z%(k-1)];A[w]=S[w] if full else actual[w]
        for j in range(2,r+1):
            for ss in range((k**(j-2))**(k-1)):
                for w in all_ports[u,j,ss]:S[w]=S[u];A[w]=A[u]
    check(all(0<=c<k for c in S),'actual_full_structural_parts')
    check(all(0<=c<p for c in A),'actual_palette_bound')
    E=set();steps=0
    for j in range(1,r+1):
        for a,b in sorted(owners[j]):
            check((a,b) not in E,'literal_physical_add_once');E.add((a,b));steps+=1
            check(S[a]!=S[b],'actual_structural_k_color_edge');check(A[a]!=A[b],'actual_physical_output_edge')
    if not full:
        for g in groups:
            u=g['rep'];check(A[u]==p-1 and len(g['cert'])==r,'literal_final_forbidden_label_count')
            for l,W in enumerate(g['cert']):
                cnt=collections.Counter(A[w] for w in W)
                check(set(cnt)==set(range(l*(k-1),(l+1)*(k-1))) and all(x==L[l+1] for x in cnt.values()),'actual_full_ordered_witness_chain')
                check(all(tuple(sorted((u,w))) in E for w in W),'literal_all_level_top_witness_edges')
    roots=[g['rep'] for g in groups];check(len({A[u] for u in roots})==1,'actual_top_equal_rep_colors');old=A[:]
    # One different actual color for each chosen root, by permuting all physical
    # vertices of each entirely separate top module. On the targeted subgraph,
    # k roots must use more than the residual palette, so actual old witness
    # vertices lose their forbidden color.
    target=list(range(k));
    for g,want in zip(groups,target):
        u=g['rep'];x=A[u];members=set(g['roots'])
        for v in range(n):
            if v in members or (v in origin and origin[v] in members):
                if A[v]==x:A[v]=want
                elif A[v]==want:A[v]=x
    probe={tuple(sorted(e)) for e in itertools.combinations(roots,2)}
    check(not (probe&E),'literal_top_probe_precondition');E|=probe;steps+=len(probe)
    for a,b in E:check(A[a]!=A[b],'actual_top_probe_output_edges')
    R=sum(x!=y for x,y in zip(old,A));check(R>=k-1,'actual_probe_nonzero_cost')
    if not full:
        changed=[g for g in groups if A[g['rep']]<r*(k-1)];check(bool(changed),'actual_probe_forbidden_root');g=changed[0];f=A[g['rep']];W=g['cert'][f//(k-1)];lost=sum(old[w]==f and A[w]!=f for w in W)
        check(lost==L[f//(k-1)+1] and R>=lost,'literal_top_forbidden_witness_loss')
    E-=probe;steps+=len(probe)
    for j in range(r,1,-1):
        E-=owners[j];steps+=len(owners[j]);expected=set().union(*(owners[l] for l in range(1,j)))
        check(E==expected,'actual_level_deletion_preserves_lower_support_edges')
    check(E==owners[1],'actual_permanent_graph_preserved');C['literal_physical_edge_updates']+=steps;C['literal_top_probe_recolors']+=R
    return {'k':k,'p':p,'m':m,'all_potential_tuples':full,'vertices':n,'physical_updates':steps,'probe_recolors':R}

def clocks():
    for k in range(2,7):
        for p in range(k,min(16,6*(k-1))):
            r=(p-1)//(k-1);check(1<=p-r*(k-1)<=k-1,'exact_final_residual_palette')
            for m in (2,3,4,8):
                T={j:m**(r-j) for j in range(1,r+1)};L={j:m*T[j] for j in range(1,r+1)}
                nr=k+1;n={j:k**(r-j)*nr for j in range(1,r+1)}
                for j in range(2,r+1):
                    check(n[j-1]==k*n[j] and T[j-1]==L[j],'integer_module_and_physical_clock_recursion')
                    check(L[j-1]==m*T[j-1] and L[j]==m*T[j],'exact_structural_and_direct_payment_scales')
                    for s in range(0,n[j]+1):check(n[j-1]-k*s>=0,'exact_unused_child_module_count')
                H=T[1]*m
                for j in range(1,r+1):check(H%T[j]==0 and T[j]*(H//T[j])==H,'integer_exceptional_epoch_length')
                check(L[1]==m**r,'exact_vertex_exponent')

def main():
    support_probability();clocks();tapes=[]
    for k,p,m in ((2,2,2),(2,3,3),(2,4,3),(2,5,2),(2,6,2),(3,3,2),(3,5,2),(3,6,2),(3,7,2),(4,7,2),(4,10,2)):
        for full in (True,False):tapes.append(physical(k,p,m,123+k*17+p,full))
    check(C['literal_matching_port_tuples']>0 and C['actual_full_ordered_witness_chain']>0 and C['literal_top_forbidden_witness_loss']>0 and C['actual_level_deletion_preserves_lower_support_edges']>0,'nonvacuity')
    print(json.dumps({'controls':dict(sorted(C.items())),'total_controls_and_counters':sum(C.values()),'physical_tapes':tapes},sort_keys=True,indent=2))
if __name__=='__main__':main()
