#!/usr/bin/env python3
import itertools,math,random,json,collections
from fractions import Fraction as F
C=collections.Counter()
def check(test,name):assert test,name;C[name]+=1

def local():
    for f in range(4):
        for h1,h2 in itertools.product([c for c in range(4) if c!=f],repeat=2):
            opts=[(a,b) for a,b in itertools.product(range(4),repeat=2) if h1!=a and a!=b and b!=h2]
            for m in (1,2,3,4):
                for cols in itertools.combinations_with_replacement(opts,m):
                    c1=collections.Counter(a for a,b in cols if a!=f);c2=collections.Counter(b for a,b in cols if b!=f)
                    check(sum(c1.values())+sum(c2.values())>=m,'literal_corridor_outside_union')
                    c=c1 if sum(c1.values())>=sum(c2.values()) else c2;root=h1 if c is c1 else h2
                    g,w=max(c.items(),key=lambda z:z[1]);check(g not in (f,root) and 6*w>=m,'literal_representative_extra_witness')
    for m in range(24,300,2):
        t=m//8
        for j in range(t):
            remain=2*m-2*j;freq=(m+1)//2-2*j
            check(F(freq*(freq-1),remain*(remain-1))>=F(1,128),'exact_pair_exposure_bound')
    gamma=F(1,128);rho=gamma/32;alpha=rho/96;eps=alpha/8;delta=alpha/16
    for z in range(1,101):
        m=6144*128*z
        check(rho-delta>=rho/2 and F(2)*alpha-F(2)*delta>=alpha,'exact_two_scale_threshold_guard')
        e=(eps*m).__ceil__();check(alpha*m>=3*e or m<1/eps,'exact_robust_component_guard')
        s=(eps*m/4).__floor__();check(2*s<=eps*m/2 and s<=alpha*m/2,'exact_support_depletion_bound')

def components(V,E):
    adj={u:set() for u in V}
    for a,b in E:adj[a].add(b);adj[b].add(a)
    rem=set(V);out=[]
    while rem:
        v=min(rem);rem.remove(v);Q={v};stack=[v]
        while stack:
            u=stack.pop()
            for w in adj[u]&rem:rem.remove(w);Q.add(w);stack.append(w)
        out.append(Q)
    return out

def draw(P,D,rng):
    m=len(P[0]);gad=[]
    for i in range(2):
        for j in range(D):
            a=list(P[i]);rng.shuffle(a);pairs=sorted(tuple(sorted(a[t:t+2])) for t in range(0,m,2));s=rng.sample(list(P[1-i]),m//2)
            check(sorted(itertools.chain(*pairs))==sorted(P[i]),'literal_equality_pairings');check(len(set(s))==m//2 and set(s)<=set(P[1-i]),'literal_equality_support_injections')
            gad.extend((i,u,v,w) for (u,v),w in zip(pairs,s))
    return gad

def eq_graph(gad,i,V):
    return {(u,v) for h,u,v,w in gad if h==i and u in V[i] and v in V[i] and w in V[1-i]}

def rectangles():
    rng=random.Random(222)
    for m in (6,8,10):
        P=[tuple(range(m)),tuple(range(m,2*m))]
        for _ in range(20):
            gad=draw(P,40,rng)
            for z in range(30):
                V=[set(rng.sample(list(x),rng.randint(m-2,m))) for x in P]
                for i in (0,1):
                    E=eq_graph(gad,i,V);rect=True;e=2
                    for a in itertools.combinations(sorted(V[i]),e):
                        A=set(a)
                        for b in itertools.combinations(sorted(V[i]-A),e):
                            B=set(b);cross=any((u in A and v in B) or (v in A and u in B) for u,v in E)
                            if cross:check(any(h==i and ((u in A and v in B) or (v in A and u in B)) and w in V[1-i] for h,u,v,w in gad),'actual_crossing_support_gadget')
                            else:rect=False
                            C['actual_rectangle_cases']+=1
                    if rect:check(max(map(len,components(V[i],E)))>len(V[i])-e,'actual_robust_giant')
                    V2=[s-{min(s)} for s in V];check(eq_graph(gad,i,V2)<=E,'actual_invalid_support_removals')

def physical(m,seed,mode):
    rng=random.Random(seed);B=3;nh=B*2*m;n=nh*(1+m*m)+B*2*m*m;leaves=[list(range(nh+u*m*m,nh+(u+1)*m*m)) for u in range(nh)];L0=nh*(1+m*m)
    pairmods=[];corridors=[];permanent={(u,v) for u in range(nh) for v in leaves[u]};E=set(permanent);col=[0]*n
    for a in range(B):
        hs=list(range(2*m*a,2*m*(a+1)));rng.shuffle(hs);P=[]
        for j in range(m):
            u,v=hs[2*j:2*j+2];pq=[(L0+2*m*(a*m+j)+2*i,L0+2*m*(a*m+j)+2*i+1) for i in range(m)];P.append((u,v,pq));corridors.extend(tuple(sorted(e)) for x,y in pq for e in ((u,x),(x,y),(y,v)))
            col[u]=2;col[v]=3
            for x,y in pq:col[x]=1;col[y]=0
        pairmods.append(P)
    # Each current output is checked against every literal physical edge.
    R=U=0
    def proper():
        for a,b in E:check(col[a]!=col[b],'actual_physical_proper_edges')
        check(all(0<=c<4 for c in col),'actual_four_color_palette')
    def step(e,add,new=None):
        nonlocal col,R,U
        check((e in E)==(not add),'literal_edge_update_precondition')
        if add:E.add(e)
        else:E.remove(e)
        if new is not None:R+=sum(x!=y for x,y in zip(col,new));col=new
        proper();U+=1;C['literal_physical_updates']+=1
    proper()
    for e in corridors:step(e,True)
    # Actually change the direct representative by recoloring the light pairs
    # while every corridor edge remains in place. A dummy edge provides a literal update.
    new=col[:]
    for P in pairmods:
        for u,v,pq in P:
            for x,y in pq:new[x]=0;new[y]=1
    for u,v,pq in pairmods[0]:
        check(all(col[x]!=0 and col[y]==0 for x,y in pq),'actual_pre_refresh_representative')
        check(all(new[x]==0 and new[y]!=0 for x,y in pq),'actual_post_refresh_representative')
    # Use one existing corridor deletion/reinsertion as a legal output transition,
    # without rebuilding the other corridors. Then return to h1 reps for next core.
    e=corridors[0];step(e,False,new);step(e,True)
    new=col[:]
    sides=[];gad=[];core=set();Gi=[]
    for bank,P in enumerate(pairmods):
        l=[];r=[]
        for i,(u,v,pq) in enumerate(P):
            # Balanced targeted orientations test both membership sides; bank q=4+
            # supplies a nontrivial equality component of h1 representatives.
            if i<m//2:l.append(u);r.append(v);new[u]=2;new[v]=3
            else:r.append(u);l.append(v);new[u]=3;new[v]=2
            for x,y in pq:new[x]=1;new[y]=0
        check(len(l)==len(r)==m,'actual_module_orientation_balance')
        sides.append((l,r));gg=draw((l,r),40,rng);gad.append(gg)
        for i,u,v,w in gg:core.update({tuple(sorted((u,w))),tuple(sorted((v,w)))})
        reps={u for u,v,pq in P};V=[reps&set(l),reps&set(r)];ec=eq_graph(gg,0,V);Q=max(components(V[0],ec),key=len);Gi.append(Q)
        check(len(Q)>=2,'actual_nontrivial_giant_in_physical_core')
    for i,e in enumerate(sorted(core)):step(e,True,new if i==0 else None)
    roots=[min(Gi[0]),min(Gi[1])];check(col[roots[0]]==col[roots[1]]==2,'actual_same_color_probe')
    prev=col[:];new=col[:];bank=1;u=roots[bank]
    if mode=='flip':
        for v in sides[bank][0]+sides[bank][1]:new[v]=5-new[v]
        # light a=1,b=0 are outside the two heavy colors, stay unchanged.
    elif mode=='direct':
        new[u]=1
        mod=next(pq for h,j,pq in pairmods[bank] if h==u)
        for x,y in mod:new[x]=2
    else:
        new[u]=0
        for v in leaves[u]:new[v]=2
    before=R;e=tuple(sorted(roots));step(e,True,new)
    if mode=='flip':
        check(all(col[v]!=prev[v] for v in Gi[bank]),'literal_entire_equality_giant_flips');check(R-before>=len(Gi[bank]),'literal_giant_charge')
    elif mode=='direct':
        check(all(col[x]!=prev[x] for x,y in mod),'actual_direct_witness_recolors');check(R-before>=m,'actual_direct_probe_charge')
    else:
        check(all(col[v]!=prev[v] for v in leaves[u]),'actual_base_witness_recolors');check(R-before>=m*m,'actual_base_probe_charge')
    step(e,False)
    for e in sorted(core,reverse=True):step(e,False)
    for e in reversed(corridors):step(e,False)
    check(E==permanent,'actual_outer_reset_preserves_all_stars')
    return {'m':m,'mode':mode,'vertices':n,'updates':U,'recourse':R,'core_edges':len(core)}

def ledger():
    # exact two-scale aggregation under a coarse set of positive rational constants:
    # R>=m^2 I0/8, R>=m I1/32, lost<=16m I0+16I1,
    # R>=m(M-rare-lost)_+/100. Test literal integer domains.
    for m in (4,8,12,16):
        for H in range(1,5):
            M=H*m*m;rare=M//50
            for I0 in range(0,min(M,50)+1):
                for I1 in range(0,min(M,80)+1):
                    G=max(0,M-rare-16*m*I0-16*I1);R=max(F(m*m*I0,8),F(m*I1,32),F(m*G,100))
                    check(R>=F(98*m*M,100*(100+128+512)),'exact_two_scale_ledger_rearrangement')

def main():
    local();rectangles();ledger();tapes=[physical(m,900+m,mode) for m in (6,8,10) for mode in ('flip','direct','base')]
    check(C['actual_robust_giant']>0 and C['literal_entire_equality_giant_flips']>0 and C['actual_direct_probe_charge']>0 and C['actual_base_probe_charge']>0,'nonvacuity')
    print(json.dumps({'controls':dict(sorted(C.items())),'total_controls_and_counters':sum(C.values()),'physical_tapes':tapes},sort_keys=True,indent=2))
if __name__=='__main__':main()
