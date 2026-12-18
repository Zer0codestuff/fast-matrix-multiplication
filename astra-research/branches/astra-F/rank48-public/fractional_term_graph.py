#!/usr/bin/env python3
"""All degree-one/two contractions: exact graph lower bounds on nonintegral primitive summands."""
from audit_integrality import *
import sys
from random import Random

def primitive(T):
    Z=[]
    for row in T:
        s=F(1);mats=[]
        for f in row:
            d=lcm(*(x.denominator for x in f));r=[int(x*d) for x in f];g=gcd(*r);assert g
            mats.append([v//g for v in r]);s*=F(g,d)
        Z.append((s,mats))
    return Z
def multiply_mod(A,B,d):
    return [sum(A[4*i+k]*B[4*k+j] for k in range(4))%d for i in range(4) for j in range(4)]
def loops(bitpattern):
    K=2;pi=[(1,0) if bitpattern>>m&1 else (0,1) for m in range(3)]
    S=set();X=[]
    for m in range(3):
        for v in range(2):
            c=[];a,b=m,v
            while (a,b) not in S:
                c.append((a,b));S.add((a,b));a,b=(a+1)%3,pi[a][b]
            if c:X.append(c)
    return X
PATTERNS=[loops(p) for p in range(8)]
def cycle_trace(M,d=None):
    if len(M)==3:
        t=trace3(*M);return t%d if d else t
    Z=[int(i==j) for i in range(4) for j in range(4)]
    for f in M:
        if d:Z=multiply_mod(Z,f,d)
        else:Z=[sum(Z[4*i+k]*f[4*k+j] for k in range(4)) for i in range(4) for j in range(4)]
    return sum(Z[5*i] for i in range(4))
def graph(terms):
    W=primitive(terms);V=range(len(W));ed={};maxden=1
    for i in V:
        w,X=W[i];r=w*cycle_trace(X)
        if r.denominator>1:ed[i,i]={'degree':1,'value':str(r),'cycles':[list(enumerate((i,i,i)))]};maxden=max(maxden,r.denominator)
    for i,j in itertools.combinations_with_replacement(V,2):
        wi,Mi=W[i];wj,Mj=W[j];z=wi*wj;d=z.denominator;M=(Mi,Mj)
        if d==1:continue
        for plan in PATTERNS:
            r=prod(cycle_trace([M[v][m] for m,v in cyc],d) for cyc in plan)%d
            if (r*z.numerator)%d:
                tr=[cycle_trace([M[v][m] for m,v in cyc]) for cyc in plan]
                q=z*prod(tr);assert q.denominator>1
                val={'degree':2,'value':str(q),'cycles':[[(m,(i,j)[v]) for m,v in cyc] for cyc in plan],'traces':[str(t) for t in tr],'weights':[str(wi),str(wj)]}
                ed.setdefault((i,j),val);maxden=max(maxden,q.denominator)
                break
    return ed,maxden
def bitids(x):
    while x:
        l=x&-x;yield l.bit_length()-1;x^=l
def independent_exact(n,ed):
    loops=sum(1<<i for i in range(n) if (i,i) in ed);whole=((1<<n)-1)^loops
    G=[whole^(1<<i) if whole>>i&1 else 0 for i in range(n)]
    for i,j in ed:
        if i!=j and G[i]>>j&1 and G[j]>>i&1:G[i]^=1<<j;G[j]^=1<<i
    best=0;nodes=0
    def colour(P):
        c=0;N=[];L=[]
        while P:
            c+=1;avail=P
            while avail:
                x=avail&-avail;i=x.bit_length()-1;P^=x;avail&=~(x|G[i]);N.append(i);L.append(c)
        return N,L
    def dfs(S,P):
        nonlocal best,nodes
        nodes+=1
        if not P:
            if S.bit_count()>best.bit_count():best=S
            return
        N,L=colour(P);k=S.bit_count()
        for i,c in zip(reversed(N),reversed(L)):
            if k+c<=best.bit_count():return
            b=1<<i;dfs(S|b,P&G[i]);P^=b
    dfs(0,whole)
    return list(bitids(best)),nodes
def packing_lower(n,ed,trials=200):
    rng=Random(7412026)
    H=[set() for _ in range(n)];forced=[i for i in range(n) if (i,i) in ed]
    for i,j in ed:
        if i!=j:H[i].add(j);H[j].add(i)
    best=[]
    for t in range(trials):
        left=set(range(n))-set(forced);cl=[]
        while left:
            pick=max(left,key=lambda i:len(H[i]&left)+rng.random()*3)
            Q=[pick];left.remove(pick);poss=H[pick]&left
            while poss:
                pick=max(poss,key=lambda i:len(H[i]&poss)+rng.random()*3)
                left.remove(pick);Q.append(pick);poss=(poss & H[pick])&left
            cl.append(Q)
        if not best or len(cl)<len(best):best=cl
    return forced,best
def report(T,name):
    n=len(T);E,den=graph(T);S,nodes=independent_exact(n,E);F,P=packing_lower(n,E)
    assert all((min(i,j),max(i,j)) not in E for i in S for j in S)
    assert len(set(F)|set(itertools.chain(*P)))==n and len(F)+sum(map(len,P))==n
    assert all((i,i) in E for i in F)
    assert all((min(i,j),max(i,j)) in E for Q in P for i,j in itertools.combinations(Q,2))
    ans={'scheme':name,'vertices':n,'edges_including_loops':len(E),'forced_loops':len(F),'maximal_allowable_integral_term_count':len(S),'min_necessarily_fractional_terms':n-len(S),'independent_set':S,
         'disjoint_clique_certificate_fractional_lower':n-len(P),'forced_loop_nodes':F,'cliques':P,'branch_bound_nodes':nodes,'max_witness_denominator':den,
         'edge_certificates':[{**v,'term_ids':list(e)} for e,v in sorted(E.items())]}
    print({k:v for k,v in ans.items() if k not in ('edge_certificates','independent_set','cliques','forced_loop_nodes')},flush=True)
    (D/(name+'_fractionality_graph.json')).write_text(json.dumps(ans,separators=(',',':'))+'\n')
    return ans
if __name__=='__main__':
    pref=sys.argv[1:] or ['4x4x4_48_rational']
    for b in pref:
        if b=='C3':
            p=D.parent/'class-seeds/C3/anchored_rank50_Z_localized_factors.json'
            T=[[[F(v) for v in f] for f in t] for t in json.loads(p.read_text())['terms']]
        else:
            L,R,P=[read_sms(D/(b+'_'+s+'.sms')) for s in 'LRP']
            T=[[L[i],R[i],transpose([P[j][i] for j in range(16)])] for i in range(48)]
            if counts(T)!=Q:T=[[a,b,transpose(c)] for a,b,c in T]
        assert counts(T)==Q 
        report(T,b)
