from itertools import product,combinations
from collections import Counter
import json,random
rng=random.Random(301655)
counts=Counter()
def ck(v,key):
    assert v,key
    counts[key]+=1
def edge(i,j):
    assert i!=j
    return tuple(sorted((i,j)))
def bitword(n,b):
    return tuple((b>>i)&1 for i in range(n))
def J(z,P):
    return sum(a!=b for a,b in zip(z,z[1:]))+sum(z[i]==z[j] for i,j in P)
def uncut(es,z):
    return sum(z[a]==z[b] for a,b in es)
def pairings(slots):
    if not slots:
        yield ();return
    for j in range(1,len(slots)):
        for sub in pairings(slots[1:j]+slots[j+1:]):
            yield ((slots[0],slots[j]),)+sub
def tape(q,P):
    assert sorted(x for e in P for x in e)==list(range(q))
    edges=[edge(a+1,b+1) for a,b in P]+[(0,i+1) for i in range(q)]
    ck(len(set(edges))==len(edges)==3*q//2,'windmill_unique_edges')
    tape=[()]
    deg=Counter()
    for e in edges:
        tape.extend(((e,),()))
        for v in e:deg[v]+=1
    ck(deg[0]==q and all(deg[v]==2 for v in range(1,q+1)),'windmill_exact_degrees')
    ck(all(len(a)<=1 and len(set(a)^set(b))==1 for a,b in zip(tape,tape[1:])),'windmill_single_edge_updates')
    counts['literal_edge_events']+=len(edges)
    return tape

def sparse_witness(z,P):
    q=len(z)
    col=[z[0]]+[None]*q
    partner={}
    for i,j in P:
        i,j=sorted((i,j))
        col[i+1]=1-z[i];col[j+1]=z[i];partner[i]=j;partner[j]=i
    physical=0
    events=[]
    for i,j in P:
        ck(col[i+1]!=col[j+1],'base_physical_proper')
    for i,c in enumerate(z):
        if col[0]!=c:col[0]=c;physical+=1
        if col[i+1]==c:col[i+1]^=1;physical+=1
        ck(col[0]!=col[i+1],'spoke_physical_proper')
        ck(col[i+1]==1-z[i],'actual_spoke_label')
        events.append(col[0])
    ck(tuple(events)==z and physical==J(z,P),'sparse_witness_exact')
    return physical

def actual_witness(z,P,tt):
    q=len(z);c=[z[0]]+[None]*q
    for a,b in P:
        a,b=sorted((a,b));c[a+1]=1-z[a];c[b+1]=z[a]
    seq=[tuple(c)]
    for es in tt[1:]:
        if es and es[0][0]==0:
            i=es[0][1]-1;c[0]=z[i];c[i+1]=1-z[i]
        ck(all(c[a]!=c[b] for a,b in es),'literal_witness_snapshot')
        seq.append(tuple(c))
    val=sum(sum(x!=y for x,y in zip(a,b)) for a,b in zip(seq,seq[1:]))
    ck(val==J(z,P),'literal_witness_actual_hamming')
    return val
def physical_dp(q,tt):
    states=list(range(1<<(q+1)))
    dp=[0]*(1<<(q+1))
    for es in tt[1:]:
        new=[]
        for c in states:
            if not all(((c>>a)^(c>>b))&1 for a,b in es):
                new.append(10**9);continue
            new.append(min(val+(c^b).bit_count() for b,val in enumerate(dp)))
        dp=new
    return min(dp)

for q in (2,4,6):
    for P in pairings(list(range(q))):
        tt=tape(q,P)
        best=min(actual_witness(bitword(q,b),P,tt) for b in range(1<<q))
        ck(best==physical_dp(q,tt),'physical_full_dp_optimum')
        for _ in range(12):
            seq=[]
            for es in tt:
                c=list(bitword(q+1,rng.randrange(1<<(q+1))))
                for a,b in es:c[b]=1-c[a]
                seq.append(c)
            z=tuple(seq[t][0] for t,es in enumerate(tt) if es and es[0][0]==0)
            ck(sum(sum(x!=y for x,y in zip(a,b)) for a,b in zip(seq,seq[1:]))>=J(z,P),'arbitrary_physical_schedule_lower')

def compile(n,H,W):
    incident=[[] for _ in range(n)]
    for a,b in H:
        for j in range(W):
            incident[a].append((b,j));incident[b].append((a,j))
    sym=[];owner=[];chi=[];idx={}
    boundaries=[];banks={};P=[];eq=[];probe=[];padding=[]
    first=True
    for v in range(n):
        D=len(incident[v])
        if not D:continue
        row=[[None]*(2*D+1) for _ in range(2*D)]
        extra=[]
        for parity in (0,1):
            if not first:
                p=len(sym);q=p+1
                sym.extend((('bridge',p),('bridge',q)))
                owner.extend((None,None));chi.extend((None,None))
                P.append((p,q));boundaries.append((p,q))
            first=False
            for r in range(parity,2*D,2):
                for c in range(2*D+1):
                    i=len(sym);sym.append((v,r,c));owner.append(v);chi.append(parity);idx[v,r,c]=i;row[r][c]=i
            if parity==0:
                for j in range(D):
                    i=len(sym);sym.append((v,'pad',j));owner.append(v);chi.append(0);extra.append(i)
        banks[v]=(D,row,extra)
        for r in range(2*D):
            for c in range(2*D):
                a,b=row[r][c:c+2]
                ck(b==a+1 and chi[a]==chi[b],'horizontal_literal_time_edge');eq.append(edge(a,b))
        for r in range(2*D-1):
            for j in range(D):
                c=2*j+1+(r%2)
                a,b=row[r][c],row[r+1][c]
                ck(chi[a]!=chi[b],'vertical_opposite_gauge')
                P.append(edge(a,b));eq.append(edge(a,b))
    ports={}
    for v,(D,row,extra) in banks.items():
        for j,inc in enumerate(incident[v]):
            ports[v,inc]=row[2*j][0]
    for a,b in H:
        for j in range(W):
            u,v=ports[a,(b,j)],ports[b,(a,j)]
            ck(chi[u]==chi[v]==0,'original_same_gauge')
            P.append(edge(u,v));probe.append(edge(u,v))
    used={u for e in P for u in e}
    ck(len(used)==2*len(P),'vertical_and_probe_disjoint')
    for v,(D,row,extra) in banks.items():
        allcells=sum(row,[])+extra
        a=[i for i in allcells if chi[i]==0 and i not in used]
        b=[i for i in allcells if chi[i]==1 and i not in used]
        ck(len(a)==len(b),'padding_exact_balance')
        for i,j in zip(a,b):
            P.append(edge(i,j));padding.append(edge(i,j))
    q=len(sym)
    ck(sorted(i for e in P for i in e)==list(range(q)),'compiled_perfect_pairs')
    ck(len(boundaries)==2*len(banks)-1,'bridge_exact_count')
    ck(all(q==p+1 for p,q in boundaries),'bridge_consecutive')
    ck(all(a in range(q) and b in range(q) for a,b in eq),'grid_physical_indices')
    return q,tuple(P),owner,chi,banks,eq,probe,boundaries

def gauge(z,chi):
    return tuple(z[i]^g if g is not None else 0 for i,g in enumerate(chi))

def round_bank(D,row,a):
    ports=[a[row[r][0]] for r in range(0,2*D,2)]
    maj=int(sum(ports)>D/2)
    minor=sum(x!=maj for x in ports)
    H=sum(a[u]!=a[v] for r in row for u,v in zip(r,r[1:]))
    V=sum(a[row[r][2*j+1+(r%2)]]!=a[row[r+1][2*j+1+(r%2)]] for r in range(2*D-1) for j in range(D))
    if H<minor:
        uniform=[r for r in range(0,2*D,2) if len({a[i] for i in row[r]})==1]
        l,r=sorted((next(r for r in uniform if a[row[r][0]]==0),next(r for r in uniform if a[row[r][0]]==1)))
        seen=set();viol=0
        for j in range(D):
            path=[]
            for k in range(l,r):
                c=2*j+1+(k%2)
                first,second=row[k][c],row[k+1][c]
                if path and path[-1]!=first:path.append(first)
                if not path:path.append(first)
                path.append(second)
            ee={edge(u,v) for u,v in zip(path,path[1:])}
            ck(not (seen&ee) and len(ee)==len(path)-1,'literal_disjoint_zigzag_strip')
            ck(a[path[0]]!=a[path[-1]],'literal_strip_opposite')
            ck(any(a[u]!=a[v] for u,v in ee),'literal_strip_violation')
            seen.update(ee);viol+=1
        ck(viol==D and H+V>=viol,'vertical_strip_debit')
    ck(H+V>=minor,'bank_majority_debit')
    return maj,H+V

# Exhaustive and explicit worst-looking row patterns.
for D in (1,2,3,4,5,8,12):
    rows=[list(range(r*(2*D+1),(r+1)*(2*D+1))) for r in range(2*D)]
    K=2*D*(2*D+1)
    if K<=20:
        words=range(1<<K) if D<2 else [rng.randrange(1<<K) for _ in range(10000)]
    else:
        words=[rng.randrange(1<<K) for _ in range(3000)]
    for word in words:round_bank(D,rows,bitword(K,word))
    for bits in range(1<<min(2*D,10)):
        a=tuple(((bits>>r)&1) for r in range(2*D) for c in range(2*D+1))
        round_bank(D,rows,a)

for n in range(2,7):
    pairs=list(combinations(range(n),2))
    words=range(1,1<<len(pairs)) if n<=4 else [rng.randrange(1,1<<len(pairs)) for _ in range(20)]
    for word in words:
        H=tuple(e for j,e in enumerate(pairs) if word>>j&1)
        for W in (1,2,3):
            q,P,owner,chi,banks,eq,probe,bridges=compile(n,H,W)
            b0=len(bridges)
            ck(len(probe)==W*len(H),'replicated_probes')
            if W==1:tape(q,P)
            best=10**9
            for bits in range(1<<n):
                label=bitword(n,bits)
                z=[label[owner[i]]^chi[i] if owner[i] is not None else None for i in range(q)]
                for p,r in bridges:
                    z[p]=z[p-1];z[r]=z[r+1]
                z=tuple(z)
                ck(J(z,P)==W*uncut(H,label)+b0,'exact_source_lift')
                best=min(best,J(z,P))
                if bits in (0,1,((1<<n)-1)//2):sparse_witness(z,P)
            ck(best==W*min(uncut(H,bitword(n,b)) for b in range(1<<n))+b0,'source_optimum_value')
            for _ in range(35):
                z=bitword(q,rng.randrange(1<<q))
                a=gauge(z,chi)
                labels=[0]*n
                sum_eq=0
                for v,(D,row,extra) in banks.items():
                    labels[v],e=round_bank(D,row,a);sum_eq+=e
                ck(sum_eq==sum(a[u]!=a[v] for u,v in eq),'grid_energy_exact')
                lower=sum_eq+uncut(probe,a)+b0
                ck(J(z,P)>=lower,'compiled_energy_lower')
                ck(W*uncut(H,labels)<=J(z,P)-b0,'arbitrary_slot_rounding')
                if _==0:sparse_witness(z,P)

print(json.dumps({'checks':dict(sorted(counts.items())),'total':sum(counts.values()),'verification':'PASS'},sort_keys=True,indent=2))
