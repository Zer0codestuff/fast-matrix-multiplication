#!/usr/bin/env python3
import collections, itertools, json, math, random
C=collections.Counter()
def check(test, name):
    assert test, name
    C[name]+=1

def forest_order(adj):
    n=len(adj); parent=[-2]*n; order=[]; roots=[]
    for r in range(n):
        if parent[r]!=-2: continue
        parent[r]=-1; roots.append(r); order.append(r); i=len(order)-1
        while i<len(order):
            v=order[i]; i+=1
            for u in sorted(adj[v]):
                if u==parent[v]:continue
                check(parent[u]==-2,'physical_forest_arcs')
                parent[u]=v;order.append(u)
    return parent,order,roots

def proper_min(adj,prev,rng,mode,pin=None):
    par,order,roots=forest_order(adj);n=len(adj);out=[-1]*n
    if mode in ('minimum','force_forbidden'):
        dp=[[int(c!=prev[v])+(n+1 if pin is not None and v==pin[0] and c!=pin[1] else 0) for c in range(3)] for v in range(n)]
        for v in reversed(order):
            if par[v]>=0:
                for c in range(3):dp[par[v]][c]+=min(dp[v][i] for i in range(3) if i!=c)
        for v in order:
            cs=[x for x in range(3) if par[v]<0 or x!=out[par[v]]];out[v]=min(cs,key=lambda x:(dp[v][x],x))
        check(sum(x!=y for x,y in zip(prev,out))==sum(min(dp[v]) for v in roots),'actual_minimum_DP_costs')
        if pin is not None:check(out[pin[0]]==pin[1],'literal_pinned_forbidden_policy')
    elif mode=='two_color':
        for v in order:out[v]=rng.randrange(2) if par[v]<0 else 1-out[par[v]]
    elif mode=='random':
        for v in order:out[v]=rng.choice([x for x in range(3) if par[v]<0 or x!=out[par[v]]])
    else:
        for v in order:
            cs=[x for x in range(3) if par[v]<0 or x!=out[par[v]]]
            out[v]=prev[v] if prev[v] in cs and rng.randrange(5) else rng.choice(cs)
    for v in range(n):
        for u in adj[v]:
            if v<u:check(out[v]!=out[u],'physical_proper_edges')
    return out

class Stop(Exception):pass
class Banks:
    def __init__(self,q,mode,seed,limit):
        self.q=q;self.n=q*(q+1);self.rng=random.Random(seed);self.mode=mode;self.limit=limit
        self.adj=[set() for _ in range(self.n)]
        self.leaves=[list(range(q+i*q,q+(i+1)*q)) for i in range(q)]
        for v,ls in enumerate(self.leaves):
            for u in ls:self.adj[v].add(u);self.adj[u].add(v)
        self.colors=proper_min(self.adj,[0]*self.n,self.rng,mode)
        self.label=[-1]*q;self.wit=[[] for _ in range(q)];self.epoch=[0]*q;self.invalid=[False]*q;self.queue=collections.deque();self.counts=[0]*self.n
        self.receipts=set();self.birth=[];self.paths=[[[],[]] for _ in range(3)]
        self.U=self.R=self.I=self.S=self.repair_start=self.repairs=self.maxrepair=0;self.repairing=False
        for v in range(q):self.assign(v)
        for v in range(q):
            bank=self.paths[self.label[v]];bank[min(range(2),key=lambda j:len(bank[j]))].append(v)
    def assign(self,v):
        freq=collections.Counter(self.colors[u] for u in self.leaves[v]);f=min(freq,key=lambda c:(-freq[c],c))
        check(freq[f]>=self.q//2 and f!=self.colors[v],'real_witness_assignments')
        ls=[u for u in self.leaves[v] if self.colors[u]==f][:self.q//2];self.label[v]=f;self.wit[v]=[(u,self.counts[u]) for u in ls]
        self.invalid[v]=False;self.epoch[v]+=1
    def edge(self,a,b,add,service=False):
        if self.U>=self.limit:raise Stop
        check(a!=b and a<self.q and b<self.q,'literal_center_edge_edits')
        check((b in self.adj[a])== (not add),'literal_edge_precondition')
        if add:self.adj[a].add(b);self.adj[b].add(a)
        else:self.adj[a].remove(b);self.adj[b].remove(a)
        before=self.colors;pin=(a,self.label[a]) if service and self.mode=='force_forbidden' else None;self.colors=proper_min(self.adj,before,self.rng,self.mode,pin)
        cost=0
        for u,(x,y) in enumerate(zip(before,self.colors)):
            if x!=y:cost+=1;self.counts[u]+=1
        self.R+=cost;self.U+=1;C['literal_updates']+=1;C['literal_recolors']+=cost
        for v in range(self.q):
            check(self.label[v]>=0,'label_records')
            if self.invalid[v]:continue
            f=self.label[v];lost=[(u,old) for u,old in self.wit[v] if self.colors[u]!=f]
            if len(lost)>self.q//4:
                self.invalid[v]=True;self.queue.append(v);self.I+=1;C['actual_first_invalid_events']+=1
                if self.repairing:C['actual_invalidation_during_repair']+=1
                for u,old in lost:
                    check(self.counts[u]>old,'actual_epoch_leaf_changes')
                    # First change after this epoch's start; disjoint epochs and leaves.
                    receipt=(u,old+1);check(receipt not in self.receipts,'disjoint_leaf_charge_ids');self.receipts.add(receipt)
                check(len(lost)>=self.q//4,'invalid_event_charge_threshold')
            else:check(self.colors[v]!=f,'actual_undamaged_forbidden_color')
        if service:self.S+=1
        check(self.R>=len(self.receipts),'no_reused_actual_change_receipts')
        check(4*self.R>=self.q*self.I,'actual_invalid_ledger')
        return cost
    def remove(self,path,v):
        i=path.index(v);a=path[i-1] if i>0 else None;b=path[i+1] if i+1<len(path) else None
        if a is not None:self.edge(a,v,False)
        if b is not None:self.edge(v,b,False)
        path.pop(i)
        if a is not None and b is not None:self.edge(a,b,True);C['physical_bridge_repairs']+=1
    def append(self,path,v):
        if path:self.edge(path[-1],v,True)
        path.append(v)
    def checkbanks(self):
        physical=set();ids=[]
        for f,bank in enumerate(self.paths):
            check(abs(len(bank[0])-len(bank[1]))<=1,'actual_balanced_paths')
            for path in bank:
                for v in path:check(self.label[v]==f,'actual_group_label_membership');ids.append(v)
                physical.update(tuple(sorted((u,v))) for u,v in zip(path,path[1:]))
        check(sorted(ids)==list(range(self.q)),'all_centers_literal_partition')
        actual={(a,b) for a in range(self.q) for b in self.adj[a] if a<b<self.q}
        check(actual==physical,'exact_path_edge_sets')
    def repair(self):
        v=self.queue.popleft();check(self.invalid[v],'repair_has_paid_invalid_event');self.repair_start+=1;start=self.U;self.repairing=True
        bank=self.paths[self.label[v]];idx=0 if v in bank[0] else 1;self.remove(bank[idx],v)
        if abs(len(bank[0])-len(bank[1]))>1:
            a,b=(0,1) if len(bank[0])>len(bank[1]) else (1,0)
            w=bank[a][-1];self.remove(bank[a],w);self.append(bank[b],w);C['actual_rebalances']+=1
        self.assign(v);newbank=self.paths[self.label[v]]
        self.append(newbank[min(range(2),key=lambda j:len(newbank[j]))],v)
        check(self.U-start<=6,'actual_repair_edge_cap');self.maxrepair=max(self.maxrepair,self.U-start);self.repairs+=1;self.repairing=False
        self.checkbanks()
    def service(self):
        check(not self.queue and not any(self.invalid),'service_clean_snapshot')
        f=max(range(3),key=lambda f:sum(map(len,self.paths[f])));a,b=self.paths[f]
        check(min(len(a),len(b))>=self.q//6,'actual_large_two_paths')
        v,w=next((v,w) for v in a for w in b if self.colors[v]==self.colors[w]);before=self.colors[:]
        cost=self.edge(v,w,True,True)
        callers=[x for x in a+b if self.colors[x]==f]
        if callers:
            C['actual_service_forbidden_cases']+=1
            check(cost>=self.q//4,'actual_service_witness_cost')
        else:
            C['actual_service_flip_cases']+=1
            check(all(self.colors[x]!=before[x] for x in a) or all(self.colors[x]!=before[x] for x in b),'actual_full_path_flip')
        check(cost>=min(self.q//4,self.q//6),'actual_service_cost')
        self.edge(v,w,False)
    def run(self):
        try:
            for bank in self.paths:
                for path in bank:
                    for v,w in zip(path,path[1:]):self.edge(v,w,True)
            self.checkbanks()
            while True:
                if self.queue:self.repair()
                else:self.service()
        except Stop:pass
        check(self.U==self.limit,'full_literal_tape')
        check(self.repair_start<=self.I,'physical_charged_repair_starts')
        check(self.U<=self.q+2*self.S+6*self.I,'actual_total_update_ledger')
        check(96*self.R>=self.q*(self.U-self.q),'actual_recourselower_ledger')
        return {'q':self.q,'mode':self.mode,'updates':self.U,'recourse':self.R,'invalid':self.I,'services':self.S,'repairs':self.repairs,'maxrepair':self.maxrepair}

def get_color(n,edges,k,rng):
    adj=[set() for _ in range(n)]
    for a,b in edges:adj[a].add(b);adj[b].add(a)
    order=sorted(range(n),key=lambda v:(-len(adj[v]),rng.randrange(1<<24)));out=[-1]*n
    choices=[list(range(1,k+1)) for i in range(n)]
    for row in choices:rng.shuffle(row)
    def visit(i):
        if i==n:return True
        v=order[i]
        for c in choices[v]:
            if all(out[u]!=c for u in adj[v]):
                out[v]=c
                if visit(i+1):return True
        out[v]=-1;return False
    return tuple(out) if visit(0) else None

def ceilroot(n,r):
    b=1
    while b**r<n:b+=1
    return b

def overlay_case(n,k,p,seed,steps):
    rng=random.Random(seed);r=(p-1)//(k-1);B=ceilroot(n,r);Ts=[B**(r-1-i) for i in range(r)]
    universe=list(itertools.combinations(range(n),2));edges=set();seen=[set() for i in range(r)];bs=[get_color(n,edges,k,rng) for i in range(r)];out=bs[0];R=0
    for t in range(1,steps+1):
        opts=list(universe);rng.shuffle(opts)
        for e in opts:
            cand=edges^{e};col=get_color(n,cand,k,rng)
            if col is not None:break
        else:raise AssertionError('no valid update')
        edges=cand;oldseen=[s.copy() for s in seen];j=min(i for i,T in enumerate(Ts) if t%T==0)
        for i,T in enumerate(Ts):
            if t%T==0:
                bs[i]=get_color(n,edges,k,rng);seen[i].clear()
                check(bs[i] is not None,'actual_static_snapshot_coloring')
            else:seen[i].update(e)
            check(len(seen[i])<=2*T,'endpoint_bank_size')
            if i:check(seen[i]<=seen[i-1],'literal_nested_endpoints')
        check(not seen[-1],'deepest_endpoint_empty')
        new=list(bs[0])
        for i in range(1,r):
            for v in seen[i-1]:
                tag=bs[i][v]
                if tag!=1:new[v]=k+(i-1)*(k-1)+(tag-1)
        check(all(1<=x<=1+r*(k-1)<=p for x in new),'actual_palette_width')
        for a,b in edges:check(new[a]!=new[b],'actual_overlay_proper_edge')
        changes={v for v in range(n) if new[v]!=out[v]};R+=len(changes)
        if j:check(changes<=oldseen[j-1]|seen[j-1] and len(changes)<=2*Ts[j-1],'actual_refresh_support')
        else:check(len(changes)<=n,'whole_snapshot_recourselimit')
        check(R<=n*(t//Ts[0])+sum(2*Ts[i-1]*(t//Ts[i]) for i in range(1,r)),'exact_nested_amortization')
        out=new;C['literal_overlay_updates']+=1
    return R

def block_special(n,seed,steps):
    rng=random.Random(seed);adj=[set() for _ in range(n)];edges=set();L=math.isqrt(n)+(math.isqrt(n)**2<n);A=set();base=[0]*n;out=base[:];ind=set();R=0
    for t in range(1,steps+1):
        par,order,roots=forest_order(adj);root=list(range(n))
        for v in order:
            if par[v]>=0:root[v]=root[par[v]]
        non=[(a,b) for a in range(n) for b in range(a+1,n) if root[a]!=root[b]]
        if edges and (not non or rng.randrange(2)):
            a,b=rng.choice(sorted(edges));edges.remove((a,b));adj[a].remove(b);adj[b].remove(a)
        else:
            a,b=rng.choice(non);edges.add((a,b));adj[a].add(b);adj[b].add(a)
        if t%L==0:
            base=proper_min(adj,out,rng,'two_color');A.clear();ind.clear();new=base[:]
        else:
            # Maintain the actual induced edge set by querying one new endpoint at a time.
            for v in (a,b):
                if v not in A:
                    for u in A:
                        if u in adj[v]:ind.add(tuple(sorted((u,v))))
                    A.add(v)
            e=(a,b)
            if e in edges:ind.add(e)
            else:ind.discard(e)
            check(ind=={(u,v) for u,v in edges if u in A and v in A},'literal_touched_induced_edge_set')
            ad=[set() for _ in range(n)]
            for u,v in ind:ad[u].add(v);ad[v].add(u)
            tags=proper_min(ad,[0]*n,rng,'two_color');new=base[:]
            for v in A:
                if tags[v]:new[v]=2
            check({v for v in range(n) if out[v]!=new[v]}<=A,'actual_forest_nonreset_write_support')
        for a,b in edges:check(new[a]!=new[b],'actual_efficient_forest_output_edges')
        R+=sum(a!=b for a,b in zip(out,new));out=new
        check(R<=n*(t//L)+2*L*t,'actual_forest_phase_ledger');C['literal_forest_upper_updates']+=1
    return R

def main():
    tapes=[]
    for q in (24,28,32):
        for i,mode in enumerate(('minimum','two_color','random','proactive','force_forbidden')):
            tapes.append(Banks(q,mode,100+q*7+i,180).run())
    # The minimum-recourse policy supplies literal path services; proactive policies
    # create actual invalid events, including invalidation during repair operations.
    check(C['actual_first_invalid_events']>0 and C['actual_rebalances']>0 and C['physical_bridge_repairs']>0,'nonvacuous_repairs')
    check(C['actual_service_flip_cases']>0 and C['actual_service_forbidden_cases']>0 and C['actual_invalidation_during_repair']>0,'nonvacuous_service_and_during_repair')
    o=[]
    for n in (4,7,10):
        for k in (2,3,4):
            for r in (1,2,3,4):
                p=1+r*(k-1)
                if p>=k:o.append(overlay_case(n,k,p,n*197+k*17+p,100))
    f=[block_special(n,34+n,160) for n in (7,16,30,65,101)]
    print(json.dumps({'controls':dict(sorted(C.items())),'total_controls_and_counters':sum(C.values()),'physical_bank_tapes':tapes,'overlay_recourse':o,'forest_recourse':f},sort_keys=True,indent=2))
if __name__=='__main__':main()
