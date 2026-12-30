#!/usr/bin/env python3
"""Exact finite controls for color-blind schedules and heavy-color certificates."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
import random,json,math
from verify import Graph, C as GRAPH_C

C=Counter()
rng=random.Random(301220261150)
def check(name,cond):
    assert cond,name
    C[name]+=1

def ceilf(x):return (x.numerator+x.denominator-1)//x.denominator

def exact_probability():
    for _ in range(750):
        m=rng.randint(2,8);L=rng.randint(1,min(5,m))
        z=[F(rng.randrange(17),16) for i in range(m)]
        avg=sum(z,F(0))/m
        cov=sum(z[i]*z[j] for i in range(m) for j in range(m) if i!=j)/F(m*(m-1))-avg*avg
        check('exact_negative_covariance',cov==-sum((x-avg)**2 for x in z)/F(m*(m-1))<=0)
        dist=[F(0)]*(L+1)
        for inds in combinations(range(m),L):
            mass=[F(1)]
            for i in inds:
                new=[F(0)]*(len(mass)+1)
                for x,w in enumerate(mass):
                    new[x]+=w*(1-z[i]);new[x+1]+=w*z[i]
                    C['exact_literal_rep_probability_terms']+=2
                mass=new
            for i,w in enumerate(mass):dist[i]+=w/math.comb(m,L)
        mean=sum(i*w for i,w in enumerate(dist))
        var=sum((i-mean)**2*w for i,w in enumerate(dist))
        check('exact_sample_mass_and_mean',sum(dist)==1 and mean==L*avg)
        check('exact_sample_variance_identity',var==L*avg*(1-avg)+L*(L-1)*cov and var<=L)
        if mean>0:
            bad=sum(w for i,w in enumerate(dist) if i<mean/2)
            check('exact_sample_chebyshev',bad<=4*var/(mean*mean))
    # Independently test the heavy-label pigeonhole on actual rational
    # child measures, including arbitrary invalid child distributions.
    for p in range(2,15):
        for b in range(1,p+1):
            alpha=F(1,2*b+2)
            for _ in range(40):
                m=rng.randint(4,40);g=math.ceil(3*m/4)
                masses=[];freq=Counter()
                for j in range(m):
                    q=[F(0)]*p
                    if j<g:
                        for lab in rng.sample(range(p),b):q[lab]+=alpha;freq[lab]+=1
                    rem=1-sum(q)
                    q[rng.randrange(p)]+=rem
                    masses.append(q)
                order=sorted(range(p),key=lambda lab:(-freq[lab],lab))
                S=order[:b]
                check('exact_heavy_frequency_pigeonhole',freq[S[-1]]*p>=g)
                for l in S:
                    av=sum(v[l] for v in masses)/m
                    check('exact_heavy_average_measure',av>=alpha/(2*p))

def parameter_controls():
    delta=F(1,8)
    for k in range(2,9):
        for p in range(k,min(4*k+1,25)):
            r,s=divmod(p,k);eps=delta/(100*(r+1))
            alpha=F(1,k);Cs=[];qs=[]
            for j in range(2,r+2):
                eta=alpha/(2*p);D=ceilf(4/eta);Cs.append(D)
                qs.append(ceilf(F(4*k*p)/(eta*eta*D*eps)))
                if j<=r:alpha=min(F(1,2*k),F(1,2*D))
            q=max([4]+qs);A=max([16*k*p]+[2*k*c for c in Cs])
            T={r:A*q}
            for j in range(r-1,0,-1):T[j]=A*q*T[j+1]
            alpha=F(1,k)
            for j,D in zip(range(2,r+2),Cs):
                eta=alpha/(2*p);L=D*q
                check('exact_union_failure_budget',F(4*k*p)/(eta*eta*L)<=eps)
                if j<=r:
                    check('exact_half_pool_budget',2*k*L*T[j]<=T[j-1])
                    alpha=min(F(1,2*k),F(1,2*D))
                else:check('exact_half_top_budget',2*(s+1)*L<=T[r])
            check('exact_oblivious_population_exponent',T[1]==A**r*q**r)
            check('exact_random_bad_attempt_budget',2*(r-1)*eps/delta<=F(1,50))
            coeff=(1-eps)*F(49,50)/(1+2*(r-1)*(1-eps)/delta)
            check('exact_positive_expectation_coefficient',coeff>0 and coeff<=1)

class Tape:
    """Entire structural tape generated before invoking any coloring policy."""
    def __init__(self,k,p,q,T,L):
        self.k=k;self.p=p;self.r=p//k;self.s=p%k;self.q=q;self.T=T;self.L=L
        self.v=0;self.gid=0;self.events=[];self.bank={};self.centers=defaultdict(list);self.genid=0
        self.fixed_updates=0;self.top_attempts=0
    def add(self,gid,neighbors,want):
        v=self.v;self.v+=1
        self.events.append(('add',v,gid,tuple(sorted(neighbors)),want));self.fixed_updates+=1
        return v
    def rem(self,v):
        self.events.append(('delete',v));self.fixed_updates+=1
    def group(self):self.gid+=1;return self.gid
    def mu_pick(self,block):
        if block['base']:return rng.choice(block['centers'])
        return rng.choice(block['centers'] if rng.randrange(2) else block['allreps'])
    def init(self):
        plans=[]
        for _ in range(self.T[1]):
            group=self.group();vs=[]
            for i in range(self.k):vs.append(self.add(group,vs,i))
            plans.append({'base':True,'centers':tuple(vs),'members':frozenset(vs)})
        self.bank[1]=plans
        self.events.append(('base',plans))
    def choose(self,children,num,L):
        selected=rng.sample(children,num*L)
        reps=[tuple(self.mu_pick(ch) for ch in selected[i*L:(i+1)*L]) for i in range(num)]
        allreps=tuple(v for rep in reps for v in rep)
        check('literal_sampling_distinct_child_blocks',len({id(c) for c in selected})==num*L)
        check('literal_sampling_distinct_rep_identities',len(set(allreps))==num*L)
        for child,v in zip(selected,allreps):check('literal_sample_member_identity',v in child['members'])
        return selected,reps,allreps
    def build(self,j):
        self.genid+=1
        self.events.append(('new_bank',j,self.genid))
        unused=list(self.bank[j-1]);plans=[]
        for _ in range(self.T[j]):
            before=len(unused);chosen,reps,allreps=self.choose(unused,self.k,self.L[j])
            used={id(c) for c in chosen};unused=[x for x in unused if id(x) not in used]
            check('literal_structural_unused_pool',len(unused)==before-self.k*self.L[j])
            B={'base':False,'reps':reps,'allreps':allreps,'centers':[],'members':set().union(*(c['members'] for c in chosen)),
               'j':j,'gen':self.genid}
            self.events.append(('select',B))
            group=self.group()
            for i,rep in enumerate(reps):
                v=self.add(group,set(rep)|set(B['centers']),(j-1)*self.k+i)
                B['centers'].append(v);B['members'].add(v);self.centers[j].append(v)
            self.events.append(('birth',B));plans.append(B)
        self.bank[j]=plans;self.events.append(('bank_done',j,self.genid))
    def reset(self,j):
        self.events.append(('disable',j))
        for l in range(self.r,j-1,-1):
            self.bank.pop(l,None)
            for v in reversed(self.centers[l]):self.rem(v)
            self.centers[l]=[]
        for l in range(j,self.r+1):self.build(l)
    def top(self):
        chosen,reps,allreps=self.choose(self.bank[self.r],self.s+1,self.L['top'])
        B={'reps':reps,'allreps':allreps,'centers':[]}
        self.events.append(('top_select',B));group=self.group()
        for i,rep in enumerate(reps):
            v=self.add(group,set(rep)|set(B['centers']),self.r*self.k+i);B['centers'].append(v)
        self.events.append(('top_finish',B))
        for v in reversed(B['centers']):self.rem(v)
        self.top_attempts+=1
    def make(self,M):
        self.init()
        for j in range(2,self.r+1):self.build(j)
        for t in range(M):
            triggers=[j for j in range(2,self.r+1) if t and t%self.T[j]==0]
            if triggers:self.reset(min(triggers))
            self.top()
        check('literal_fixed_clock_attempts',self.top_attempts==M)
        check('literal_fixed_clock_update_count',self.fixed_updates<=self.k*self.T[1]+2*self.k*sum(self.T[j]*math.ceil(M/self.T[j]) for j in range(2,self.r+1))+2*(self.s+1)*M)
        return self.events

def witnesses(reps,colors,b,q):
    counts=[Counter(colors[v] for v in rep) for rep in reps]
    S=set.intersection(*(set(l for l,n in c.items() if n>=2*q) for c in counts))
    return len(S)>=b

def analyze_tape(tape,forcefreq):
    # The same presampled tape can be replayed with different responses.
    G=Graph(tape.k,tape.p);active={};created={};top=None
    badcounts=Counter();q=tape.q;k=tape.k;r=tape.r
    charged=defaultdict(set);top_success=0;costinvalid=0;randomfail=0;inherited=0
    pending={};genattempts=Counter()
    def bad(j):
        if j==1:return False
        return 8*sum(a['reason'] is not None for a in active[j]['blocks'])>=tape.T[j]
    def scan():
        nonlocal costinvalid
        for j,bank in active.items():
            if j==1:continue
            for st in bank['blocks']:
                if st['reason'] is not None:continue
                B=st['B'];changes=[]
                for v in B['allreps']:
                    # Record events at every update; the event tuple is
                    # immutable and may be charged once at each level.
                    if v in G.last and G.last[v]>st['last_seen'].get(v,st['selected']):
                        changes.append((G.last[v],v));st['last_seen'][v]=G.last[v]
                st['events'].extend(changes)
                if len(st['events'])>=q:
                    st['reason']='cost';costinvalid+=1
                    for event in st['events'][:q]:
                        check('literal_oblivious_unique_level_cost_event',event not in charged[j])
                        charged[j].add(event)
                else:
                    # For small simulated L we use the literal sufficient
                    # success condition, not any asymptotic failure bound.
                    mas=Counter()
                    for v in B['centers']:mas[G.color[v]]+=F(1,2*k)
                    for v in B['allreps']:mas[G.color[v]]+=F(1,2*len(B['allreps']))
                    alpha=min(F(1,2*k),F(q,2*len(B['reps'][0])))
                    check('literal_oblivious_valid_heavy_count',sum(x>=alpha for x in mas.values())>=j*k)
                    check('literal_oblivious_measure_mass',sum(mas.values())==1)
        check('literal_oblivious_total_cost_ledger',q*costinvalid==sum(map(len,charged.values()))<=(r-1)*G.cost)
    for e in tape.events:
        op=e[0]
        if op=='add':
            _,v,gid,nbr,want=e
            w=G.add(gid,nbr,want,force=bool(forcefreq and (G.tick+1)%forcefreq==0))
            check('literal_tape_vertex_identity',v==w)
            # Update pending unfinished parents with all actual changes.
            for st in pending.values():
                for v in st['B']['allreps']:
                    if v in G.last and G.last[v]>st['last_seen'].get(v,st['selected']):
                        st['events'].append((G.last[v],v));st['last_seen'][v]=G.last[v]
            scan()
        elif op=='delete':
            G.delete(e[1]);scan()
        elif op=='base':
            active[1]={'blocks':e[1],'gen':-1}
        elif op=='new_bank':
            j,gen=e[1:];active[j]={'blocks':[],'gen':gen}
        elif op=='select':
            B=e[1];j=B['j'];sample_good=witnesses(B['reps'],G.color,(j-1)*k,q)
            reason=None if sample_good else ('inherited' if bad(j-1) else 'random')
            pending[id(B)]={'B':B,'selected':G.tick,'reason':reason,'events':[],'last_seen':{}}
        elif op=='birth':
            B=e[1];st=pending.pop(id(B));j=B['j']
            if st['reason']=='random':randomfail+=1
            if st['reason']=='inherited':inherited+=1
            if st['reason'] is None and len(st['events'])>=q:
                st['reason']='cost';costinvalid+=1
                for ev in st['events'][:q]:
                    check('literal_oblivious_unique_birth_cost_event',ev not in charged[j]);charged[j].add(ev)
            active[j]['blocks'].append(st);scan()
        elif op=='bank_done':
            j,gen=e[1:];check('literal_complete_fixed_bank',len(active[j]['blocks'])==tape.T[j])
        elif op=='disable':
            j=e[1];check('literal_no_pending_block_on_fixed_reset',not pending)
            for l in list(active):
                if l>=j:del active[l]
        elif op=='top_select':
            B=e[1]
            fail=[j for j in range(2,r+1) if bad(j)]
            if fail:
                j=min(fail);bank=active[j]
                check('literal_lowest_bad_no_inherited_failure',not any(x['reason']=='inherited' for x in bank['blocks']))
                nc=sum(x['reason']=='cost' for x in bank['blocks']);nr=sum(x['reason']=='random' for x in bank['blocks'])
                check('literal_lowest_bad_classification',16*max(nc,nr)>=tape.T[j])
                typ='cost' if 16*nc>=tape.T[j] else 'random';badcounts[typ]+=1
                genattempts[j,bank['gen']]+=1
            else:badcounts['good']+=1
            top={'B':B,'orig':{v:G.color[v] for v in B['allreps']},'sample':witnesses(B['reps'],G.color,r*k,q),'tick':G.tick}
        elif op=='top_finish':
            check('literal_top_same_structural_block',top['B'] is e[1])
            if top['sample']:
                lost=[v for v,l in top['orig'].items() if G.color[v]!=l]
                check('literal_oblivious_successful_top_losses',len(lost)>=q)
                check('literal_oblivious_top_event_times',all(G.last[v]>top['tick'] for v in lost))
                top_success+=1
            top=None
        else:raise AssertionError(op)
    check('literal_fixed_identical_update_count',G.tick==tape.fixed_updates)
    check('literal_bad_attempt_count',sum(badcounts.values())==tape.top_attempts)
    check('literal_cost_bad_attempt_charge',badcounts['cost']<=16*costinvalid)
    check('literal_every_generation_attempt_limit',all(n<=tape.T[j] for (j,gen),n in genattempts.items()))
    check('literal_successful_top_cost',q*top_success<=G.cost)
    G.geometry()
    C['actual_oblivious_tape_updates']+=G.tick
    C['actual_random_failed_births']+=randomfail
    C['actual_inherited_failed_births']+=inherited
    C['actual_oblivious_cost_invalids']+=costinvalid
    C['actual_oblivious_successful_top_attempts']+=top_success
    C['actual_oblivious_good_attempts']+=badcounts['good']
    C['actual_oblivious_cost_bad_attempts']+=badcounts['cost']
    C['actual_oblivious_random_bad_attempts']+=badcounts['random']

def literal_schedules():
    for k,p,q,T,L,M in [
        (2,2,1,{1:24},{'top':8},20),
        (2,3,1,{1:40},{'top':8},20),
        (2,4,1,{1:768,2:24},{2:8,'top':12},48),
        (2,5,1,{1:1280,2:40},{2:8,'top':10},40),
        (2,6,1,{1:512,2:64,3:8},{2:2,3:2,'top':2},64),
        (3,6,1,{1:864,2:18},{2:8,'top':8},18),
    ]:
        tape=Tape(k,p,q,T,L);tape.make(M)
        # Entire random tape constructed once, then two different actual
        # policies run on those very same structural choices.
        for force in (0,13):
            analyze_tape(tape,force)

if __name__=='__main__':
    exact_probability();parameter_controls();literal_schedules()
    for name,val in GRAPH_C.items():C['replay_'+name]=val
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
