"""Close all 2/3-term dyad-basis move orbits by merging any communicating local components."""
from binary312_A255_exact_flip_component_orbits import *
from binary312_all_pair_segre import Linear
from binary312_pair_dep import pair
from math import prod

def merge(parts,contacts):
    P=list(range(len(parts)))
    def root(i):
        while P[i]!=i:P[i]=P[P[i]];i=P[i]
        return i
    for i,j,*k in contacts:P[root(j)]=root(i)
    V=defaultdict(list)
    for i,I in enumerate(parts):V[root(i)].extend(I)
    return sorted((sorted(I)for I in V.values()),key=lambda z:(-len(z),tuple(z)))

def axes_deps(Z):
    out=[]
    for h in range(3):
        F=[];N=[]
        for i,Q in enumerate(Z):
            s=set();local_min=len(Q['part'])
            for t in Q['states']:
                D=[pair(t0,h)for t0 in t];s.update(D)
                r=len(Linear(D).p)
                if r<local_min:
                    local_min=r
                    q=dict(component=i,slots=Q['part'],axis=h,scheme=t,rank=r)
                    print('local pair dependency',q,flush=True)
            L=list(Linear(s).p.values())
            F.extend(L);N.extend([i]*len(L))
        r,G,V=rref_kernel(F)
        links={tuple(sorted({N[j]for j in V[i]}))for i in G}
        print('axis',h,'sum dimension',len(F),'joint',r,'coupling',[(list(z),[Z[j]['part']for j in z])for z in sorted(links)],flush=True)
        out.append(dict(h=h,sum_component_spans=len(F),exact_join_rank=r,dependency_components=[list(z)for z in sorted(links)]))
    return out

def run_all(opt):
    T=load_all()[0];assert exact(T)==target
    Q=json.loads(Path('binary312_A255_move_components.json').read_bytes())['components'];cache={};hist=[]
    for depth in range(opt.rounds):
        Y=[];avail=defaultdict(list);done=True
        for i,C in enumerate(Q):
            k=tuple(sorted(C))
            if k not in cache:
                cache[k]=run([T[j]for j in C],C,opt.cap)
            Z=cache[k];Y.append(Z);done&=Z['done']
            if Z['winning']:
                m,U=Z['winning'];r=reduce([t for j,t in enumerate(T)if j not in C]+U)
                assert len(r)<313 and exact(r)==target
                W=dict(winning=dict(component=C,move=m,scheme=sorted(r)))
                opt.output.write_text(json.dumps(W,indent=2));return
            for k,(g,q) in Z['contacts'].items():avail[k].append((i,g,q))
        S=set();ed=[]
        for (k,h,w),P in sorted(avail.items()):
            if k!='closed':continue
            for a,b in list(combinations(P,2))+list(product(avail.get(('open',h,w),[]),P)):
                if a[0]==b[0]:continue
                if tuple(sorted((a[0],b[0])))in S:continue
                S.add(tuple(sorted((a[0],b[0]))));ed.append((a[0],b[0],h,w))
        print('iter',depth,'components',len(Q),'state sum',sum(len(p['states'])for p in Y),'cross pairs',len(ed),'complete',done,flush=True)
        hist.append(dict(round=depth,components=Q,state_sum=sum(len(p['states'])for p in Y),possible_links=ed,complete=done))
        if not ed:
            result=dict(complete_local_orbits=done,orbit_size_product=prod(len(p['states'])for p in Y),rounds=hist,local_orbits=[dict(slots=q['part'],states=len(q['states']),largest_common_factor=max(max(max(Counter(t[h]for t in state).values())for h in range(3))for state in q['states']))for q in Y],pair_spans=axes_deps(Y))
            opt.output.write_text(json.dumps(result,indent=2)+'\n')
            if opt.store_state:
                opt.output.with_name(opt.output.stem+'_all_states.json').write_text(json.dumps([{k:q[k]for k in ('part','states')}for q in Y],separators=(',',':')))
            return
        Q=merge(Q,ed)
    raise RuntimeError('merged orbit did not finish in allotted rounds')
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--cap',type=int,default=30000);P.add_argument('--rounds',type=int,default=10);P.add_argument('--store-state',action='store_true')
    run_all(P.parse_args())
