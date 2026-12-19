"""Complete local scout for W-line-supported width<=5 with >=2 constraints over F2."""
from pathlib import Path
import json
from itertools import chain,combinations,product
from collections import defaultdict,Counter
from argparse import ArgumentParser
import binary312_A255_fixedW_small_nonlinear_fibers as F
from binary312_small_rank_packets_complete6_replay import exact,reduce,target,load_all
F.chain=chain

def run(opt):
    T=load_all()[0];assert exact(T)==target
    Q=defaultdict(list)
    for i,(_,_,w) in enumerate(T):Q[w].append(i)
    V=sorted(Q); lines=[(a,b,a^b) for a,b in combinations(V,2) if a^b in Q and a^b>b]
    C=set()
    for line in lines:
        # lspan pools contain the zero coset and at most one other coset.
        I=set(line)|{0}; 
        pools=defaultdict(list)
        for w in V:
            if w not in I:pools[min(w^v for v in I)].extend(Q[w])
        for P in product(*(Q[w] for w in line)):
            R=tuple(sorted(P));H=[i for w in line for i in Q[w] if i not in P]
            for added in combinations(H,2):C.add(tuple(sorted(R+added)))
            for pool in pools.values():
                for j in pool:
                    for k in H:C.add(tuple(sorted(R+(j,k))))
                for added in combinations(pool,2):C.add(tuple(sorted(R+added)))
            for a in H:C.add(tuple(sorted(R+(a,))))
    C=sorted((I for I in C if min(I)<275<=max(I)),key=lambda I:(len(I),I))
    ns=Counter(); A=[];T0=tuple(sorted(T));done=set();genuine=[]
    print('lines',len(lines),'mixed candidates',len(C),flush=True)
    for j,I in enumerate(C):
        Z=F.local(T,list(I),opt)
        ns['candidates']+=1; ns['completed']+=bool(Z['completed']);ns['solutions']+=Z['solutions']
        if not Z['completed']: print('INCOMPLETE',I,Z['ticks'],flush=True)
        directions={i:T[i][2] for i in I}
        base=defaultdict(list)
        for i in I:base[directions[i]].append(T[i])
        for x in Z['samples']:
            changed=dict(x['updated'])
            after=defaultdict(list)
            for i,Q0 in changed.items():after[directions[i]].append(tuple(Q0))
            changed_families=[w for w in base if exact(base[w])!=exact(after[w])]
            if len(changed_families)<2:continue
            R=tuple(sorted( tuple(changed[i]) if i in changed else t for i,t in enumerate(T) if i not in I or i in changed ))
            assert exact(R)==target
            R=tuple(sorted(reduce(R)))
            if R==T0 or R in done:continue
            done.add(R);genuine.append(dict(slots=I,directions=len(changed_families),scheme=R))
            if len(R)<313:print('WIN',len(R),I,flush=True)
        if j%100==0 or len(genuine)>len(A):
            if len(genuine)>len(A):
                print('new mixed types',I,'total',len(genuine),flush=True);A=list(genuine)
            print('progress',j+1,len(C),dict(ns),flush=True)
            opt.output.write_text(json.dumps(dict(lines=len(lines),total_candidates=len(C),counts=ns,genuine=genuine),separators=(',',':'))+'\n')
        if any(len(q['scheme'])<313 for q in genuine):break
    opt.output.write_text(json.dumps(dict(lines=len(lines),total_candidates=len(C),counts=ns,genuine=genuine),separators=(',',':'))+'\n')

if __name__=='__main__':
    P=ArgumentParser();P.add_argument('output',type=Path);P.add_argument('--seconds',type=int,default=5);P.add_argument('--cap',type=int,default=1500000);P.add_argument('--maxdim',type=int,default=5);P.add_argument('--save',type=int,default=500)
    run(P.parse_args())
