#!/usr/bin/env python3
"""Natural masked-MM phases: three independent no-consecutive-in-D pair automata."""
from itertools import product, permutations
import contextlib,io,json
import numpy as np
from pathlib import Path
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,CLASSICAL

def block_masks(terms):
    out=[]
    for u,v,w in terms:
        w=tuple(w[i*2+j] for j,i in product(range(2),repeat=2))
        out.append(tuple(sum((x!=0)<<i for i,x in enumerate(g)) for g in (u,v,w)))
    return out

edges=((0,1),(1,2),(2,0))
base=block_masks(STRASSEN)
def isotopy(perm,flips):
    new=[]
    for term in base:
        row=[0]*3
        for edge,mask in zip(edges,term):
            u,v=map(perm.__getitem__,edge)
            if (u,v) in edges:
                j=edges.index((u,v)); reverse=False
            else:
                j=edges.index((v,u)); reverse=True
            for b in range(4):
                if mask>>b&1:
                    i,k=divmod(b,2)
                    i^=flips[u]; k^=flips[v]
                    if reverse:i,k=k,i
                    row[j]|=1<<(2*i+k)
        new.append(tuple(row))
    return tuple(sorted(new))
templates=[tuple(sorted(block_masks(CLASSICAL))),*sorted({isotopy(p,b) for p in permutations(range(3)) for b in product((0,1),repeat=3)})]
cases=np.array(list(product(range(15),repeat=3)),dtype=np.int16)
ST=list(product((0,1),repeat=3))
C,T,S=len(cases),len(templates),len(ST)
M=np.zeros((C,T,S,S),dtype=np.int8)
next_state=np.empty((15,2,16),dtype=np.int8)
for D,q,mask in product(range(15),range(2),range(16)):
    good=mask & (~D if q else 15)
    next_state[D,q,mask] = (-1 if not good else 0 if good & ~D else 1)
for j,temp in enumerate(templates):
    for i,st in enumerate(ST):
        for row in temp:
            ns=[next_state[cases[:,e],st[e],row[e]] for e in range(3)]
            ok=np.logical_and.reduce([n>=0 for n in ns])
            targets=4*ns[0]+2*ns[1]+ns[2]
            M[np.arange(C)[ok],j,i,targets[ok]]+=1
# Exact finite-depth support extinction for all states; all DFA states accept length 0.
alive=np.ones((C,S),dtype=bool)
for _ in range(S+1):
    nxt=np.einsum('cij,cj->ci',M[:,0],alive)>0
    if np.array_equal(nxt,alive):break
    alive=nxt
assert np.array_equal(np.einsum('cij,cj->ci',M[:,0],alive)>0,alive)
Md=M.astype(np.float64)
opt=alive.astype(np.float64)
fix=np.broadcast_to(opt[:,None,:],(C,T,S)).copy()
samples={}
for m in range(1,111):
    opt=np.min(np.einsum('ctij,cj->cti',Md,opt),axis=1)*alive
    fix=np.einsum('ctij,ctj->cti',Md,fix)*alive[:,None,:]
    if m in (45,80,110):
        ids=np.argmin(fix[:,:,0],axis=1)
        good=alive[:,0]
        ex_opt=np.zeros(C)
        ex_fix=np.zeros(C)
        ex_opt[good]=np.log2(opt[good,0])/m
        ex_fix[good]=np.log2(fix[np.arange(C)[good],ids[good],0])/m
        diff=ex_fix-ex_opt
        samples[m]=(ex_opt,ex_fix,ids,diff)
ex_opt,ex_fix,ids,diff=samples[110]
choose=np.argsort(-diff)[:100]
out=[]
for j in choose:
    cand=np.argmin(np.einsum('tij,j->ti',Md[j],opt[j]),axis=0)
    out.append({'D':cases[j].tolist(),'state_list':ST,'dynamic':float(ex_opt[j]),'best_fixed':float(ex_fix[j]),'fixed_template':int(ids[j]),'gap':float(diff[j]),'gap45':float(samples[45][3][j]),'gap80':float(samples[80][3][j]),'alive':alive[j].tolist(),'last_dynamic_policy':cand.tolist(),'all_matrices':M[j].tolist()})
target=Path(__file__).with_name('F588_MASK_AUTOMATA_SCREEN.json')
target.write_text(json.dumps({'cases':C,'templates':templates,'result':out},indent=1)+'\n')
print(json.dumps({'cases':C,'templates':T,'top':[{k:v for k,v in x.items() if k not in ('all_matrices','state_list')} for x in out[:12]]},indent=1))
