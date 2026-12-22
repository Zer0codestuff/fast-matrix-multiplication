#!/usr/bin/env python3
from pathlib import Path
import numpy as np
from itertools import product
import json
p=Path(__file__).parent
gl=json.loads((p/'F588_ALL_STRASSEN_GL2_SUPPORTS.json').read_text())
co=json.loads((p/'F588_MASK_AUTOMATA_SCREEN.json').read_text())
TM=np.array([co['templates'][0],*[tpl for tpl,w in gl['patterns'] if len(tpl)==8]],dtype=np.int16) if False else None
templates=[co['templates'][0]]+[tpl for tpl,w in gl['patterns']]
ST=np.array(list(product((0,1),repeat=3)),dtype=np.int8)
L=np.empty((15,2,16),dtype=np.int8)
for D,q,mask in product(range(15),range(2),range(16)):
    good=mask & (~D if q else 15)
    L[D,q,mask]=(-1 if not good else 0 if good & ~D else 1)

def matrices(D):
    each=np.zeros((len(templates),8,8),dtype=np.int8)
    for k in (7,8):
        choices=[i for i,t in enumerate(templates) if len(t)==k]
        temp=np.array([templates[i] for i in choices],dtype=np.int16)
        ns=L[np.array(D)[None,None,None,:],ST[None,:,None,:],temp[:,None,:,:]]
        live=np.all(ns>=0,axis=3)
        idx=4*ns[:,:,:,0]+2*ns[:,:,:,1]+ns[:,:,:,2]
        mat=each[choices].copy()
        for w in range(8): mat[:,:,w]=np.sum(np.logical_and(live,idx==w),axis=2)
        each[choices]=mat
    return each
def reachable(m,s):
    res={s}
    while True:
        t=res|{j for i in res for j in np.nonzero(m[i])[0]}
        if t==res:return sorted(t)
        res=t
def rho(m):
    return float(np.max(np.abs(np.linalg.eigvals(m))))
def evaluate(D):
    M=matrices(D)
    alive=np.ones(8,dtype=bool)
    for _ in range(9):alive=(M[0]@alive)>0
    M[:,~alive,:]=0;M[:,:,~alive]=0
    if not alive[0]:return None
    dct={}
    for i,mat in enumerate(M):dct.setdefault(mat.tobytes(),i)
    ids=list(dct.values())
    Mt=M[ids]
    # fixed controls: every reachable phase uses the same symbolic template.
    costs=[]
    for mat in Mt:
        rc=reachable(mat,0)
        costs.append(rho(mat[np.ix_(rc,rc)]))
    ix=min(range(len(costs)),key=costs.__getitem__)
    phase_rows=[];row_tids=[]
    for i in range(8):
        dd={}
        for tid,j in enumerate(M[:,i,:]):dd.setdefault(tuple(int(q) for q in j),tid)
        undominated=[(j,k) for j,k in dd.items() if not any(j!=l and all(a<=b for a,b in zip(l,j)) for l in dd)]
        phase_rows.append(np.array([j for j,k in undominated],dtype=float))
        row_tids.append([k for j,k in undominated])
    v=alive.astype(float)
    policy=None
    for _ in range(200):
        choices=[int(np.argmin(rows@v)) for rows in phase_rows]
        v=np.array([rows[i]@v for rows,i in zip(phase_rows,choices)])/8.0
        policy=[row_tids[s][i] for s,i in enumerate(choices)]
    polmat=M[policy,np.arange(8),:]
    rc=reachable(polmat,0)
    dyn=rho(polmat[np.ix_(rc,rc)])
    return {'D':D,'raw_templates':len(M),'unique_matrices':len(Mt),'best_fixed_pf':costs[ix],'best_fixed_template_id':ids[ix],
            'candidate_policy':policy,'candidate_pf':dyn,'gain_log2':float(np.log2(costs[ix]/dyn)),
            'dynamic_nondominated_row_counts':[len(x) for x in phase_rows],
            'all_fixed_matrices_pf':[[i,k] for i,k in zip(ids,costs)],
            'fixed_best_matrix':M[ids[ix]].tolist(),'candidate_matrix':polmat.tolist()}
if __name__=='__main__':
    tests=list(dict.fromkeys([tuple(x['D']) for x in co['result']]+[(1,1,1),(8,8,8),(9,9,9),(10,12,9),(10,12,6)]))
    ans=[x for D in tests if (x:=evaluate(D)) is not None]
    ans.sort(key=lambda x:-x['gain_log2'])
    (p/'F588_FULL_GL2_MATCHED_SCREEN.json').write_text(json.dumps(ans,indent=1)+'\n')
    print(json.dumps([{k:v for k,v in x.items() if k not in ('all_fixed_matrices_pf','candidate_matrix','fixed_best_matrix')} for x in ans[:8]],indent=1))
