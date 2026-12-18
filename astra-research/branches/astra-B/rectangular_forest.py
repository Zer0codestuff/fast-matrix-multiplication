"""Cancellation-aware target forest followed by shared exact CSE."""
from pathlib import Path
import sys,json,subprocess
from rectangular_cse import load,canonical,transpose,optimize

class DenseResidual(Exception):pass

def forest(rows,n,mode,weight,tree_weight=1,max_pairs=None,planner="target_forest.run",extra=()):
    order={};aliases=[];raw=[]
    for r in rows:
        x,sgn=canonical(r)
        if x not in order:order[x]=len(raw);raw.append(x)
        aliases.append((order[x],sgn))
    z=[str(len(raw))]
    z.extend(str(len(r))+' '+ ' '.join(f'{a} {b}' for a,b in r) for r in raw)
    x=subprocess.run(['./'+planner,str(tree_weight),*map(str,extra)],input='\n'.join(z)+'\n',stdout=subprocess.PIPE,text=True,check=True)
    t=x.stdout.splitlines();tree=[tuple(map(int,u.split())) for u in t[:-1]]
    assert sorted(j for j,p,s,c in tree)==list(range(len(raw))) and sum(t[3] for t in tree)==int(t[-1].split()[1])
    residual=[];rec={};targets=[];A=0
    for j,p,s,score in tree:
        row=dict(raw[j])
        if p>=0:
            assert p in rec and s in (-1,1)
            for i,c in rec[p].items():row[i]=row.get(i,0)-s*c
            A+=1
        else: assert s==0
        row={i:c for i,c in row.items() if c}
        current=tuple(sorted(row.items()))
        cst=tree_weight*(len(current)-(p<0))+sum(abs(c)!=1 for i,c in current)
        assert score==cst and current
        residual.append(current)
        got=dict(row)
        if p>=0:
            for i,c in rec[p].items():got[i]=got.get(i,0)+s*c
        rec[j]={i:c for i,c in got.items() if c}
        assert rec[j]==dict(raw[j])
    assert all(dict(r)=={i:s*c for i,c in rec[j].items()} for r,(j,s) in zip(rows,aliases))
    potential_pairs=sum(len(y)*(len(y)-1)//2 for y in residual)
    if max_pairs is not None and potential_pairs>max_pairs:raise DenseResidual(potential_pairs)
    body=optimize(residual,n,mode,weight)
    adds=body['additions']+A;scalars=body['scalars']
    return dict(additions=adds,scalars=scalars,ops=adds+scalars,forest_head_adds=A,
                independent_tree_cost=int(t[-1].split()[1]),forest_tree=tree,forest_aliases=aliases,residual_circuit=body)

def run(name,both=False,prefix="",tree_weight=1,cse_weight=2,planner="target_forest.run",extra=()):
    dims,r,F,w,file=load(name);m,n,p=dims
    ns=[m*n,n*p,p*m]
    weights=sum(abs(x)!=1 for x in w)
    selected=[]
    for t,(rows,n0) in enumerate(zip(F,ns)):
        orientations=[False] if not both else [False,True]
        avail=[]
        for reverse in orientations:
          X,nx=(transpose(rows,n0),r) if reverse else (rows,n0)
          try:q=forest(X,nx,2,cse_weight,tree_weight,max_pairs=5_000_000 if reverse else None,planner=planner,extra=extra)
          except DenseResidual as e:
             print(name,t,'transpose skipped: residual candidate occurrence pairs',str(e),flush=True);continue
          q['orientation']='transpose' if reverse else 'direct'
          q['matrix_source_additions']=q['additions']+(n0-r if reverse else 0)
          q['matrix_source_scalars']=q['scalars']
          delta=(r-n0) if t==2 else 0
          q['circuit_additions']=q['matrix_source_additions']+delta
          q['circuit_ops']=q['circuit_additions']+q['scalars']
          avail.append(q)
          print(name,t,q['orientation'],q['circuit_additions'],q['scalars'],q['independent_tree_cost'],flush=True)
        selected.append(min(avail,key=lambda p:p['circuit_ops']))
    adds=sum(x['circuit_additions'] for x in selected);scalars=sum(x['scalars'] for x in selected)+weights
    concise=dict(additions=adds,scalars=scalars,total_linear=adds+scalars,
                         slots=[{k:v for k,v in x.items() if k not in ('residual_circuit','forest_tree','forest_aliases')} for x in selected])
    Path(f'{prefix}FOREST-{name}-certificate.json').write_text(json.dumps(
       dict(scheme=file,rank=r,weight_scalings=weights,certified_ops=concise,circuits=selected),
       separators=(',',':'))+'\n')
    P=dict(format=dims,rank=r,source=str(file),weight_scalings=weights,same_tensor_verified_by_form_equality=True,
        sign_negation_free=True,results=concise)
    Path(f'{prefix}FOREST-{name}-summary.json').write_text(json.dumps(P,indent=2)+'\n')
    print(json.dumps({k:v if k!='results' else v['total_linear'] for k,v in P.items()}),flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else '13x14x14',both='--both' in sys.argv)
