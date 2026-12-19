"""Install exact disjoint common-B column recentering in a partial anchor witness."""
from pathlib import Path
from fractions import Fraction as F
import gzip,json,sys,time,hashlib,subprocess
from install_E51_column_aggregate import load,read,normalize,write,norm,eliminate

def run(name):
 t0=time.monotonic();p=Path(name);J=json.loads(p.read_text());S=tuple(J['shape']);d=S[0]//2
 assert J['C_anchor_short_ordinal'] is not None and not J['A_holes']
 f=p.with_name(J['archive'])
 with gzip.open(f,'rt')as z:A,r=load(z);V=list(map(read,z))
 assert S==A and len(V)==r==J['rank'];roots=(p.parent,p.parent/'../astra-E')
 SRC=next((x for s in roots if (x:=s/(J['source'].removesuffix('.txt.gz')+'-tags.json')).exists()));T=json.loads(SRC.read_text());dead=set(J['dropped'])
 tags=[tuple((a,tuple(b),c))for i,(a,b,c)in enumerate(T)if i not in dead];assert len(tags)==r
 D={tag:i for i,tag in enumerate(tags)}
 groups=[];new=V.copy();gone=set();touch=set()
 Bcols={i%S[2]for i in J['B_holes']};W=len(Bcols);assert Bcols==set(range(S[2]-W,S[2]))
 anchor=J['C_anchor_position'];at=J['C_anchor_short_ordinal'];u=len(J['lower_positions'])
 assert tuple(J['lower_positions'])==tuple(range(1,u+1))
 C=[sum(i//S[0]==S[2]-1-j for i in J['C_holes'])for j in range(S[2])]
 plan=[(0,2)]if anchor>=W and at<=min(u,C[anchor]) else []
 # Materialization lists C labels in the order of the stored exact flow, with
 # unassigned labels filled from the unused ordinary inventory.
 labels=[i for i in range(1,d-1)if i!=2];ordered=labels[:u-1];ordered.insert(at-1,0)
 select=[(j,k)for m,j,k,w in J['flow_assignments']if m=='C']
 used={ordered[k-1]for j,k in select if k is not None};free=iter(i for i in labels if i not in used)
 for j,k in select:
    h=J['C_placed_names'][str(j)]if 'C_placed_names'in J else (ordered[k-1]if k is not None else next(free))
    if k is not None and j>=W:plan.append((h,5))
 for h,slot in plan:
    I=[D[t]for j in range(d+1)if (t:=('column',(h,j),slot)) in D]
    assert len(I)>=2 and not touch.intersection(I);touch.update(I)
    base=[norm(V[i][1][1])for i in I];assert all(k==base[0][0]for k,w in base)
    G={i:dict(V[i][1][2])for i in I};rank,relations=eliminate(G);assert rank==len(I)-1 and len(relations)==1,(h,slot,len(I),rank)
    i0=D['column',(h,d),slot];_,q=relations[0];assert q[i0]
    rr={};W0={i:V[i][0]*v for i,(k,v)in zip(I,base,strict=True)};K=base[0][0]
    for i,c in q.items():
        for j,w in G[i].items():rr[j]=rr.get(j,0)+c*w
    assert not any(rr.values());gone.add(i0)
    for i in I:
        if i==i0:continue
        X={j:W0[i]*w for j,w in V[i][1][0]}
        for k,w in V[i0][1][0]:X[k]=X.get(k,0)-W0[i0]*q.get(i,0)*w/q[i0]
        w,A=normalize({k:x for k,x in X.items()if x});assert w;new[i]=w,(A,K,V[i][1][2])
    groups.append(dict(raw_row=h,slot=slot,replay_terms=I,removed=i0,exact_C_zero_coordinates=len(rr),primitive_relation=[(j,str(c))for j,c in sorted(q.items())]))
 assert groups
 n=r-len(gone);stem=p.with_name(f.name.replace(f'_m{r}_',f'_m{n}_').removesuffix('.txt.gz')+'-column-aggregates')
 z=stem.with_name(stem.name+'.txt.gz');sha=hashlib.sha256()
 with gzip.GzipFile(filename=z,mode='wb',mtime=0,compresslevel=3)as z0:
    class Sink:
        def write(self,s):sha.update(s);z0.write(s)
    out=Sink();out.write((' '.join(map(str,('FMMQ1',*S,n)))+'\n').encode())
    for i,(w,U)in enumerate(new):
        if i not in gone:write(out,w,U)
 chk=subprocess.check_output(['./verify_staircase_FMMQ.run',str(z),*(f'{k}:{v}'for k,a in enumerate('ABC')for v in J[a+'_holes'])],text=True)
 test=json.loads(chk);assert test['rank']==n and test['violations']==0
 stem.with_name(stem.name+'.verify.log').write_text(chk)
 O=dict(J,prior_rank=r,rank=n,archive=z.name,sha256_uncompressed=sha.hexdigest(),column_aggregates=groups,verified_exact=test,seconds=time.monotonic()-t0)
 stem.with_name(stem.name+'-certificate.json').write_text(json.dumps(O,indent=2)+'\n')
 print({k:O[k]for k in ('shape','prior_rank','rank','archive','column_aggregates','verified_exact','seconds')},flush=True)
if __name__=='__main__':run(sys.argv[1])
