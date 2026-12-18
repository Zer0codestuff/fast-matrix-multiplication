"""Verify the split-only geometries carrying one bridge leaf into all 70 shapes."""
from pathlib import Path
from functools import lru_cache
import itertools,csv,gzip,json,math,sys
from scheme_source import FMM
C=Path('../astra-C')

def shape(s):return tuple(sorted(map(int,s.split('x'))))

def split(root,leaves):
 @lru_cache(None)
 def volume(i):return sum(math.prod(v) for k,v in enumerate(leaves) if i>>k&1)
 @lru_cache(None)
 def recur(d,avail):
    if avail.bit_count()==1:
        k=avail.bit_length()-1
        return dict(shape=d,leaf=k) if leaves[k]==d else None
    if math.prod(d)!=volume(avail):return None
    for axis,n in enumerate(d):
        for k in range(1,n):
            X=tuple(sorted(d[:axis]+(k,)+d[axis+1:]));Y=tuple(sorted(d[:axis]+(n-k,)+d[axis+1:]));m=avail
            while True:
                m=(m-1)&avail
                if not m:break
                if math.prod(X)!=volume(m):continue
                A=recur(X,m)
                if A is None:continue
                B=recur(Y,avail^m)
                if B is not None:return dict(shape=d,split_axis=axis,pieces=[A,B])
    return None
 return recur(root,(1<<len(leaves))-1)

if __name__=='__main__':
 J=json.loads(Path('B-C-TRANSFER-CERTIFICATES.json').read_text());out={}
 with gzip.open(FMM/'baselines.json.gz','rt') as f:raw=json.load(f)['ranks']
 rank={k:{tuple(sorted(x[:3])):x[3] for x in v} for k,v in raw.items() if isinstance(v,list)}
 for X in csv.DictReader(open(C/'C-FMM-17-closure-changes.csv')):
    leaf=[r.split(':') for r in X['leaves'].split()];L=[s for s,p in leaf if p=='local_bridge'];assert len(L)==1 and L[0] in J
    q=J[L[0]];assert q['new_rank']+1==q['original_rank'] and q['linear_overhead']==13
    D=shape(X['shape']);Y=split(D,[shape(s) for s,p in leaf]);assert Y is not None,(D,leaf)
    old,new=int(X['previous_closure']),int(X['new_closure']);ranks=[J[s]['new_rank'] if p=='local_bridge' else rank[p][shape(s)] for s,p in leaf]
    assert sum(ranks)==new and sum(a+int(p=='local_bridge') for a,(s,p) in zip(ranks,leaf))==old==new+1
    out[X['shape']]=dict(split_witness=Y,leaves=leaf,bridge_leaf=L[0],new_leaf_ranks=ranks,new_rank=new,old_rank_same_tree=old,
       linear_overhead_same_tree=13,additions_overhead_same_tree=4,scalings_overhead_same_tree=9)
 assert len(out)==70
 Path('B-C-SPLIT-TRANSFER-CERTIFICATES.json').write_text(json.dumps(out,indent=2)+'\n')
 print(len(out),'verified geometries with exactly one improved bridge leaf; same-tree overhead at most 13, including',len(out)-len(J),'derived shapes')
