"""Exact integer-budget replay; each generalized clause is an OR of lower bounds."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('paths',nargs='+');p.add_argument('--tag',required=True)
p.add_argument('--seconds',type=int,default=125);p.add_argument('--nodes',type=int,default=400000);a=p.parse_args()
deadline=time.monotonic()+a.seconds
def prove(C,L,n,b):
    # Drop dominated single clauses and redundant copies; preserve OR semantics.
    C=sorted(set(C),key=lambda p:(-p[1],len(p[0]),p[0]))
    C=[(K,r)for i,(K,r)in enumerate(C)if not any(set(G)<set(K)and u>=r for G,u in C[:i])]
    L=sorted(set(tuple(sorted(set(g)))for g in L),key=lambda x:(len(x),x))
    seen=set()
    def fills(S,k):
        if len(S)==1:yield (k,);return
        for j in range(k+1):
            for v in fills(S[1:],k-j):yield (j,)+v
    def dfs(x,room):
        if x in seen:return True
        if len(seen)>=a.nodes or (len(seen)&511)==0 and time.monotonic()>deadline:raise TimeoutError
        seen.add(x)
        D=[(K,r-sum(x[j]for j in K))for K,r in C]
        D=[(K,r)for K,r in D if r>0];todo=[[(K,r)]for K,r in D]
        for g in L:
            H=[(K,r-sum(x[j]for j in K))for K,r in g]
            if min(r for K,r in H)>0:todo.append(H)
        if not todo:return False
        for O in (sorted(D,key=lambda p:(-p[1]/len(p[0]),len(p[0]))),sorted(D,key=lambda p:(-p[1],len(p[0])))):
            J=set();u=0
            for K,r in O:
                if not J.intersection(K):J.update(K);u+=r
            if u>room:return True
        g=min(todo,key=lambda g:sum(math.comb(len(K)+r-1,r)for K,r in g))
        for K,k in g:
            if k>room:continue
            for h in fills(K,k):
                y=list(x)
                for i,j in zip(K,h):y[i]+=j
                if not dfs(tuple(y),room-k):return False
        return True
    try:return dfs((0,)*n,b),len(seen)
    except TimeoutError:return None,len(seen)
allout=[]
for file in a.paths:
 for E in json.load(open(file)):
    C=[(tuple(z['J']),z['rank']-E['external'])for z in E['cuts']if z['rank']>E['external']]
    L=[]
    for p0 in E['profiles']:
        if not p0['obstruction']:continue
        L.append([(tuple(E['cuts'][i]['J']),E['cuts'][i]['rank'])for i in p0['saturated_indices']])
    W,k=prove(C,L,len(E['lines']),18-E['external'])
    print(E['helpers'],E['axis'],W,k,flush=True)
    allout.append(dict(helpers=E['helpers'],axis=E['axis'],external=E['external'],closed=W,dfs_nodes=k,
                       single_clauses=len(C),hybrid_clauses=len(L)))
with Path('FMM-A973-independent-hybrid-cover-'+a.tag+'.json').open('x')as file:
    json.dump(allout,file,indent=2);file.write('\n')
print('TOTAL',len(allout),sum(x['closed'] is True for x in allout),flush=True)
