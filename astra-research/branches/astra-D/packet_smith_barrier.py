"""Conservation-of-packets barrier for arbitrary local refactorizations in a fixed partition."""
from verify_tensor import read
from invariant_gauge import val3,norm
from pathlib import Path
from collections import Counter,defaultdict
import argparse,math,json
import numpy as np
def parts(R,n,links,type_):
    G=[list(range(n)), [1]*n]
    def get(x):
        while G[0][x]!=x:
            G[0][x]=G[0][G[0][x]];x=G[0][x]
        return x
    def add(a,b):
        a,b=get(a),get(b)
        if a==b:return
        if G[1][a]<G[1][b]:a,b=b,a
        G[0][b]=a;G[1][a]+=G[1][b]
    for ax in range(3):
        eq={}
        for i,(_,a) in enumerate(R):
            sg=1 if a[ax][0][1]>0 else -1
            k=tuple((p,sg*v) for p,v in a[ax])
            if k in eq:add(i,eq[k])
            else:eq[k]=i
    if type_=='same-axis-and-initial-neutral-contacts':
        for c in links:
            if c['can_attach_without_deficit']:
                for j in c['external_ids']:add(c['group'][0],j)
    packet=defaultdict(list)
    for i in range(n):packet[get(i)].append(i)
    return list(packet.values())
def elementary(M,mod,skip):
    r,jj=0,M.shape[1];m=M.shape[0]
    for j in range(jj):
        z=np.flatnonzero(M[r:,j]%skip)
        if not len(z):continue
        row=r+int(z[0]);M[[row,r]]=M[[r,row]]
        c=pow(int(M[r,j]),-1,mod)
        # Clear both the pivot column and its powered elementary cofactors;
        # previous unit columns are already zero on rows >= r.
        M[r+1:,:] = (M[r+1:,:] - ((M[r+1:,j]*c)%mod)[:,None]*M[r,:][None,:])%mod
        r+=1
        if r==m:break
    return r
def smith_part(R,idx,ns,ax):
    a,b,c=ax,(ax+1)%3,(ax+2)%3
    M=np.zeros((ns[a],ns[b]*ns[c]),np.int16)
    for j in idx:
        w,f=R[j]
        if val3(w)>=0:continue
        assert (9*w).denominator==1
        for bi,s in f[b]:
            for ci,t in f[c]:
                v=int(9*w)*s*t
                for ai,r in f[a]:M[ai,bi*ns[c]+ci]=(int(M[ai,bi*ns[c]+ci])+v*r)%9
    d2=elementary(M,9,3); assert bool(np.all(M[d2:]%3==0))
    d1=elementary(M[d2:]//3,3,3)
    return [int(d2),int(d1)]
def run(path,links):
    ds,tt,ring,_,sha=read(path);n,m,p=ds
    ns=[n*m,m*p,p*n];R=[norm(a,w) for w,*a in tt];k=len(R)
    V=[val3(w) for w,_ in R]
    assert links['sha']==sha
    report={}
    for mode in ('same-axis-only','same-axis-and-initial-neutral-contacts'):
        f=parts(R,k,links['rows'],mode);results=[]
        for ids in f:
            v=[V[j] for j in ids if V[j]<0]
            if not v:continue
            block=[smith_part(R,ids,ns,ax) for ax in range(3)]
            count=max(u+t for u,t in block)
            deficit=max(2*u+t for u,t in block)
            assert count<=len(v) and deficit<=-sum(v)
            results.append(dict(ids=ids,dirty=[j for j in ids if V[j]<0],original_deficit=-sum(v),modes=block,LB_dirty=count,LB_deficit=deficit))
        report[mode]=dict(sizes=dict(Counter(map(len,f))),total_LB_dirty=sum(x['LB_dirty'] for x in results),
            total_LB_deficit=sum(x['LB_deficit'] for x in results),defective_packets=results)
    return dict(name=path.name,sha=sha,dirty=sum(t<0 for t in V),deficit=-sum(min(t,0) for t in V),report=report)
if __name__=='__main__':
    A=Path('../astra-A/FMM-A36-target-first-scheme.json');O=Path('../../../.local/ref/matmul/7x7x9_m313_Q.json')
    q=json.load(open('smith_contacts_A36_result.json'))
    rows=[run(t,u) for t,u in zip((A,O),q,strict=True)]
    Path('packet_smith_barrier_result.json').write_text(json.dumps(rows,indent=2)+'\n')
    for r in rows:
        print(r['name'],r['dirty'],r['deficit'],{m:{k:v for k,v in x.items() if k!='defective_packets'} for m,x in r['report'].items()})
