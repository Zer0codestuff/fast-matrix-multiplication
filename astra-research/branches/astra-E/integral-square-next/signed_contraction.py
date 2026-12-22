#!/usr/bin/env python3
"""Integral one-sided contraction of ambient Pan vertices (row-copy or column-copy)."""
from signed_uneven import *
import argparse

def row_chart(d,w,groups,tr=False):
    # groups: representative -> sorted cluster, preserving total weight one.
    mp={k:r for r,p in groups.items()for k in p}
    wt={r:sum(w[k]for k in gs)for r,gs in groups.items()}
    assert set(mp)==set(range(d)) and len(mp)==sum(map(len,groups.values())) and sum(wt.values())==1
    s=d-1;assert s in wt and wt[s]==1
    ids={j:u for u,j in enumerate(j for j in sorted(wt)if j!=s)}
    m=len(ids)
    E=[];P=[]
    for j in range(d):
        r=mp[j]
        E.append({k:-wt[i]for i,k in ids.items()if wt[i]}if r==s else {ids[r]:1})
        # P[i,j] = w_i delta_ij - w_j * merged_weight(j), on the
        # representative columns; all other columns are zero.
        P.append({k:int(i==j)*w[i]-w[j]*wt[j]for i,k in ids.items()
                  if int(i==j)*w[i]!=w[j]*wt[j]} if j in groups else {})
    if tr:E,P=P,E
    for i in range(m):
        assert sum(w[j]*E[j].get(i,0)for j in range(d))==0
        assert sum(w[j]*P[j].get(i,0)for j in range(d))==0
    for i,j in product(range(m),repeat=2):
        assert sum(w[h]*P[h].get(i,0)*E[h].get(j,0)for h in range(d))==(i==j)
    return E,P,m

def make_chart(d,w,merge,flip=False):
    # merge = (kept representative first, remaining labels subsequently)
    Q={j:(j,)for j in range(d)}
    for g in merge:
        for i in g[1:]:del Q[i]
        Q[g[0]]=tuple(g)
    return row_chart(d,w,Q,tr=flip)

def layout_C(d,s):
    w=(1,)*(d//2)+(-1,)*(d//2)+(1,)
    E=[];P=[];N=[]
    for a in range(3):
        q,p=[],[];off=0
        for g,b in s[a]:
            U,V,m=make_chart(d,w,g,b)
            q.extend({i+off:c for i,c in t.items()}for t in U);p.extend({i+off:c for i,c in t.items()}for t in V)
            off+=m
        E.append(q);P.append(p);N.append(off)
    assert len(set(N))==1;n=N[0]
    X=[[
      {i*n+j:u*v for i,u in E[a][h*d+x].items()for j,v in P[(a+1)%3][g*d+y].items()}
      for h,g,x,y in product(range(2),range(2),range(d),range(d))]
      for a in range(3)]
    return n,w,X

def physical(d,s,T):
    n,w,X=layout_C(d,s);cache={}
    def row(a,z):
        j=(a,z)
        if j not in cache:
            D=defaultdict(int)
            for i,c in z:
                for j0,k in X[a][i].items():D[j0]+=c*k
            cache[j]={i:k for i,k in D.items()if k}
        return cache[j]
    Z=[]
    for a,y,l in T:
        U=tuple(row(i,y[i])for i in range(3))
        if all(U):Z.append((a,U))
    return n,Z

def masks(d,pool):
    M=np.zeros((len(pool),3,4*d*d+1),dtype=bool)
    for it,s in enumerate(pool):
        e=[];p=[]
        for a in range(3):
            U,V=[],[]
            for gs,b in s[a]:
                absent={j for g in gs for j in g[1:]}
                if b:U.append(absent);V.append(set())
                else:U.append(set());V.append(absent)
            e.append(U);p.append(V)
        for a,h,g,i,j in product(range(3),range(2),range(2),range(d),range(d)):
            M[it,a,(2*h+g)*d*d+i*d+j]=i not in e[a][h] and j not in p[(a+1)%3][g]
    return M

def candidates(n,d,stage=0):
    m=d-1;q=d//2
    assert n==2*m-2
    one=[((0,q),),((q,0),),((0,1),),((q,q+1),)]
    two=[((0,q,q+1),),((q,0,1),),((0,1,q),),((q,q+1,0),),((0,1,2),),((q,q+1,q+2),),
         ((0,q),(1,q+1)),((q,0),(q+1,1)),((0,q),(q+1,1)),((q,0),(1,q+1)),((0,1),(q,q+1))]
    choices=[]
    for x,y in product(one,repeat=2):
        B=((x,y),)*3
        for bits in range(64):
            choices.append(tuple(tuple((u,bool(bits&(1<<(2*a+h))))for h,u in enumerate(s))for a,s in enumerate(B)))
    for g in two:
        for T in product(range(2),repeat=3):
            for bits in range(8):
                choices.append(tuple(tuple((g,bool(bits>>a&1))if h==T[a] else ((),False)for h in range(2))for a in range(3)))
    if stage:
        # Stagger the pairs across the three vertices, preserving the
        # unknown anchor and the ± classes; at most three pairs are needed.
        for x,y in product(one,repeat=2):
          for v in [(0,0,1),(0,1,1),(0,1,2)]:
            for z in [(0,0,0),(0,0,1),(0,1,0),(0,1,2)]:
              for h0 in range(2):
                U=[]
                for a in range(3):
                    g=[]
                    for h,T in enumerate((x,y)):
                        j=tuple(j+((v if h==h0 else z)[a])for j in T[0])
                        if max(j)>=d-1 or (j[0]<q)!=(T[0][0]<q)or(j[1]<q)!=(T[0][1]<q):break
                        g.append((j,))
                    if len(g)!=2:break
                    U.append(tuple(g))
                if len(U)!=3:continue
                for bits in range(64):
                    choices.append(tuple(tuple((u,bool(bits&(1<<(2*a+h))))for h,u in enumerate(s))for a,s in enumerate(U)))
    return list(dict.fromkeys(choices))
def sel_count(T,d,pool):
    ids=np.full((3,len(T),3),4*d*d,dtype=np.int32)
    for i,(_,r,_)in enumerate(T):
        for a,row in enumerate(r):
            for j,(k,c)in enumerate(row):ids[a,i,j]=k
    N=[]
    for p in range(0,len(pool),64):
        M=masks(d,pool[p:p+64])
        good=np.ones((len(M),len(T)),dtype=bool)
        for a in range(3):good&=np.any(M[:,a,ids[a,:,:]],axis=2)
        N.extend(good.sum(axis=1).tolist())
    return N
def main():
    arg=argparse.ArgumentParser();arg.add_argument('n',type=int);arg.add_argument('--stagger',action='store_true');arg.add_argument('--num',type=int,default=12);u=arg.parse_args()
    n=u.n;d=n//2+2;T=template(d);C=candidates(n,d,u.stagger);P=sel_count(T,d,C)
    print('raw',n,len(C),min(P),max(P),Counter(P).most_common(10),flush=True)
    order=sorted(range(len(C)),key=lambda i:(P[i],i))
    selected=order[:u.num]
    # Some high-raw homogeneous layouts admit more exact algebraic merges.
    extra=sorted((i for i in range(len(C))if all(C[i][a]==C[i][0]for a in range(3))),key=lambda i:(P[i],i))
    selected=list(dict.fromkeys(selected+extra[:14]))
    cand=[];best=None
    for i in selected:
        p,R=physical(d,C[i],T);assert p==n and len(R)<=P[i]
        Z=fused(R)
        rec=dict(plan=C[i],index=i,raw_upper=P[i],true_nonzero=len(R),active=len(Z));cand.append(rec)
        print(rec,flush=True)
        if best is None or len(Z)<len(best[0]):best=Z,rec
    Z,b=best
    pf=H/f'signed-one-sided-{n}-m{len(Z)}.json.gz'
    obj=dict(n=n,products=len(Z),terms=Z,details=dict(anchor=d-1,d=d,mode='trace coefficients',plan=b,
              base_source_sha=sh(S/'signed_pan7.py'),signed_proof_sha=sh(S/'SIGNED-PAN-CHECKPOINT.md')))
    pf.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0))
    p=H/f'signed-one-sided-{n}-census.json';p.write_text(json.dumps(dict(size=n,ambient=d,cases=len(C),
         raw_support_histogram=sorted(Counter(P).items()),compiled=cand,artifact=pf.name,artifact_sha=sh(pf)),indent=2)+'\n')
    print(p,sh(p),pf,sh(pf),flush=True)
if __name__=='__main__':main()
