#!/usr/bin/env python3
"""Compact exact proof for a heterogeneous D1069/paired-Pan composition."""
from replay import *
from collections import Counter
import hashlib

def coefficients(R):
    m=len(R);lo=[]
    for a in range(3):
        q=max(i for t in R for i in t[a])+1
        lo.append(q)
    S=np.zeros(tuple(lo),dtype=np.int64)
    for t in R:
        U=sorted(t[0]);V=sorted(t[1]);W=sorted(t[2])
        M=(np.array([t[0][j]for j in U],dtype=np.int64)[:,None,None]*
           np.array([t[1][j]for j in V],dtype=np.int64)[None,:,None]*
           np.array([t[2][j]for j in W],dtype=np.int64)[None,None,:])
        S[np.ix_(U,V,W)]+=M
    return S
def entries(sh,offset=(0,0,0)):
    a,b,c=sh
    return [((i*b+j)+offset[0],(j*c+k)+offset[1],(i*c+k)+offset[2])for i,j,k in itertools.product(range(a),range(b),range(c))]
def naive_map(sh,o=(0,0,0)):
    return [{(i,j):{i*s[1]+j+d:1}for i,j in itertools.product(range(s[0]),range(s[1]))}
        for s,d in zip(dims(sh),o,strict=True)]
def verify_pair(s,t,o):
    off=tuple(a*b for a,b in dims(s));F=naive_map(s);G=naive_map(t,off)
    R=pair_terms(s,t,F,G,o)
    S=coefficients(R);goal=np.zeros_like(S)
    for i in entries(s)+entries(t,off):goal[i]=1
    assert np.array_equal(S,goal)
    return dict(S=s,T=t,overlap=o,products=len(R),ordered_coefficients=S.size,signed_boundary_integers=True),R
def count_linear(R,sizes):
    # Separate exact stage compiler, used on both control and candidate.
    H0=H
    sys.path.insert(0,str(H0.parent/'integral720-schedule'))
    from linear import cse,reverse,validate,transpose_rows
    from freeze import actual_output,orientation,executable
    import importlib.util
    q=importlib.util.spec_from_file_location('std_replay_prev',H0.parent/'integral720-schedule'/'replay.py')
    v=importlib.util.module_from_spec(q);q.loader.exec_module(v)
    L=[list(x)for x in zip(*R,strict=True)]
    D=[]
    for a,t,w in zip(range(3),L,sizes,strict=True):
        M=t if a<2 else transpose_rows(t,w)
        k=w if a<2 else len(R)
        S=min([cse(M,k,d,2,normalize=d) for d in (1,2)],key=lambda o:len(o["gates"]))
        validate(S,M);D.append(S)
    Z=actual_output(D[2],[1 if a*b>0 else -1 for a,b in zip(D[0]['outputs'],D[1]['outputs'],strict=True)])
    g,e=orientation(Z,tries=3)
    X=[executable(dict(t,outputs=list(map(abs,t['outputs']))))for t in D[:2]]+[executable(Z,g)]
    Q=[v.symbolic(d)for d in X];Q[2]=transpose_rows(Q[2],len(R))
    for L0,L1 in zip(zip(*Q,strict=True),R,strict=True):
        assert math.prod(v.match(a,b)for a,b in zip(L0,L1,strict=True))==1
    cnt=[len(a['gates'])for a in X]
    return dict(add_sub=cnt,total=sum(cnt),cost_model='actual signed gates, negate=0-x'),X
def main():
    C,K=load_prices(48)
    name=H/'fast-matched-pairs.json'
    A=json.loads(name.read_text())['output']
    target=tuple(sorted(map(int,sys.argv[1:]))) if len(sys.argv)>1 else (33,37,39)
    w=next(u for u in A if tuple(u['target'])==target)
    c=w['candidate'];config=tuple(tuple(tuple(A)for A in x)for x in c['config'])
    layout=tuple(zip(*(spec(a,x)for a,x in enumerate(config))))
    hist=[];cmap=[]
    for i in range(48):
        s,R,n=rawmaps(config,i,layout)
        hist.append(s)
        entry=dict(slot=i,shape=s,checksums=[hashlib.sha256(z.astype('<i8',copy=False).tobytes()).hexdigest()for z in R],
                   coefficient_counts=[z.size for z in R],nonzero=[int(np.count_nonzero(z))for z in R])
        cmap.append(entry)
    rents=[C[tuple(sorted(t))]if min(t)else 0 for t in hist]
    cat,edges=best_pairs(hist,rents)
    print('nominal',c['n'],w['GL2_no_pair'],'ordinary',sum(rents),'paired',cat,edges,flush=True)
    leaves={}
    for s in sorted(set(hist)):
        if not min(s):continue
        L,p=simple(s,C,K);N=dims(s)
        V=[tuple({i:int(c)for i,c in enumerate(a.ravel())if c}for a in t)for t in zip(*L,strict=True)]
        Q=check(s,V);assert Q['rank']<=C[tuple(sorted(s))]
        leaves[s]=[Q,p,V]
        print('leaf',s,Q['rank'],p,flush=True)
    edges0=[];picks=set()
    for i,j,r,o in edges:
        p,R=verify_pair(hist[i],hist[j],o)
        s,t=hist[i],hist[j];off=tuple(a*b for a,b in dims(s))
        H0=leaves[s][2]+[tuple({i+b:z for i,z in a.items()}for a,b in zip(v,off,strict=True))for v in leaves[t][2]]
        N=tuple(a+b for a,b in zip(off,(a*b for a,b in dims(t)),strict=True))
        X,L=count_linear(R,N);Y,Q=count_linear(H0,N)
        edges0.append(dict(i=i,j=j,local_coefficients=p,ordinary=[leaves[s][0]['rank'],leaves[t][0]['rank']],
            exactly_verified_linear_pair=X,exactly_verified_linear_ordinary=Y,stages_pair=L,stages_ordinary=Q))
        print('local',i,j,p['products'],len(H0),X,Y,flush=True)
        picks.update((i,j))
    candidate=sum(leaves[s][0]['rank']for i,s in enumerate(hist)if min(s)and i not in picks)+sum(d['local_coefficients']['products']for d in edges0)
    ordinary=sum(leaves[s][0]['rank']for s in hist if min(s))
    report=dict(configuration=config,recorded_prior=w['candidate']['prior'],GL2_unpaired=w['GL2_no_pair'],
        chart_coefficients=cmap,shape=c['n'],ordinary=ordinary,paired=candidate,
        paired_edges=edges0,leaf_archive=[[s,*w[:2]]for s,w in leaves.items()],
        proof_basis={'D1069_SHA':SH,'universal_certificate_4096':True,
          'correctness':'block diagonal commuting Laurent evaluation; per-slot diagonal strip gauges and specialization; both native matrices per pair checked independently'})
    fn=H/f'compact-proof-{"x".join(map(str,c["n"]))}-m{candidate}.json.gz'
    fn.write_bytes(gzip.compress((json.dumps(report,separators=(',',':'))+'\n').encode(),mtime=0))
    print('CERT',fn,sh(fn),candidate,ordinary,flush=True)
if __name__=='__main__':main()
