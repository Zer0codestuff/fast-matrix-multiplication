#!/usr/bin/env python3
from global_pairspan_plane_rank3 import *
import subprocess,os
C=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
OUT=H/('deep_n9_fano_fast_'+'_'.join(sys.argv[1:])+'.json')
ans=json.loads(OUT.read_text()) if OUT.exists() else []
for i in map(int,sys.argv[1:]):
    if i in {v['type'] for v in ans}:continue
    V=C[i]['terms'];R=C[i]['rank_type'];M=max(R)
    m=min((j for j in range(3) if R[j]==M),key=lambda j:(R[(j+1)%3],R[(j+2)%3]))
    if R.count(M)>1:
        def hull(m):
            a,b=(m+1)%3,(m+2)%3
            def dyad(x,y):return sum(y<<(R[b]*k) for k in bits(x))
            L=[xor_words(dyad(x[a],x[b]) for x in V if x[m]>>s&1) for s in range(R[m])]
            E=system_cols(L);pi=sorted(E,reverse=True)
            sizes=Counter()
            for u in range(1,1<<R[a]):
                I=list(bits(u))
                for v in range(1,1<<R[b]):
                    z=sum(v<<(R[b]*i) for i in I)
                    for h in pi:
                        if z>>h&1:z^=E[h]
                    sizes[z]+=1
            heavy=sum(z!=0 and v>=2 for z,v in sizes.items())
            return ((1<<R[a])-1)*((1<<R[b])-1),sizes[0],heavy
        m=min((j for j in range(3) if R[j]==M),key=hull)
    w=M+3
    cmd=[str(H/os.environ.get('FMM_FANO_ENGINE','deep_local_fano_rankcap.run')),str(m),str(R[(m+1)%3]),str(R[(m+2)%3]),str(M),str(w),str(len(V)),str(int(w==len(V)))]
    inp=' '.join(str(x) for r in V for x in r)+'\n';t0=time.monotonic()
    W=H/f'deep_n9_fano_fast_{i}.log'
    partial=W.with_suffix('.partial.log')
    with partial.open('w') as stream:
        P=subprocess.run(cmd,input=inp,encoding='utf-8',stdout=stream,stderr=subprocess.PIPE,check=True)
    L=partial.read_text().splitlines();Z=[]
    assert L[-1].startswith('summary ')
    partial.replace(W)
    for l in L:
        if not l.startswith('NEW '):continue
        X=list(map(int,l.split()[1:]));S=tuple(tuple(X[k:k+3]) for k in range(0,3*w,3));assert all(all(x) for x in S) and len(S)==w
        assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in V)
        if w>len(V):assert not {tuple(x) for x in V}&set(S)
        Z.append(S)
    ans.append({'type':i,'mode':m,'summary':L[-1],'candidates':Z})
    t=H/('deep_n9_fano_fast_'+'_'.join(sys.argv[1:])+'.json')
    t.write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print(i,m,L[-1],'seconds',round(time.monotonic()-t0,2),flush=True)
