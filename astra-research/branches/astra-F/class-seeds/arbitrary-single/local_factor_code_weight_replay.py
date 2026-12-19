#!/usr/bin/env python3
"""MacWilliams spectra as necessary slice tests for low ambient FMM gadgets."""
from pair49_shrink import *
def spectra(n):
    C=lambda x,y:math.comb(x,y) if 0<=y<=x else 0
    K=[[sum((-1)**j*C(s,j)*C(n-s,w-j) for j in range(w+1)) for s in range(n+1)] for w in range(n+1)]
    V=[]
    for l in (H/f'local_factor_code_weight_dual{n}.txt').read_text().splitlines():
        count,*du=map(int,l.split());du[0]+=1
        assert sum(du)==16 and du[1]==0
        an=[sum(a*b for a,b in zip(du,k)) for k in K]
        assert all(x>=0 and x%16==0 for x in an)
        A=[x//16 for x in an]
        assert A[0]==1 and sum(A)==1<<(n-4)
        V.append((du,A,count))
    return V
def ranks(T,R,m):
    a,b=(m+1)%3,(m+2)%3;Ra,Rb,Rc=R[a],R[b],R[m];w0=[]
    M=[xor_words(sum(t[b]<<(j*Rb) for j in bits(t[a])) for t in T if t[m]>>k&1) for k in range(Rc)]
    ss=[0];rank=[0]
    for f in range(1,1<<Rc):
        j=(f&-f).bit_length()-1;w=ss[f^(1<<j)]^M[j];ss.append(w)
        rank.append(len(system_cols((w>>(Rb*k))&((1<<Rb)-1) for k in range(Ra))))
    return rank
def test(n,path,types=None):
    W=spectra(n);F=json.loads((H/path).read_text());marg=n-4
    Y=Counter();out=[]
    for i,d in enumerate(F):
        if types and i not in types:continue
        R=d['rank_type'];T=d['terms'];L=[]
        for m in range(3):
            if R[m]!=marg:continue
            cnt=Counter(ranks(T,R,m));E=[sum(cnt[k] for k in range(j+1)) for j in range(n+1)]
            for C in (0,1):
                V=[]
                for du,an,w in W:
                    if C and du[2]:continue # distinct directions if independently proved
                    s=0
                    for a,b in zip(an,E):
                        s+=a
                        if s>b:break
                    else:V.append((du,an,w))
                L.append({'mode':m,'distinct_assumed':bool(C),'surviving_spectra':len(V),'matrix_rank_counts':cnt,
                          'surviving_dual_multisets':sum(w for du,an,w in V)})
        if not L:continue
        if not min(x['surviving_spectra'] for x in L if not x['distinct_assumed']):
            Y['excluded_length']+=len(d['masks'])
        Y['total_tested']+=len(d['masks'])
        out.append({'type':i,'shape':R,'masks':len(d['masks']),'tests':L})
    dest=H/f'local_factor_code_weight_replay_{n}.json';dest.write_text(json.dumps({'counts':Y,'types':out},separators=(',',':'))+chr(10))
    print(n,dict(Y),len(out),flush=True)

if __name__=='__main__':
    test(11,'pair49_deep_removals_classified_n12_nested7.json')
    if (H/'local_factor_code_weight_dual13.txt').exists():test(13,'pair49_deep_removals_classified_n14_lowwide.json')
