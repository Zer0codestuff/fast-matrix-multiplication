#!/usr/bin/env python3
"""Explore the rank-48 nonzero flip component(s) incident to splitting a rank-47 seed."""
from split_incident_flip import *
from collections import Counter,defaultdict
import argparse
MASK=65535
def word(t):return t[0]|(t[1]<<16)|(t[2]<<32)
def unpack(t):return (t&MASK,t>>16&MASK,t>>32)
def key(S):return tuple(sorted(word(t) for t in S))
def good(w):return all(unpack(w))
def main(args):
    n=args.n;S=read(n);assert all(len({x[m] for x in S})==47 for m in range(3))
    R=residual(S,shape,goal);Q=BinaryQuotient.build(jacobian(S,shape),4096,R);d=len(Q.free)
    rng=Random(47100848);D0=[rng.getrandbits(d) for _ in range(160)]
    proj=lambda x:sum(((x&y).bit_count()%2)<<j for j,y in enumerate(D0))
    M=[proj(x) for x in Q.q];rhs=proj(Q.target)
    assert rhs and rhs==xor_words(M[i] for i in bits(R))
    def code(m,T):return (m,word(T)&~(MASK<<(16*m)))
    @lru_cache(maxsize=40000)
    def line(c):
        m,a=c;p=list(unpack(a));L=[]
        for i in range(16):
            p[m]=1<<i
            L.append(xor_words(M[k] for k in bits(rank1(*p,shape))))
        return tuple(L)
    @lru_cache(maxsize=20000)
    def previous(C):
        B=system_cols(x for c in C for x in line(c))
        return B
    def okay(C):return member(previous(C),rhs)
    ini={}
    for j,k,f in product(range(47),range(47),range(3)):
        if j==k:continue
        d=S[k][f]
        if d==S[j][f]:continue
        A=list(S[j]);B=list(S[j]);A[f]=d;B[f]^=d;G=list(S)+[B];G[j]=A
        L=tuple(sorted(code(m,A) for m in range(3) if m!=f))
        ini.setdefault(key(G),L)
    seen=set(ini);front=ini
    out={'seed':n,'initial_splits_with_native_incidence':len(seen),'levels':[],'actual_mod4':[],'end':None}
    path=H/f'{n}_split_flip_component.json'
    for depth in range(1,args.depth+1):
        nextf={};ct=Counter();tic=time.monotonic()
        for state,L in front.items():
            T=list(map(unpack,state));buckets=[defaultdict(list) for _ in range(3)]
            for j,t in enumerate(T):
                for m,y in enumerate(t):buckets[m][y].append(j)
            P=set(L)
            for m,D in enumerate(buckets):
                for ix in D.values():
                    for x,y in combinations(ix,2):
                        for b in (a for a in range(3) if a!=m):
                            ct['edges']+=1
                            c=3-m-b;E=list(T[x]);E[b]=T[y][b]
                            z=state[x]^(T[y][b]<<(16*b));w=state[y]^(T[x][c]<<(16*c))
                            if not good(z) or not good(w):
                                ct['zero_boundaries']+=1;continue
                            f=list(state);f[x]=z;f[y]=w;f.sort();K=tuple(f)
                            if K in seen or K in nextf:continue
                            assert all(f[j]!=f[j+1] for j in range(len(f)-1)),('rank <=46',n,K)
                            C=tuple(sorted(P|{code(m,E)}));nextf[K]=C
                            if not okay(C):continue
                            ct['compressed_candidates']+=1
                            A=[unpack(t) for t in K];rhs0=residual(A,shape,goal)
                            if member(system_cols(jacobian(A,shape)),rhs0):
                                out['actual_mod4'].append({'depth':depth,'terms_mod2':A})
                                ct['mod4_candidates']+=1
            if len(seen)+len(nextf)>args.cap:break
        else:
            ct['new']=len(nextf);ct['total']=len(seen)+len(nextf)
            out['levels'].append(dict(ct,depth=depth,seconds=time.monotonic()-tic))
            print(n,'depth',depth,dict(ct),'sec',round(time.monotonic()-tic,2),flush=True)
            path.write_text(json.dumps(out,separators=(',',':'))+'\n')
            if not nextf:
                out['end']='complete';break
            seen.update(nextf);front=nextf
            continue
        out['end']='cap';out['partial_depth']=dict(ct,depth=depth,new=len(nextf));break
    else:out['end']='depth_limit'
    path.write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n');p.add_argument('--depth',type=int,default=10);p.add_argument('--cap',type=int,default=60000);main(p.parse_args())
