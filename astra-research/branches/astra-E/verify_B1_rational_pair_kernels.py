"""Certify and materialize E20+B first-completion extra pair pivots over Q exactly."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from math import gcd,isqrt,lcm
import gzip,sys,json,hashlib
from scout_B1_pair_orbit_kernels import data,prepare,HERE
from finite_e20_d13_orbit_kernel import rename,marked,axes
from complete_fmm_crop import rows
from merge_weighted_pairs_exact import normalize,norm,write

D=19

def recon(x,p):
    n=isqrt(p//2);a,b=p,x;u,v=0,1
    while b>n:a,b,u,v=b,a%b,v,u-a//b*v
    if not v or abs(v)>n or gcd(b,v)!=1:raise ArithmeticError((x,p,n,b,v))
    y=F(b,v);assert (x*y.denominator-y.numerator)%p==0
    return y

def tuple0(T):return T[0],tuple(T[1]),T[2]

def check(Z,p,W):
    shape,T,O,W0,tags,S=Z;rr=[rows(t) for t in T];G=defaultdict(list);n=d-6
    for i,k in zip(S,tags):G[marked(k,d,0)[0]].append(i)
    axes0=axes(d);axes0[0].pop(0);C=[list(product(axes0[i],axes0[(i+1)%3])) for i in range(3)];out=[]
    for r in W:
        if r['marks'] or not r.get('verified_relations'):continue
        j=r['mode'];a,b=(j+1)%3,(j+2)%3;X,Y=C[a],C[b];t0=perf_counter()
        @memo(360000)
        def key(u,v):
            c=(X[u],Y[v]);A=tuple(k for l in c for k,q in l);B0=tuple(q for l in c for k,q in l);z,w=rename(B0,d,0)
            if not w:return None
            return tuple(zip(A,z)),w
        for i,E in enumerate(r['verified_relations']):
            R=defaultdict(int);o=[];coeff={};bad=None
            for k,c in E:
                k=tuple0(k);t=G[k][0];nc=len(G[k]);
                try:v=F(c) if isinstance(c,str) else recon(c,p)
                except ArithmeticError as e:bad=str(e);break
                a0,A0=normalize(rr[a](O[a][t]));b0,B0=normalize(rr[b](O[b][t]));h=v*nc*a0*b0;coeff[k]=v;o.append((k,nc,h,A0,B0))
            if bad is not None:
                print('reconstruction needs a larger prime',j,i,bad,flush=True);continue
            M=lcm(*(h.denominator for k,nc,h,A0,B0 in o));eqcount=0
            for k,nc,h,A0,B0 in o:
                g=int(h*M)
                for (u,y),(v,z) in product(A0,B0):
                    row,w=key(u,v);R[row]+=g*y*z;eqcount+=1
            residuals=[(x,str(F(y,M))) for x,y in R.items() if y];status='PASS' if not residuals else 'FAIL';print(status,'mode',j,'kernel',i,'support',len(E),'rows',len(R),'entries',eqcount,'violations',len(residuals),'first',residuals[:1],'seconds',round(perf_counter()-t0,1),flush=True)
            if not residuals:out.append(dict(mode=j,index=i,equations=len(R),entries=eqcount,coefficients=[[k,str(v)] for k,v in coeff.items()]))
    return out

def materialize(Z,proof):
    from sympy import Matrix
    shape,T,O,W,tags,S=Z;rr=[rows(t) for t in T];G={i:marked(k,d,0)[0] for i,k in zip(S,tags)};hist=defaultdict(list)
    for i in S:hist[G[i]].append(i)
    subsets=defaultdict(list)
    for q in proof:
        C={tuple0(k):F(v) for k,v in q['coefficients']};subsets[q['mode']].append(C)
    T0=[{i:rr[j](O[j][i]) for i in S} for j in range(3)];keep=set(S);piv=[];updates=[]
    for j in (1,2,0):
        if j not in subsets:continue
        C=subsets[j];cand=sorted(set().union(*(q.keys() for q in C)),key=lambda t:(len(hist[t])!=1, t[0]!='boundary',t))
        if not cand:continue
        usable=0;D=[]
        for q in C:
            # Independently reverify the cross-mode action. Invariant columns
            # may retain an orbit only when all its members remain present.
            a,b=(j+1)%3,(j+2)%3
            # Removed pivots are legal after earlier modes if their coefficient
            # is zero, or mixed updates make their column combination zero.
            if any(i not in keep and q.get(G[i],0) for i in S):continue
            if updates:
                H=defaultdict(dict)
                for prior,i,F0,J in updates:
                    if prior not in (a,b):continue
                    k=b if prior==a else a
                    for r,c in J.items():
                        y=q.get(G[r],F(0))
                        if y and r in keep:
                            V=H[prior,i];
                            for u,v in T0[k][r].items():
                                g=V.get(u,F(0))+y*c*v
                                if g:V[u]=g
                                elif u in V:del V[u]
                if any(H.values()):continue
            D.append(q)
        C=D
        if not C:continue
        candidates=[t for t in cand if len(hist[t])==1 and hist[t][0] in keep]
        a=Matrix([[C[i].get(t,0) for t in candidates] for i in range(len(C))]);pt=a.rref()[1];assert len(pt)==len(C),(j,len(C),len(pt))
        keys=[candidates[i] for i in pt];AA=a[:,list(pt)].inv();DD=[]
        for k,t in enumerate(keys):
            u=hist[t][0];piv.append(dict(mode=j,old_index=u,tag=t));F0={}
            for i in sorted(keep-{hist[t0][0] for t0 in keys}):
                z=sum((F(str(AA[k,h]))*C[h].get(G[i],0) for h in range(len(C))),F(0))
                if z:F0[i]=-(z*W[u]/W[i])
            DD.append((u,F0,T0[j][u]))
        for u,F0,U in DD:
            for i,c in F0.items():
                if i not in keep:continue
                V=dict(T0[j][i]);
                for k,v in U.items():
                    z=V.get(k,F(0))+c*v
                    if z:V[k]=z
                    elif k in V:del V[k]
                T0[j][i]=V
            updates.append((j,u,U,F0));keep.remove(u)
    print('cumulative pivots',piv,flush=True)
    n=len(keep);f=HERE/f'{shape[0]}x{shape[1]}x{shape[2]}_m{n}_Q_E20_B1_pair_pivots.txt.gz';h=hashlib.sha256();n0=0
    with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=5) as z:
        def emit(s):
            h.update(s);z.write(s)
        emit(('FMMQ1 '+' '.join(map(str,(*shape,n)))+'\n').encode())
        for i in sorted(keep):
            v=W[i];x=[]
            for j in range(3):
                q,U=normalize(T0[j][i]);assert U;x.append(U);v*=q
            L=[v.numerator,v.denominator]
            for U in x:L+=[len(U),*(u for g in U for u in g)]
            emit((' '.join(map(str,L))+'\n').encode());n0+=1
    assert n0==n
    return dict(pivots=piv,shape=shape,products=n,sha256_uncompressed=h.hexdigest(),artifact=f.name)

def main(d,p,ms):
    Z=data(d);W=json.load(open(HERE/f'E20-B1-postmerged-pair-kernels-d{d}-p{p}-m{ms}.json'));R=check(Z,p,W);out={'d':d,'prime_source':p,'verified':R}
    f=HERE/f'E20-B1-rational-pair-kernel-certification-d{d}-from{p}.json';f.write_text(json.dumps(out,indent=2)+'\n')
    if R and len(sys.argv)>4 and sys.argv[4]=='--write':
        out.update(materialize(Z,R));f.write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':
    d=int(sys.argv[1]);main(d,int(sys.argv[2]),sys.argv[3])
