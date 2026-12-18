"""Directly remove selected defect coordinates of the odd-LITA square witness."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
from math import gcd,lcm
import gzip,hashlib,json,sys
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace
from merge_weighted_pairs_exact import normalize,norm


def shift_rows(U,c,v):
    class V:
        def __init__(self):
            self.D=c.D;self.gamma=v.gamma;self.cache={};D=c.D
            self.rho=[v.entry(2,i,i)+v.gamma for i in range(D)];self.rho.append(-U._sum(self.rho)/c.w)
            self.row_sums={b:tuple(U._sum(c.weight(k)*self.entry(b,i,k) for k in range(D+1)) for i in range(D+1)) for b in (0,3)}
            self.column_sums={b:tuple(U._sum(c.weight(k)*self.entry(b,k,i) for k in range(D+1)) for i in range(D+1)) for b in (0,3)}
        def entry(self,b,i,j):
            key=b,i,j
            if key not in self.cache:
                x=v.entry(b,i,j)
                if b==0:x=x+self.rho[j]-self.rho[i]
                if b==1:x=x+self.rho[i]
                if b==2:x=x-self.rho[j]
                self.cache[key]=x
            return self.cache[key]
        def half_sum(self,b,i,j):return (self.row_sums[b][j]+self.column_sums[b][i])/2
    return V()

def run(n,mask,store,comp=False,rho=False):
    start=perf_counter();d=n//2;t=d-2;X=n-1;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True)
    U._check_dimension=lambda n:None;ctx=U._Coordinates(n);base=U._View(ctx);views=tuple(shift_rows(U,ctx,base) if rho and (j+1)%3 in mask else base for j in range(3));P,Q=construct.odd_basis(n)
    e=[1]*n;e[d]=-t;assert [sum(int(P[i,j])*e[i] for i in range(n)) for j in range(n)]==[0]*(n-1)+[t]
    L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q];S=[n-int(q in mask) for q in range(3)];D=[];histo=Counter();Z=Counter();Zbad=[];only_col=[]
    if comp:
        assert mask==(0,)
        F0=[[(k,F(v)) for k,v in p] for p in json.load(open(HERE/f'E35-odd-X-completion-n{n}-coordinates.json'))['rows']]
    for X0,tags in trace(U,d):
        for g,E in zip(tags,X0(ctx,views),strict=True):
            if not all(E):continue
            R=[];scale=F(1,(t*ctx.grid)**3);drops=[]
            for k,V in enumerate(E):
                j=(k+1)%3;cut_i=k in mask;cut_j=j in mask
                if k==2 and all(u%n==d for u in V):only_col.append(g)
                W=defaultdict(int)
                for i,w in V.items():
                    a,b=divmod(i,n)
                    for (u,p0),(v,q0) in product(L[a],K[b]):
                        if cut_i and u==X:continue
                        if cut_j and v==X:
                            if comp:
                                for idx,h in F0[u]:W[idx]+=w*p0*q0*h
                            continue
                        W[u*S[j]+v]+=w*p0*q0
                W={i:c for i,c in W.items() if c}
                if not W:drops.append(k);continue
                if comp:
                    h,G=normalize({i:F(v) for i,v in W.items()});scale*=h;R.append(tuple(G))
                else:
                    h=gcd(*W.values());scale*=h;R.append(tuple((i,c//h) for i,c in sorted(W.items())))
            if drops:
                histo[g[0],tuple(drops)]+=1;Z[str(g[0])]+=1
                if g[0]!='column':Zbad.append([g,drops])
                continue
            D.append((scale,R))
    ans=dict(N=n,d=d,row_gauges=[j for j in range(3) if rho and (j+1)%3 in mask],original_rank=U.lita_odd_rank(n),shape=S,mask=mask,products=len(D),dropped=[[k,j,v] for (k,j),v in sorted(histo.items())],other_dropped=Zbad,raw_C_pure_physical_special_column=only_col,runtime_seconds=perf_counter()-start)
    if store:
        f=HERE/f'{S[0]}x{S[1]}x{S[2]}_m{len(D)}_Q_odd_LITA_defect_{"completion" if comp else "rho" if rho else "crop"}.txt.gz';h=hashlib.sha256()
        with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=5) as Z0:
            def put(b):Z0.write(b);h.update(b)
            put(('FMMQ1 '+' '.join(map(str,(*S,len(D))))+'\n').encode())
            for w,R in D:
                z=[w.numerator,w.denominator]
                for v in R:z.extend([len(v),*(t for q in v for t in q)])
                b=(' '.join(map(str,z))+'\n').encode();put(b)
        ans.update(sha256_uncompressed=h.hexdigest(),artifact=f.name)
    out=HERE/f'E35-odd-defect-{"completion" if comp else "rho" if rho else "crop"}-n{n}-mask{"".join(map(str,mask))}.json';out.write_text(json.dumps(ans,indent=2)+'\n');print({k:v for k,v in ans.items() if k not in ('other_dropped','raw_C_pure_physical_special_column')},flush=True)
    print('raw C only explicit',Counter((k,V.count(d),i) for k,V,i in only_col),'and other dropped',Zbad[:35],flush=True)
    return ans
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])),'--write' in sys.argv,'--completion' in sys.argv,'--rho' in sys.argv)
