"""Finite projective-quotient shift screen for protected x⊗L⊗L rank-drop claim."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
from flint import nmod_mat,nmod_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fractions import Fraction as Q

def det_poly(A,ctx):
    n=len(A);D={0:ctx.from_dict({(0,0,0):1})}
    for i in range(n):
        S={}
        for m,v in D.items():
            for j in range(n):
                b=1<<j
                if m&b or not A[i][j]:continue
                q=m|b;v0=v*A[i][j]
                if (m>>(j+1)).bit_count()%2:v0=-v0
                S[q]=S[q]+v0 if q in S else v0
        D={k:v for k,v in S.items()if v}
    return D.get((1<<n)-1,ctx.from_dict({}))

def mac(C,p):
    degrees=14;md=7
    mon=[(i,j,degrees-i-j)for i in range(degrees+1)for j in range(degrees-i+1)];pos={m:i for i,m in enumerate(mon)}
    base=[(i,j,md-i-j)for i in range(md+1)for j in range(md-i+1)]
    D=[]
    for h in range(3):
        F=[]
        for t,z in C.items():
            c=int(z)*t[h]%p
            if c:F.append((tuple(u-int(h==i)for i,u in enumerate(t)),c))
        for a,b,c in base:
            v=[0]*len(mon)
            for (i,j,k),z in F:v[pos[a+i,b+j,c+k]]=z
            D.append(v)
    return nmod_mat(D,p).rank()

def main(p):
    T={i:int(v)for i,v in exact().items()if all(x!=9 for x in i)};R=[];ctx=nmod_mpoly_ctx.get(('x','y','z'),p);X=ctx.gens()
    rr=random.Random(5825731+p);clock=time.monotonic()
    VV=list(it.product(range(p),repeat=9));W=VV if p==2 else rr.sample(VV,96)
    for hshift in range(3):
        A=[];count=co.Counter()
        for x in W:
            if time.monotonic()-clock>65:break
            K=T.copy()
            for i,z in enumerate(x):
                t=tuple(i if j==hshift else 8 for j in range(3));K[t]=(K.get(t,0)+z)%p
            best=0;cert=None
            for tr in range(24):
                h=(hshift+tr)%3;a,b=(h+1)%3,(h+2)%3;n=9
                B=[[[0]*n for _ in range(n)]for _ in range(n)]
                for t,z in K.items():B[t[h]][t[a]][t[b]]=z%p
                def mat(w):
                    return nmod_mat([[sum(c*V[i][j]for c,V in zip(w,B))%p for j in range(n)]for i in range(n)],p)
                f,u,v,w=[[rr.randrange(p)for _ in range(n)]for i in range(4)]
                N=mat(f)
                if N.det()==0:continue
                N0=N.inv();U,V,W0=[mat(u0)*N0 for u0 in (u,v,w)]
                Qs=[U*V-V*U,V*W0-W0*V,W0*U-U*W0];Q0=Qs[0].tolist()
                rows,_=dependencies([{i:Q(int(v))for i,v in enumerate(col)if v}for col in zip(*Q0)],p);rows=sorted(rows)
                if len(rows)<8:continue
                cols,_=dependencies([{i:Q(int(v))for i,v in enumerate(Q0[j])if v}for j in rows],p);cols=sorted(cols)
                C=[[sum(int(V[i,j])*z for V,z in zip(Qs,X))for j in cols[:8]]for i in rows[:8]]
                F=det_poly(C,ctx)
                if not F:continue
                q=mac(F.to_dict(),p);best=max(q,best)
                if q>=105:
                    cert=dict(h=h,f=f,u=u,v=v,w=w,rows=rows[:8],cols=cols[:8],rank=q)
                    break
            count[str(best)]+=1
            if not cert:A.append(x)
        row=dict(axis=hshift,tested=sum(count.values()),hist=count,not_excluded=A)
        R.append(row);print(hshift,row['tested'],dict(count),flush=True)
    with Path(f'FMM-A1567-one-free-L-pair-shifts-p{p}-census-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':
    import sys
    main(int(sys.argv[1]))
