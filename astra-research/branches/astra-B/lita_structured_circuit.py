"""Compile one recipe by composing the exact linear embedding before the primitive LITA forms."""
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,math,itertools
import numpy as np
from rectangular_cse import load,optimize
from rectangular_forest import forest
from audit_rect_tools import synth_local
ROOT=Path(__file__).absolute().parents[3]
sys.path.insert(0,str(ROOT))
import construct as c

def primitive(d):
    if not d:return (),F(1)
    D=math.lcm(*(x.denominator for x in d.values()))
    v=[(j,int(q*D)) for j,q in sorted(d.items())]
    g=math.gcd(*(a for j,a in v))
    if v[0][1]<0:g=-g
    return tuple((j,a//g) for j,a in v),F(g,D)
def sparse_eval(row,vars):
    out={}
    for i,c in row:
        for j,q in vars[i].items():
            out[j]=out.get(j,F(0))+c*q
    return {i:x for i,x in out.items() if x}
def compositions(E,P,Q):
    n=len(P)
    lp=[[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        co=[(j,int(x)) for j,x in enumerate(P[i]) if x]
        for j in range(n):
            lp[i][j]=sparse_eval(co,[E[k*n+j] for k in range(n)])
    cp=[]
    for i in range(n):
        for j in range(n):
            co=[(k,int(x)) for k,x in enumerate(Q[j]) if x]
            cp.append(sparse_eval(co,lp[i]))
    return cp
def choose(W,n):
    X=optimize(W,n,2,2)
    Y=forest(W,n,2,2)
    return dict(method='ratio',data=X) if X['ops']<=Y['ops'] else dict(method='forest',data=Y)

def run(name):
    D,r,F0,weights,fl=load(name);m,n,p=D
    with gzip.open(ROOT/'recipes.json.gz','rt') as f:recipe=json.load(f)[fl]
    N=recipe['n'];assert N%2==0 and len(recipe['steps'])==1
    step=recipe['steps'][0];axis,coord,mode=step['cut'];assert mode=='row'
    a,b=(axis-1)%3,axis
    raw=c.read_lita(ROOT/'.local/ref/lita.py')
    old=c.square(raw,N);A,B=c.basis(N//2)
    cut,_=old.cut(axis,coord,mode,step['pivots'])
    assert cut.shape==(m,n,p) and cut.rank==r
    for t,U in enumerate(F0):
        for row,v in zip(cut.factors[t],U):
            assert tuple((int(i),int(j)) for i,j in enumerate(row.ravel()) if j)==v
    assert cut.weights==weights
    bridge0=old.factors[b];select=bridge0[step['pivots']]
    cols=c.independent_columns(bridge0[step['pivots'],coord,:])
    L,inv=c.scaled_inverse(bridge0[step['pivots'],coord,:][:,cols])
    bridge=inv@select.reshape(len(cols),N*N)
    Es=[]
    for slot in range(3):
        m0,n0=cut.factors[slot].shape[1:]
        E=[]
        for i in range(N):
            for j in range(N):
                if slot==a and j==coord:E.append({})
                elif slot==b and i==coord:
                    if j not in cols:E.append({});continue
                    row=bridge[cols.index(j)]
                    E.append({u*n0+v:-F(int(row[i0*N+v]),L) for u,i0 in enumerate(k for k in range(N) if k!=coord)
                            for v in range(N) if row[i0*N+v]})
                elif slot==a:E.append({i*n0+j-int(j>coord):F(1)})
                elif slot==b:E.append({(i-int(i>coord))*n0+j:F(1)})
                else:E.append({i*n0+j:F(1)})
        Es.append(compositions(E,A,B))
    term_cache=[]
    alive=set(map(int,cut.ids))
    for j,term in enumerate(c.square_terms(raw,N)):
        if j in alive:
            term_cache.append([tuple(sorted((i,x//math.gcd(*v.values())) for i,x in v.items())) for v,d in term])
    assert len(term_cache)==r
    old_best=json.loads(Path(f'META-FOREST-{name}.json').read_text())
    solved=[]
    for t,E in enumerate(Es):
        U0=[U[t] for U in term_cache]
        used=sorted({i for u in U0 for i,c in u if E[i]});ids={x:i for i,x in enumerate(used)}
        assert used
        S01=[primitive(E[i]) for i in used]
        entry=[s[0] for s in S01];scale=[s[1] for s in S01]
        translated=[tuple((ids[i],c) for i,c in v if i in ids) for v in U0]
        assert all(translated)
        # Expansion is symbolic and independent of both compilers.
        values=[E[i] for i in used]
        factors=[sparse_eval(r0,values) for r0 in translated]
        ratios=[]
        for row,target in zip(factors,F0[t]):
            p=min(row);d=dict(target);assert p==min(d)
            q=row[p]/d[p];assert q and row=={j:q*c for j,c in target}
            ratios.append(q)
        d0=cut.factors[t].shape[1]*cut.factors[t].shape[2]
        T0=choose(entry,d0);T1=choose(translated,len(used))
        es=len(set((q,abs(wt)) for q,wt in zip(entry,scale) if abs(wt)!=1))
        add=T0['data']['additions']+T1['data']['additions']+(r-d0 if t==2 else 0)
        sca=T0['data']['scalars']+T1['data']['scalars']+es
        got=dict(additions=add,scalars=sca,entry_dim=d0,physical_dim=len(used),entry_scales=list(map(str,scale)),
                 ratio_to_final=list(map(str,ratios)),entry_circuit=T0,raw_factor_circuit=T1,embedding_scale_ops=es)
        solved.append(got)
        print('slot',t,add,sca,es,'old',old_best['variants'][t]['total'],flush=True)
    for i,j in enumerate(cut.ids):
        w0=old.weights[int(j)]
        for t in range(3):w0*=F(solved[t]['ratio_to_final'][i])
        assert w0==weights[i]
    best=None
    for bits in itertools.product((0,1),repeat=3):
        ww=[]
        for i,v in enumerate(weights):
            for t,b0 in enumerate(bits):
                if b0:v/=F(solved[t]['ratio_to_final'][i])
            ww.append(v)
        ws=sum(abs(x)!=1 for x in ww)
        ops=ws;adds=0;scalars=ws
        for t in range(3):
            use=solved[t] if bits[t] else old_best['variants'][t]
            adds+=use['additions'];scalars+=use['scalars']
        got=(adds+scalars,bits,adds,scalars,ws)
        if best is None or got<best:best=got
    assert best is not None
    ans=dict(shape=D,rank=r,source=fl,exact_replay_verified=True,
             original_meta=old_best['best'],best_ops=best[0],choices_structured=best[1],
             additions=best[2],scalars=best[3],new_weight_scalings=best[4],stages=solved)
    Path(f'LITA-STRUCTURE-{name}.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print({k:v for k,v in ans.items() if k!='stages'},flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else '13x14x14')
