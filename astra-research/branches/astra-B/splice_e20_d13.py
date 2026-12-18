"""Specialize the E20 construction by reusing the two audited d13 external maps."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
import json,random,sys
from e12_circuit import circuit,Tape,N
from merge_linear_signals import primitive

BASE='REG512-E12-MIX-010-21x26x26.json'
RATIOS='E12-NATURAL-RATIOS-21x26x26.json'

def trace_map(X,opt,n,A,drop=False):
    T=Tape(n);v={};G={i:F(x) for i,x in opt['gauges']};entry=X['physical_entry_circuit']['data']
    assert X['physical_entry_circuit']['method']=='ratio' and entry['additions']==entry['scalars']==0
    idx=dict(zip(X['entry_node_ids'],(u[0][0] for u in entry['final_rows']),strict=True))
    for j,q in X['trace_nodes']:
        if q is None:
            i=idx[j]
            n0=i//A if drop else -1
            r=T.zero if drop and n0==2 else T.atom(i-A if drop and n0>2 else i)
            v[j]=r*G[j]
        else:
            assert isinstance(q[0],list)
            v[j]=sum(v[k]*(F(w)*G[j]/G[k]) for k,w in q)
    out=[(v[j]*(1 if s==1 else -1)).x for j,s in zip(X['normalized_output_ids'],X['outputs_signs'])]
    return T,out,list(map(F,opt['output_gauges']))

def symbolic(T,outs):
    live,_=T.live(outs);V={}
    for i in sorted(live):
        if not i:continue
        if i<=T.n:V[i]={i-1:F(1)};continue
        k,a,b=T.code[i]
        terms=[(a,F(1)),(b,F(1))] if k=='A' else [(a,F(b))]
        v=defaultdict(F)
        for z,s in terms:
            for j,q in V[abs(z)].items():v[j]+=q*(s if z>0 else -s)
        V[i]={j:q for j,q in v.items() if q}
    return V

def merge_signals(T,outs):
    F0=symbolic(T,outs);R=Tape(T.n);seen={};new={};ratio={}
    for j, v in F0.items():
        if not v:ratio[j]=F(0);new[j]=R.zero;continue
        k,mag=primitive(v)
        if k in seen:
            old,q=seen[k];new[j]=new[old];ratio[j]=mag/q
        else:
            seen[k]=j,mag;ratio[j]=F(1)
            if j<=T.n:new[j]=R.atom(j-1);continue
            u,a,b=T.code[j]
            def s(i):return new[abs(i)]*(ratio[abs(i)] if i>0 else -ratio[abs(i)])
            new[j]=s(a)+s(b) if u=='A' else s(a)*b
    return R,[(new[abs(i)]*(1 if i>0 else -1)).x for i in outs],[ratio[abs(i)] for i in outs]

def emit(shape,Y,A,Q,ops,W,R,linear):
    S=[]
    for p,(c,outs,profile,(live,_)) in enumerate(zip(Y,A,ops,Q,strict=True)):
        E=[];ids=[]
        for i in sorted(live):
            if not i:continue
            if i<=c.n:ids.append(i);E.append((i,None));continue
            k,u,v=c.code[i]
            row=[(abs(u),str((1 if u>0 else -1)*(1 if k=='A' else v)))]
            if k=='A':row.append((abs(v),'1' if v>0 else '-1'))
            E.append((i,row))
        identity=dict(helpers=[],final_rows=[[(i-1,1)] for i in ids],aliases=[(j,1) for j in range(len(ids))],additions=0,scalars=0,source_outputs=len(ids))
        O=dict(tag='raw',additions=profile['A'],scalars=profile['S'],gauges=[(i,'1') for i,row in E],output_gauges=['1']*len(W))
        S.append(dict(physical_entry_circuit=dict(method='ratio',data=identity),entry_node_ids=ids,
                      trace_nodes=E,normalized_output_ids=list(map(abs,outs)),outputs_signs=[1 if q>0 else -1 for q in outs],
                      output_magnitudes=['1']*len(W),gauge_options=[O]))
    D=dict(format=shape,rank=len(W),source='verified E20 d13 virtual projection',choices=['raw']*3,slots=S,
      best_linear_mix=linear,adjusted_weight_count=sum(abs(w)!=1 for w in W),
      base_weights=list(map(str,W)),reference_ratios=[list(map(str,f)) for f in R],variant='e20')
    Path('E20-PORTFOLIO-TRACE-21x26x25.json').write_text(json.dumps(D,separators=(',',':'))+'\n')


def run(full=False):
    d=13;d0,T0,O0,W0,_,_,U0=circuit(d,meta=True)
    shape,T,out,W,syn,front,U=circuit(d,variant='e20',meta=True)
    F0=json.loads(Path(BASE).read_text());K=json.loads(Path(RATIOS).read_text())
    assert F0['source']==K['source'] and K['rank']==len(U0)==7513
    Y=T.copy();A=[list(o) for o in out];W1=W.copy()
    L={t:i for i,t in enumerate(U0)};mat_count=0;R=[[],[],[]]
    for p in (0,2):
        N0=T[p].n;X=F0['slots'][p];opt=next(a for a in reversed(X['gauge_options']) if a['tag']==F0['choices'][p])
        tape,signals,g=trace_map(X,opt,N0,shape[0],p==2)
        q=[F(x)/a for x,a in zip(K['ratios'][p],g,strict=True)]
        def v(T):
            i=L[T];return N(tape,signals[i])*q[i]
        def bd(k):return ('boundary',(2,),k)
        if p==0:
            fresh=[-W0[L[bd(14)]]*v(bd(14))-W0[L[bd(16)]]*v(bd(16)),
                   None,W0[L[bd(15)]]*v(bd(15))+W0[L[bd(23)]]*v(bd(23))]
        else:fresh=[N(tape,signals[L[bd(14)]]),None,N(tape,signals[L[bd(15)]])]
        for j,t in enumerate(U):
            if t[0]!='C17':
                i=L[t];A[p][j]=signals[i];h=q[i]
            else:
                i=t[2];A[p][j]=fresh[i].x;h=F(1) if p==0 else q[L[bd(14 if i==0 else 15)]]
            assert A[p][j];W1[j]*=h;R[p].append(h)
        Y[p]=tape
    R[1]=[F(1)]*len(W)
    if '--no-merge' not in sys.argv:
        Z=[]
        for p,(x,V) in enumerate(zip(Y,A)):
            y,o,r=merge_signals(x,V);Z.append(y);A[p]=o
            for j,k in enumerate(r):W1[j]*=k;R[p][j]*=k
        Y=Z
    checks=0
    if full:
        for p in range(3):
            vx,vy=symbolic(T[p],out[p]),symbolic(Y[p],A[p])
            for i,j,z in zip(out[p],A[p],R[p],strict=True):
                x=vx[abs(i)];y=vy[abs(j)];q=z*(1 if i*j>0 else -1)
                assert x=={k:q*v for k,v in y.items()},(p,i,j,z)
                checks+=1
            print('full factor identity',p,len(W),flush=True)
    Q=[c.live(u) for c,u in zip(Y,A)];ops=[dict(o) for l,o in Q];ops[2]['A']+=len(W)-Y[2].n
    scales=sum(abs(w)!=1 for w in W1);linear=sum(sum(a.values()) for a in ops)+scales
    rr=random.Random(63113)
    for it in range(3):
        v=[[F(rr.randint(-4,7),rr.randint(1,8)) for _ in range(c.n)] for c in Y]
        X=[c.evaluate(q,o) for c,q,o in zip(Y,v,A)]
        Z=[c.evaluate(q,o) for c,q,o in zip(T,v,out)]
        for p in range(3):assert all(x*s==z for x,z,s in zip(X[p],Z[p],R[p],strict=True))
        assert all(w==a*b*c*o for w,a,b,c,o in zip(W1,*R,W,strict=True));mat_count+=len(W)
        med=[a*b*w for a,b,w in zip(X[0],X[1],W1,strict=True)]
        got=Y[2].transpose(med,A[2],Q[2][0])
        a,b,c=shape;ref=[sum(v[0][i*b+j]*v[1][j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
        assert got==ref
    data=dict(shape=shape,products=len(W),linear=linear,split=ops,product_scalings=scales,exact_coefficient_form_checks=checks,
       exact_dense_products=3,numerical_ratio_checks=3*3*len(W),base=BASE,program=Path(__file__).name)
    print(data,flush=True)
    if '--emit' in sys.argv:emit(shape,Y,A,Q,ops,W1,R,linear)
    Path('E20-d13-EXTERNAL-TRACE-PORTFOLIO.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':run('--full' in sys.argv)
