"""Transfer an optimized circuit to Astra C's rank-minus-one triangle bridge."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys,json,math
from rectangular_cse import load
from scheme_source import by_file

def canonical(r):
 c=math.gcd(*(v for i,v in r));c*=1 if r[0][1]>0 else -1
 return tuple((i,v//c) for i,v in r),c

def solve(vs,z):
 support=sorted(set(z).union(*(set(x) for x in vs)));n=len(vs);A=[[F(x.get(k,0)) for x in vs]+[F(z.get(k,0))] for k in support];q=0;piv=[]
 for i in range(n):
    p=next((k for k in range(q,len(A)) if A[k][i]),None)
    if p is None:continue
    A[q],A[p]=A[p],A[q];h=A[q][i];A[q]=[x/h for x in A[q]]
    for k in range(len(A)):
        if k!=q and A[k][i]:u=A[k][i];A[k]=[x-u*y for x,y in zip(A[k],A[q])]
    piv.append((i,q));q+=1
 if any(row[-1] for row in A[q:]):return None
 out=[F(0)]*n
 for i,j in piv:out[i]=A[j][-1]
 return out

def solve_pair(A,B,V):
    p=next(iter(A));a=A[p];b=B.get(p,0);v=V.get(p,0)
    q=next((k for k in (set(A)|set(B)) if a*B.get(k,0)!=b*A.get(k,0)),None)
    if q is None:return None
    a1=A.get(q,0);b1=B.get(q,0);v1=V.get(q,0);D=a*b1-b*a1
    u=v*b1-b*v1;w=a*v1-v*a1
    if not u or not w:return None
    if set(V)-(set(A)|set(B)) or any(u*A.get(k,0)+w*B.get(k,0)!=D*V.get(k,0) for k in set(A)|set(B)):return None
    return F(u,D),F(w,D)

def run(cert,target,outprefix="GRAFT3"):
 O=json.loads(Path(cert).read_text());old=by_file(O['source'])[2];d0,r0,A,W0,_=load(old);dims,r,B,W,source=load(target);assert d0==dims and r+1==r0
 m,n,p=dims;res=[];change=[]
 for t,(X,a,b,n0,tag) in enumerate(zip(O['slots'],A,B,(m*n,n*p,p*m),O['choices'],strict=True)):
    old_targets=X['normalized_output_ids'];old_signs=X['outputs_signs'];old_mag=list(map(F,X.get('output_magnitudes',['1']*r0)))
    option=next(y for y in reversed(X['gauge_options']) if y['tag']==tag);g={i:F(v) for i,v in option['gauges']}
    ep=X['physical_entry_circuit']['data'];assert ep['scalars']==ep['additions']==0
    E={j:ep['final_rows'][h][0][0] for h,j in enumerate(X['entry_node_ids'])};EV={k:j for j,k in E.items()}
    trace={}
    for i,rec in X['trace_nodes']:
        if rec is None:trace[i]=None
        else:
            rr=rec if isinstance(rec[0],list) else zip(rec[::2],rec[1::2]);trace[i]=[(j,F(c)) for j,c in rr]
    index={}
    for i,v in enumerate(a):
        c,s=canonical(v);index.setdefault(c,(i,s))
    target_keys={canonical(v)[0] for v in b};lost=[i for i,v in enumerate(a) if canonical(v)[0] not in target_keys];assert len(lost)<=12
    D0=[dict(v) for v in a];Z=[];S=[];M=[];details=[];nn=max(trace)+1
    all_old=[(str(j),D0[j],old_targets[j],old_signs[j]*old_mag[j]) for j in range(len(a))]
    core=[all_old[j] for j in lost];pool=core.copy();support=defaultdict(set)
    for j,row in enumerate(D0):
        for k in row:support[k].add(j)
    cache0={(j,abs(c*g[i]/g[j])) for i,row in trace.items() if row is not None for j,c in row if abs(c*g[i]/g[j])!=1}
    for k,y in enumerate(b):
        c,s=canonical(y)
        if c in index:
            j,q=index[c];Z.append(old_targets[j]);S.append(old_signs[j]*(1 if s*q>0 else -1));M.append(old_mag[j]*abs(F(q,s)));continue
        dest=dict(y);options=[]
        def add(group,x):
            dd=defaultdict(F)
            for (j,h,z,amp),u in zip(group,x):
                if u:dd[z]+=u/amp
            row=sorted((j,q) for j,q in dd.items() if q);assert row
            for amplitude in {F(1),*(g[j]/abs(c) for j,c in row)}:
                terms={(j,abs(c*amplitude/g[j])) for j,c in row if abs(c*amplitude/g[j])!=1}
                price=len(row)-1+len(terms-cache0)
                det=dict(target=k,combination=[(j,str(c)) for (j,h,z,amp),c in zip(group,x) if c]);
                options.append((price,len(row),max(amplitude.numerator,amplitude.denominator),str(det),row,amplitude,det))
        for h in pool:
            missing=set(dest)-set(h[1]);indices=set.intersection(*(support[k] for k in missing)) if missing else range(len(D0))
            for j in sorted(indices):
                u=all_old[j]
                if h[2]==u[2]:continue
                x=solve_pair(h[1],u[1],dest)
                if x is not None:add([h,u],x)
        for num in range(1,len(lost)+1):
            if options and min(x[0] for x in options)<num:break
            for group in combinations(pool,num):
                x=solve([q[1] for q in group],dest)
                if x is not None:add(group,x)
        if not options:
            row=[(EV[i],F(c)) for i,c in y];det=dict(target=k,combination='direct fallback')
            amplitude=min({F(1),*(g[j]/abs(c) for j,c in row)},key=lambda u:(sum(abs(c*u/g[j])!=1 for j,c in row),max(u.numerator,u.denominator),u))
        else:_,_,_,_,row,amplitude,det=min(options,key=lambda o:o[:4])
        assert row
        g[nn]=amplitude;trace[nn]=row;cache0.update((i,abs(c*amplitude/g[i])) for i,c in row if abs(c*amplitude/g[i])!=1);Z.append(nn);S.append(1);M.append(F(1));details.append(det)
        pool.append((f'new:{k}',dest,nn,F(1)));nn+=1
    need=set(Z);asum=0;sc=set();lv=0
    for j,row in reversed(trace.items()):
        if j not in need:continue
        if row is None:lv+=g[j]!=1
        else:
            asum+=len(row)-1
            for i,c in row:
                need.add(i);q=abs(c*g[j]/g[i]);
                if q!=1:sc.add((i,q))
    if t==2:asum+=r-n0
    E2=[j for j in X['entry_node_ids'] if j in need];en=dict(helpers=[],final_rows=[[(E[j],1)] for j in E2],aliases=[(i,1) for i,j in enumerate(E2)],additions=0,scalars=0,source_outputs=len(E2))
    cert0=dict(tag='graft',additions=asum,scalars=len(sc)+lv,gauges=[(i,str(g[i])) for i in sorted(need)],output_gauges=[str(g[j]*q) for j,q in zip(Z,M)])
    res.append(dict(trace_nodes=[(j,None if row is None else [(i,str(q)) for i,q in row]) for j,row in trace.items() if j in need],
      normalized_output_ids=Z,outputs_signs=S,output_magnitudes=list(map(str,M)),entry_node_ids=E2,physical_entry_circuit=dict(method='ratio',data=en),gauge_options=[cert0]))
    change.append(details);print(t,asum,len(sc)+lv,details,flush=True)
 term=sum(abs(w/(F(a)*F(b)*F(c)))!=1 for w,a,b,c in zip(W,*(S0['gauge_options'][0]['output_gauges'] for S0 in res),strict=True))
 tot=term+sum(y['gauge_options'][0]['additions']+y['gauge_options'][0]['scalars'] for y in res)
 D=dict(format=dims,rank=r,source=source,choices=['graft']*3,best_linear_mix=tot,adjusted_weight_count=term,slots=res,
    previous=Path(cert).name,rank_reduction_origin='astra-C exact triangle bridge',grafts=change)
 file=Path(f'{outprefix}-{target}.json');file.write_text(json.dumps(D,separators=(',',':'))+'\n');print({k:v for k,v in D.items() if k!='slots'},flush=True)
if __name__=='__main__':run(*sys.argv[1:])
