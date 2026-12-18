"""Solve all high-degree candidate kill orbits for the free C column, exactly."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
import os,sys,json
from scout_E28_with_B_oblique_crop import B,HERE,circuit,apply,section
from complete_fmm_crop import rows
from finite_e20_d13_orbit_kernel import marked
from scout_B1_higher_orbit_completion import basis,reduce

class System:
    def __init__(self):self.R={}
    def add(self,r,S,name):
        x,y=dict(r),dict(S);U={name:F(1)}
        for h,(v,W,V) in sorted(self.R.items()):
            c=x.get(h,F(0))
            if c:apply(v,-c,x);apply(W,-c,y);apply(V,-c,U)
        if x:
            h=min(x);c=x[h];self.R[h]=(apply(x,1/c),apply(y,1/c),apply(U,1/c));return 1,{}
        if y:
            i=min(y);return -1,dict(equation=[(k,str(v)) for k,v in sorted(U.items(),key=str)],residual_coordinate=i,residual_coeff=str(y[i]),residual_support=len(y))
        return 0,{}
    def copy(self):Z=System();Z.R=dict(self.R);return Z
    def solution(self,n):
        Y=[{} for _ in range(n)]
        for h,(v,W,_) in sorted(self.R.items(),reverse=True):
            U=dict(W)
            for k,c in v.items():
                if k!=h:apply(Y[k],-c,U)
            Y[h]=U
        return Y

def run(d=19):
    start=perf_counter();D=json.load(open(B/'CROP-COMPLETION-E20-d19-COORDINATES.json'));P=json.load(open(B/'E20-COMPLETION-STRUCTURE-d19.json'));cwd=Path.cwd();os.chdir(B)
    try:ra=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    pre=ra;after=section(ra,D);a,b,c=pre[0];rr=rows(pre[1][2]);uv=rows(after[1][2]);tags=pre[-1];G={t:i for i,t in enumerate(tags)};K=defaultdict(list)
    def i(t):return G[t[0],tuple(t[1]),t[2]]
    @memo(None)
    def lr(i):return {j//a:x for j,x in rr(pre[2][2][i]).items() if j%a==0}
    @memo(None)
    def rhs(i):return {k:-v for k,v in uv(after[2][2][i]).items()}
    for i0,t in enumerate(tags):K[marked(t,d,0)[0]].append(i0)
    old=System();assert sum(old.add(lr(i(t)),{},i(t))[0] for t in P['protected_basis'])==6
    oldall=System();
    for x in P['protected_basis']+P['kill_selected']:oldall.add(lr(i(x)),{},i(x))
    print('protected rank',len(old.R),'all B selective constraints',len(oldall.R),flush=True)
    q=json.load(open(HERE/'E20-B1-higher-orbit-crop-screen-d19.json'))['free_candidates'];D0=[];moves=[]
    for x in q:
        t=x['tag'];t=(t[0],tuple(t[1]),t[2]);J=K[t];L=[(i0,tuple(v for v in tags[i0][1] if 5<=v<d-1)) for i0 in J];idx0=list(range(5,d-1));m=len(idx0);alt=[]
        subs={'full orbit':L,'upper triangular':[(i0,V) for i0,V in L if V[0]<V[1]],'disjoint rectangle':[(i0,V) for i0,V in L if V[0] in idx0[:m//2] and V[1] in idx0[m//2:]],'first anchored star':[(i0,V) for i0,V in L if V[0]==5],'second anchored star':[(i0,V) for i0,V in L if V[1]==5]}
        for name,S0 in subs.items():
            H=old.copy();bad=None;nm=0
            for i0,V in S0:
                z,w=H.add(lr(i0),rhs(i0),i0)
                if z<0:bad=w;break
                nm+=1
            rec={'subfamily':name,'hypersurface_relations':len(H.R)-len(old.R),'pool':len(S0),'verified_zeros':nm if not bad else None,'obstruction':bad}
            if bad is None:
                Y=H.solution(c);slots=[]
                for t0 in P['kill_selected']:
                    j=i(t0);Z={}
                    for h,v in lr(j).items():apply(Y[h],v,Z)
                    if not Z:slots.append(t0)
                rec.update(retained_B_selected=len(slots),additional_delta_rows=sum(bool(y) for y in Y));moves.append((len(S0),t,name,Y,H))
            alt.append(rec)
        rec=dict(tag=t,cases=alt);D0.append(rec);print(t,[(x['subfamily'],x['verified_zeros'],x.get('retained_B_selected'),None if x['obstruction'] is None else x['obstruction']['residual_support']) for x in alt],'sec',round(perf_counter()-start,1),flush=True)
    best=[]
    for n,t,name,Y,H in moves:
        # Fill the remaining independent rows with the old B choices to minimize loss.
        for t0 in P['kill_selected']:
            j=i(t0);H.add(lr(j),{},j)
        X=H.solution(c);B0=[]
        for t0 in P['kill_selected']:
            j=i(t0);Z={}
            for h,v in lr(j).items():apply(X[h],v,Z)
            if Z:B0.append(t0)
        best.append(dict(tag=t,subfamily=name,new_zeros=n,lost_B_selected=len(B0),lost_tags=B0,delta=[[(k,str(q)) for k,q in sorted(Y.items())] for Y in X]))
    print('best net from protected plus selected',[(r['tag'],r['subfamily'],r['new_zeros']-r['lost_B_selected']) for r in best],flush=True)
    (HERE/f'E20-B1-quadratic-orbit-kill-threshold-d{d}.json').write_text(json.dumps(dict(d=d,protected_rank=len(old.R),all_B_selected_rank=len(oldall.R),cases=D0,successful_sections=best),indent=2)+'\n')
if __name__=='__main__':run()
