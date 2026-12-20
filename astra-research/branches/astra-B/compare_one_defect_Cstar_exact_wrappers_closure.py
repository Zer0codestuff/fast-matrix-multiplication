"""Feed only verified full C-star wrappers into a matched recursive palette."""
from pathlib import Path
import json,time,sys,subprocess
from compare_B_mask_projection_fixedpoint import close,HERE
from scout_E35_joint_rectangular_outer_frontier import rank_table
from scout_even_LITA_shared_star_outer import leaves
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from E45_adaptive_outer_scan import outer,p

def run(do_adaptive=False):
    begin=time.monotonic();N=96
    A=rank_table();S=leaves();A={k:min(v,S[k])for k,v in A.items()}
    for f in ('B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json','B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json'):
        J=json.loads((HERE/f).read_bytes())
        for R in J.get('results',J.get('wins',[])):
            k=tuple(sorted(R.get('sorted_shape',R.get('shape'))));A[k]=min(A[k],R.get('rank',R.get('new')))
    C0=[];prior=[]
    for f in HERE.glob('*-outer-hierarchy.json'):
        try:
            J=json.loads(f.read_bytes());k=tuple(sorted(J.get('shape',())))
            if k not in A or J.get('outer_exact_entries',0)<=0 or not J.get('noncommutative_checks',0):continue
            if f.name.endswith('_Q_B-E35-one-defect-C-only-triangle-outer-hierarchy.json'):C0.append((k,J['rank'],f.name));continue
            if J['rank']<A[k]:A[k]=J['rank'];prior.append(f.name)
        except (ValueError,TypeError,KeyError):continue
    assert len(C0)>=4
    old=close(A);P=dict(old)
    for k,r,f in C0:P[k]=min(P[k],r)
    new=close(P)
    def delta(A,B):return sorted(((k,q,B[k],q-B[k])for k,q in A.items()if B[k]<q),key=lambda q:(-q[-1],q[0]))
    N0=delta(old,new)
    print('ordinary',len(N0),N0[:8],time.monotonic()-begin,flush=True)
    records={};D0=dict(cap=N,scope='same current prior rank palette plus recursive ordinary pad/sum/Kronecker; additional stage optionally same exact E45 support stencils to fixed point; only the physically verified new full wrappers are contender seeds',new_exact=C0,matching_archived_hierarchies=prior,ordinary_count=len(N0),ordinary_changes=N0)
    if do_adaptive:
        O,meta=outer();style=[]
        for Q,L,i,pi in O:
            style.append(' '.join(map(str,(*Q,len(L),i))));style.extend(' '.join(str(t) for a in q for t in a)for q in L)
        footer='\n'.join(style)+'\n';K=list(sorted(A))
        def adaptive(B):
            updates=[];provenance=[]
            for depth in range(1,10):
                data=f'{N} {len(O)}\n'+' '.join(str(B[k])for k in K)+'\n'+footer
                RR=json.loads(subprocess.check_output([p/'E45_adaptive_outer.run'],input=data,text=True));C=dict(B)
                for a,b,c,b0,n,j,A0,B0,C0,*Q in RR:C[a,b,c]=min(C[a,b,c],n)
                F=close(C)if RR else B
                d=delta(B,F)
                updates.append(dict(depth=depth,direct=len(RR),all_changed=len(d),largest=d[:8]));provenance.append(RR)
                print('adaptive',updates[-1],time.monotonic()-begin,flush=True)
                B=F
                if not RR:break
            else:raise ValueError('did not converge')
            return B,updates,provenance
        X,x,xp=adaptive(old);Y,y,yp=adaptive(new);dif=delta(X,Y);assert all(X[k]>=Y[k] for k in K)
        D0.update(adaptive_sources=len(meta),adaptive_patterns=len(O),adaptive_count=len(dif),adaptive_changes=dif,old_stages=x,new_stages=y,winner_direct_recipes=[r for R in yp for r in R if tuple(r[:3]) in {q[0]for q in dif}])
    D0['seconds']=time.monotonic()-begin
    Path(f'B-E35-CSTAR-ONE-DEFECT-{len(C0)}-VERIFIED-CLOSURE-cap96'+('-adaptive' if do_adaptive else '')+'.json').write_text(json.dumps(D0,indent=2)+'\n');print({k:v if k not in ('ordinary_changes','adaptive_changes','winner_direct_recipes')else v[:8]for k,v in D0.items()},flush=True)
if __name__=='__main__':run('--adaptive'in sys.argv)
