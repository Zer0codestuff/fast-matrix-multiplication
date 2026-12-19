"""Both sides get identical widened Strassen-orbit gauges on strongest cap96 plans."""
from pathlib import Path
from itertools import product,permutations
import json,time,sys
from regroup_E35_band_matched import leaves,HERE
from scout_E35_one_defect_outer_frontier import local,RULES,winograd_certificate,modify,support,check

def run(top):
    t0=time.monotonic();L=leaves();base=json.loads((HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json').read_text())
    T=[
      ('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]
    T=[(n,tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in U))for n,U in T]
    W={}
    for n,U in T:
        for B in product(*[[(k,0,1,-1),(k,1,0,-1),None,(k,0,1,1),(k,1,0,1)]for k in range(3)]):
            G=U;P=[q for q in B if q is not None]
            for move in P:G=modify(G,(2,2,2),*move)
            g=support(G,(2,2,2))
            if g in W:continue
            check(G,(2,2,2));W[g]=(n,P)
    K=base['results'][:top];out=[];count=0
    for U in K:
        D=U['shape'];V=U['widths']
        old=U['wider_prior'];new=U['new'];X=None;Y=None
        for perm in set(permutations(range(3))):
            S=tuple(D[j]for j in perm);R=tuple(V[j]for j in perm)
            for V0 in product(*[(tuple(v),tuple(reversed(v)))if v[0]!=v[1]else(tuple(v),)for v in R]):
                for G,(q,Q)in W.items():
                    count+=1
                    Z=[local(L,A,V0)for A in G];o=sum(a for a,b,c in Z);n=sum(b for a,b,c in Z)
                    if o<old:old=o;X=dict(orientation=S,widths=V0,outer=q,shears=Q)
                    if n<new:new=n;Y=dict(orientation=S,widths=V0,outer=q,shears=Q,repairs=[dict(j=i,**c)for i,(a,b,c)in enumerate(Z)if c])
        out.append(dict(shape=U['sorted_shape'],old_old=U['wider_prior'],old_new=U['new'],gauge_old=old,gauge_new=new,gauge_gain=old-new,old_plan=X,new_plan=Y))
    A=dict(superset_exact_shear_supports=len(W),rank_cases=count,targets=len(K),survive=sum(U['gauge_gain']>0 for U in out),results=out,secs=time.monotonic()-t0)
    (HERE/f'B-E35-ONE-DEFECT-STRASSEN-SHEAR-PALETTE-top{top}.json').write_text(json.dumps(A,indent=2)+'\n')
    print({k:v if k!='results'else v[:6]for k,v in A.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 24)
