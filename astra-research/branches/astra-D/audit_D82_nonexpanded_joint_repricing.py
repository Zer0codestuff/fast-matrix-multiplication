"""Family of 113 distinct exactly certified transferred channels with one shared support budget."""
import json,time,sys
from itertools import permutations
from collections import Counter
import audit_D80_nested_AB_F44_control as M
from audit_D65_joint_all_axes_coordinate_descent import transform,group
from audit_D79_integral_cross_group_price import E,D,J
p0=E/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json';P=json.loads(p0.read_text());a0={z['basis']:z for z in P['results']}
C0={}
for z in json.loads((D/'audit_D82_transfer_support_equivalence_result.json').read_text())['transferred']:
    if not z['support_expansion']:C0.setdefault(tuple(z['new_ranks']),z['basis'])
K=list(C0);M.C0=C0;M.CB='\n'.join(' '.join(map(str,z))for z in C0)
def run(a,b,n,q,h):
    t0=time.time();B={}
    for s in [2,3,4]:
       for x,(G,w)in M.b_cases(b,s).items():
           B.setdefault(x,(G,w))
    a1=a-a//2;lo=a//2;p=M.prices;v0=10**9;steps=[]
    for cycle in range(5):
       if cycle==0:
           # Rough, fixed p2 balanced cost against F40 basis46, plus selected spread.
           H=tuple(a0[46]['new_ranks']);D0=tuple(2*q+h*z for z in H);F=[[p[M.shape((a1,x,c))]for x in range(1,b+1)]for c in D0]
       BB={x:(sum(O[z-1]for O,z in zip(F,x,strict=True)),G,w)for x,(G,w)in B.items()}
       BB.update(M.b_opt(F,b))
       R=sorted(BB.items(),key=lambda z:z[1][0])[:500]
       if steps:
           v,x,G,w=save;R.append((x,(v,G,w)))
       sel=[(x,(G,w))for x,(v,G,w)in R];Y=M.score(a,q,h,sel);v,bi,s,j,k=Y[0];b0,(G,w)=sel[bi];a0x,AG=M.G1[j];Cg=a0[C0[K[k]]]['gauge'];Ab=[a-s if z else s for z in a0x];C1=[2*q+h*z for z in K[k]]
       F=[[p[M.shape((u,x,c))]for x in range(1,b+1)]for u,c in zip(Ab,C1,strict=True)];assert v==sum(A[x-1]for A,x in zip(F,b0,strict=True))
       W=[[a-s,s],w,[q+h]*5+[q]*2];T=transform([AG,G,Cg]);A=[(u,w)for u,w,d in group(T,W)];assert A==list(zip(Ab,b0,strict=True));L=Counter((y,x,z)for (y,x),z in zip(A,C1,strict=True))
       steps.append(dict(rank=v,orientation=[a,b,n],q=[q,h],basis=C0[K[k]],gauges=[AG,G,Cg],partitions=W,high_ranks=K[k],leaves=[(k,w,p[M.shape(k)])for k,w in sorted(L.items())],repriced=len(sel)))
       print((a,b,n,q,h),cycle,v,C0[K[k]],time.time()-t0,flush=True)
       if v>=v0:break
       save=v,b0,G,w;v0=v
    return dict(orientation=[a,b,n],q=[q,h],steps=steps,best=min(steps,key=lambda z:z['rank']))
if __name__=='__main__':
    out=[];t0=time.time()
    for arg in sys.argv[1:]:
        a,b,n=map(int,arg.split(','))
        for h in range(1,(n-7)//5+1):
            if (n-5*h)%7==0:
                q=(n-5*h)//7;out.append(run(a,b,n,q,h))
                (D/'audit_D82_nonexpanded_joint_repricing_result.json').write_text(json.dumps(dict(profile_coverage=len(C0),cases=out,secs=time.time()-t0),indent=2)+'\n')
