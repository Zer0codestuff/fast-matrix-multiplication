"""Stronger matched F44 comparison: all width/gauge p2 on each selected p4 profile, exact true-rank p7 atlas."""
import json,sys,time,subprocess
from itertools import permutations
from collections import Counter
import numpy as np
from sympy import Matrix
from audit_D65_joint_all_axes_coordinate_descent import D,E,G2,transform,group,prices,shape
from audit_D64_joint_p2_p7_exact_price import G1
from audit_D72_joint_compressed_F37_repricing import highprofile
from audit_D57_common_group_missing_axis_two_shears import exact

N=96
P=' '.join(str(prices[k])for k in sorted(prices));C0={tuple(z['profile']):z['G']for z in json.loads((D/'D77-VARYING-LINE-CHANNEL-ATLAS-r5-step2.json').read_text())['profiles']};assert len(C0)==323
CB='\n'.join(' '.join(map(str,z))for z in C0);CA='\n'.join(' '.join(map(str,z))for z,m in G1)
def b_opt(rows,b):
    inp=[' '.join(map(str,(b,4,23,1,*(v for s in rows for v in s),*g)))for g,mat in G2]
    Y=subprocess.check_output([D/'audit_D43_exact_axis_budget_dp.run'],input='\n'.join(inp)+'\n',text=True).splitlines()
    out={}
    for (g,G),line in zip(G2,Y,strict=True):
        v,j,*w=map(int,line.split());h=tuple(w[i]for i in g);assert v==sum(A[x-1]for A,x in zip(rows,h,strict=True));out.setdefault(h,(v,G,w))
    return out

def b_cases(b,e):
    mid=b//4;U=[]
    def walk(w,T,H):
        if len(w)==3:
            if max(1,mid-e)<=T<=min(H,mid+e):U.append(tuple(w+[T]))
            return
        for v in range(max(1,mid-e),min(T-(3-len(w)),H,mid+e)+1):walk(w+[v],T-v,v)
    walk([],b,b);O={}
    for w in U:
        for h,G in G2:
            O.setdefault(tuple(w[i]for i in h),(G,w))
    return O

def score(a,c,h,B):
    inp='\n'.join([f'{N} {a} {c} {h} {len(G1)} {len(C0)} {len(B)} 1000000000',P,CA,CB,*(' '.join(map(str,v))for v,_ in B)])+'\n'
    s=subprocess.check_output([D/'audit_D80_nested_AB_F44_control.run'],input=inp,text=True).splitlines();return [tuple(map(int,l.split()))for l in s]

def run(a,b,k,c,h):
    seedW=[(b//4)+(1 if i<b%4 else 0)for i in range(4)];B={tuple(seedW[i]for i in g):(M,seedW)for g,M in G2};C=list(C0);task0=score(a,c,h,list(B.items()));sel=list(B.items());S=[]
    for n in range(4):
        R=task0[0];v,bi,s,j,k0=R;bl,(BG,BW)=sel[bi];ag,G=G1[j];Cg=C0[C[k0]]
        ar=[a-s if z else s for z in ag];ct=[2*c+h*x for x in C[k0]]
        W=[[a-s,s],BW,[c+h]*5+[c]*2];T=transform([G,BG,Cg]);A=[(u,w)for u,w,d in group(T,W)];hh=highprofile(Cg)
        assert tuple(A)==tuple(zip(ar,bl,strict=True));assert all(x<=z for x,z in zip(hh,C[k0],strict=True))
        L=Counter((y,x,2*c+h*z)for (y,x),z in zip(A,hh,strict=True));v0=sum(prices[shape(k)]*n for k,n in L.items());assert v0<=v
        S.append(dict(rank=v0,selected_pricing=v,shape=[a,b,k],p7_scale=[c,h],partitions=W,gauges=[G,BG,Cg],high_rank=hh,outer_brent=exact(T),leaf_histogram=[(k,w,prices[shape(k)])for k,w in sorted(L.items())]))
        print((a,b,k,c,h),n,v0,len(sel),flush=True)
        if n>0 and v0>=S[-2]['rank']:break
        O=[[prices[shape((y,w,z))]for w in range(1,b+1)]for y,z in zip(ar,ct,strict=True)]
        BB=b_opt(O,b);keys=b_cases(b,3)
        for H,(U,w)in keys.items():BB.setdefault(H,(sum(A[x-1]for A,x in zip(O,H,strict=True)),U,w))
        sel0=sorted(BB.items(),key=lambda z:z[1][0])[:320];sel=[(u,(G,w))for u,(v,G,w)in sel0];sel.append((bl,(BG,BW)));task0=score(a,c,h,sel)
    return dict(shape=[a,b,k],q=[c,h],iterations=S,best=min(S,key=lambda z:z['rank']))

if __name__=='__main__':
    shape0=tuple(map(int,sys.argv[1].split(',')));out=[];t=time.time()
    for a,b,k in sorted(permutations(shape0),key=lambda p:(p[2]!=57,p[0]!=46,p)):
        for h in range(1,(k-7)//5+1):
            if (k-5*h)%7==0:
                c=(k-5*h)//7;out.append(run(a,b,k,c,h));(D/'audit_D80_nested_AB_F44_control_result.json').write_text(json.dumps(dict(profile_coverage=len(C0),scope='matched same outer p7-r5 323 charts with all p2 positive widths and exact selected p4 width budget gauges, same pinned cap96 Q leaf price function, alternative orientation and all two-level widths; not global all-outer algorithms',cases=out,seconds=time.time()-t),indent=2)+'\n')
