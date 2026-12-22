#!/usr/bin/env python3
"""Prioritize exact overlap changes near checkerboards of ambient dimension 156/163."""
from scout_D1110_Strassen_square_overlapping_gauges import *
def fromdisjoint(R,C,rd,cd):
    return tuple(0 if i in cd[j] else 1 for i,j in product(R,C))
def candidate(R,C,S):
    out={}
    a=len(S);baseline=profile(R,C,S)[0]
    for i in range(a):
        opts=[2,3,4,1-S[i]]
        for x in opts:
            t=(*S[:i],x,*S[i+1:]);p,rf,cf=profile(R,C,t)
            if p>=baseline and min(sum(dim[h]for h in rf.values()),sum(dim[h]for h in cf.values()))>=4:
                out[t]=p
        for j in range(i+1,a):
            for x,y in product(opts,(2,3,4,1-S[j])):
                t=(*S[:i],x,*S[i+1:j],y,*S[j+1:]);p,rf,cf=profile(R,C,t)
                if p>=baseline and min(sum(dim[h]for h in rf.values()),sum(dim[h]for h in cf.values()))>=4:
                    out[t]=p
    return sorted(((p,t)for t,p in out.items()if any(s>=2 for s in t)),reverse=True)
def main():
    matrix=np.zeros((16,16,16),np.int64)
    for i,j,k in product(range(4),repeat=3):matrix[4*i+j,4*j+k,4*k+i]=1
    R0=(0,1,3);C0=(0,1)
    R1=(1,3);C1=tuple(range(7))
    R2=(1,2,3,5);C2=(0,1)
    menu=[
      (R0,C0,{0:(0,),1:(1,),3:(1,)},{0:(1,3),1:(0,)},156),
      (R1,C1,{1:(1,),3:(0,)},{0:(1,),1:(3,)}|{j:R1 for j in range(2,7)},159),
      (R2,C2,{1:(1,),3:(1,),2:(0,),5:(0,)},{0:(1,3),1:(2,5)},157),
      ((0,1),(0,1),{0:(0,),1:(1,)},{0:(1,),1:(0,)},155),
    ]
    out=[]
    for h,(R,C,rd,cd,d0) in enumerate(menu):
        S=fromdisjoint(R,C,rd,cd)
        Q,L=gen(R,C,S,111100+h)
        x=gm(L);assert x>=d0-1
        print('base',h,'expected',d0,'obtained',x,'data',R,C,S,'dim:',profile(R,C,S)[0],flush=True)
        cand=candidate(R,C,S)
        print('best projective counts',Counter(p for p,S in cand),flush=True)
        trials=0
        for k,(p,t) in enumerate(cand[:1000]):
            seed=111300+h*9900+k
            Q,L=gen(R,C,t,seed)
            if p+143<d0:continue
            u=gm(L)
            if u<d0:continue
            if u==d0 and trials>=8:continue
            assert np.array_equal(matrix,q(np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2))))
            y=2352-gm(make(Q));trials+=1
            r=dict(fixture=h,rows=R,cols=C,pattern=t,projective_gauge_count=p,seed=seed,family_rank=u,ambient_dim=y)
            out.append(r)
            Path('scout-D1111-Strassen-square-overlaps-near-known-charts.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
            print(r,'MATCH' if u==y else '',flush=True)
            if u==y and u not in (155,156,167,170,197):break
if __name__=='__main__':main()
