"""Hybrid exact Koszul certificate for the clean-slice residual affine cosets."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
from fractions import Fraction as Q
from fmm_a1382_pair_pin_annihilator_koszul import wedges,compress

def main():
 H=json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text());R=[]
 for idx in (3,2,1,4):
    A=next(W for W in H if W['idx']==idx);d=A['shape'];T={tuple(t):Q(z)for t,z in A['tensor']};r=A['allowance']
    E=[]
    for Z in A['pin_vectors']:
        (h,u),(g,v)=sorted((int(h),tuple(map(Q,u)))for h,u in Z.items())
        E.append((h,u,g,v))
    start=time.monotonic();L=[];done=False;best=(-10**9,None)
    for p in (1,2,0,3,4):
        if time.monotonic()-start>48:break
        for h in range(3):
            if time.monotonic()-start>48:break
            b,c=(h+1)%3,(h+2)%3;B=wedges(h,b,c,p,T,d)
            per=math.comb(d[h]-1,p)
            for z in it.product(*( (0,)if h in (a,b0)else (0,1)for a,u,b0,v in E)):
                if time.monotonic()-start>48:break
                n,u,v=compress(h,b,c,p,T,d,E,z,B)
                data=dict(axis=h,degree=p,split=z,source=u,target=v,rank=n,threshold=r*per)
                L.append(data)
                if n-r*per>best[0]:best=(n-r*per,data)
                if n>r*per:
                    print('CLOSED',idx,data,flush=True);done=True;break
            if done:break
        if done:break
    print(idx,'tests',len(L),'best',best,'verified exclusion',done,flush=True)
    R.append(dict(idx=idx,done=done,best=best,tests=L))
 with Path('FMM-A1418-clean-completion-koszul-annihilator-bound-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
