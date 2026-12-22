#!/usr/bin/env python3
"""All paired primitive GL2(Z) floor/ceiling support profiles for ragged Pan pricing."""
from ragged_pan import *
from paired import all_flags
def flag_options(Z,a,n):
    Q,_=all_flags(Z,a)
    c=[]
    for _,p,q,mask in Q:
        if any((u[3]|mask)==u[3]for u in c):continue
        L,J=keep(p,q)
        G=np.column_stack([p,J]);assert abs(round(np.linalg.det(G)))==1
        check=simultaneous(Z,a,G)
        H0,H1=role(check,a)
        m=((~H0[:,1])|(~H1[:,1]))
        assert mask==sum(int(k)<<i for i,k in enumerate(m))
        c.append((p,q,G,mask))
    P={}
    for l in range(1,(n+1)//2):
        for p,q,G,m in c:
            t=tuple(l if (m>>j&1)else n-l for j in range(len(Z[0])))
            P.setdefault(t,((l,n-l),G.tolist()))
    if n%2==0:P[(n//2,)*len(Z[0])]=((n//2,)*2,[(1,0),(0,1)])
    return tuple(P.items())

def main():
    nset=list(map(int,sys.argv[1:]))or [18,19,21,22,23,25,26,28]
    data=load();cap=36
    own=[((8,8,8),336,'D1047'),((8,12,12),720,'D1071'),((8,16,16),1248,'D1069'),((12,16,16),1824,'D1069'),((16,16,20),2928,'D1069')]
    for n in range(4,cap+1,4):
        d=n//2+1;r=2*(d**3-d)//3+2*d**3+7*d*d;own.append(((n,)*3,r,'signed Pan'))
    C,K=prior(cap,data,own)
    target={}
    for n in nset:
        q=(n+1)//2;target[n]=min(C[(n,)*3],C[(q,)*3]+3*(q**3+3*q*q))
    ans={n:dict(n=n,rank=target[n],plan=None,timed=0,unpadded_price=None)for n in nset}
    for R in [r for r in data if r['format']==[2]*3 and r['rank']==7]:
        try:Z=parse(R)
        except (ValueError,AssertionError,IndexError):continue
        if Z is None:continue
        for n in nset:
            spec=ans[n]
            opts=[flag_options(Z,a,n)for a in range(3)]
            for A,B,H0 in product(*opts):
                q=tuple(zip(A[0],B[0],H0[0]))
                z,M,base=match(q,C)
                spec['timed']+=1
                if M and z<spec['rank']:
                    p=dict(source=R['file'],shape=[2]*3,format=n,widths=[A[1][0],B[1][0],H0[1][0]],gauges=[A[1][1],B[1][1],H0[1][1]],inner=q,paired=M,before_pair=base,rank=z)
                    spec.update(rank=z,plan=p,unpadded_price=base)
                    print('STRICT',n,z,p,flush=True)
        print('outer',R['file'],[(n,ans[n]['rank'])for n in nset],flush=True)
    file=H/('gl2-ragged-pan-'+('-'.join(map(str,nset)))+'.json');file.write_text(json.dumps(dict(target=target,comparison=ans,cap=cap,source_sha=sh(CAT)),indent=2)+'\n')
    print(file,sh(file),flush=True)
if __name__=='__main__':main()
