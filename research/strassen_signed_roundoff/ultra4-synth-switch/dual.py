"""Finite lower bound on separate diagonal Grams for a fixed switched group."""
from optimize import *
from math import sqrt,isqrt
from fractions import Fraction as Q
D=2**20
def witness(H,values):
    n=len(H);M=[[float(Q(values[i],100000)*int(i==j)-x)for j,x in enumerate(r)]for i,r in enumerate(H)]
    LL=[[0.]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            t=M[i][j]-sum(x*y for x,y in zip(LL[i][:j],LL[j][:j]))
            LL[i][j]=sqrt(t) if i==j else t/LL[j][j]
    out=[]
    for i in range(n):
        u=[0.]*n
        for j in range(i,n):
            u[j]=(int(i==j)-sum(LL[j][k]*u[k] for k in range(i,j)))/LL[j][j]
        norm=sqrt(sum(v*v for v in u));v=[round((D-64)*x/norm)for x in u];out.append(v)
    return out
def local(R,wit):
    assert len(R)==len(wit)==2;Z=[]
    for (U,n,w),X in zip(R,wit):
        assert len(X)==n and all(len(r)==n and all(type(x)==int for x in r) and sum(x*x for x in r)<=D*D for r in X)
        v=[]
        for r in U:
            z=[sum(u*X[i][j]for i,u in r)for j in range(n)];v.append(sum(x*x for x in z))
        Z.append(v)
    return sum(isqrt(a*b)for a,b in zip(*Z))
def run(f,k,mask,extra,save=True):
    obj=json.loads(gzip.decompress(f.read_bytes()))
    cache=collect(k,mask,extra)
    exhaustive='--all' in sys.argv
    out=P/(f.stem.split('.')[0]+('-dual-all' if exhaustive else '-dual')+'.json.gz')
    if save:
        def make(o,t):
            data=[]
            for j in (t,t+2):
                a,x,y=obj['certificate'][o][j];parts=cache[o][1][j]
                H,_=grams(parts,[Q(*r)for r in a] if isinstance(a[0],list)else [Q(*a)]*len(parts[0][0]))
                data.append([witness(h,d)for h,d in zip(H,[x,y])])
            val=sum(local(cache[o][1][j],w)for j,w in zip((t,t+2),data))
            return val,o,t,data
        o=max(range(len(cache)),key=lambda i:max(Q(*obj['groups'][i][1][t][0])+Q(*obj['groups'][i][1][t+2][0])for t in (0,1)))
        t=max(range(2),key=lambda t:Q(*obj['groups'][o][1][t][0])+Q(*obj['groups'][o][1][t+2][0]))
        if exhaustive:
            _,o,t,data=max(make(i,j)for i in range(len(cache))for j in range(2))
        else:
            _,o,t,data=make(o,t)
    else:
        d0=json.loads(gzip.decompress(out.read_bytes()));o=[list(w)for w,_ in cache].index(d0['selected_word']);t=d0['terminal']
        data=d0['witnesses']
    val=Q(sum(local(cache[o][1][j],w)for j,w in zip((t,t+2),data)),D*D)
    ans={'selected_word':list(cache[o][0]),'terminal':t,'lower_beta_group':Qlist(val),'witnesses':data}
    if save:out.write_bytes(gzip.compress(json.dumps(ans,separators=(',',':')).encode(),mtime=0))
    else:assert ans==d0
    print('dual bound',float(val)**(1/k),ans['selected_word'],t)
if __name__=='__main__':
    f=P/sys.argv[1];k,h=map(int,sys.argv[2:4]);e=[int(a)for a in sys.argv[4:]if not a.startswith('--')]or [0]*(k-1)
    run(f,k,h,e,'--verify' not in sys.argv)
