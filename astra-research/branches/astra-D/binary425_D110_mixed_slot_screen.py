"""One arbitrary two-axis replacement plus single-axis tangents. Exact quotient screen for rectangular MM only."""
from pathlib import Path
import argparse, itertools, json, time
from binary425_D109_single_axis_tangent import D,bits,triple,calc,target,solve_lin
def insert(base,x):
    while x:
        k=x.bit_length()-1
        z=base.get(k)
        if z is None:base[k]=x;return 1
        x^=z
    return 0
def rem(base,x):
    y=0
    while x:
        k=x.bit_length()-1
        z=base.get(k)
        if z is None:y^=1<<k;x^=1<<k
        else:x^=z
    return y
def tc(T):
    R=[]
    for t in T:
        A=[]
        for a,d in enumerate(D):
            for i in range(d):
                v=list(t);v[a]=1<<i
                A.append(triple(v))
        R.append(A)
    return R
def project_table(base,t,axis):
    free=sorted((i for i in range(3) if i!=axis),key=lambda i:D[i]);i,j=free
    rows=[]
    for s in range(D[i]):
        row=[]
        for u in range(D[j]):
            z=list(t);z[i]=1<<s;z[j]=1<<u
            row.append(rem(base,triple(z)))
        rows.append(row)
    return free,rows
def rank1_solve(table,h,max_patterns):
    x=0;n=len(table[0]);w=[0]*n
    for g in range(1,min(1<<len(table),max_patterns+1)):
        k=(g&-g).bit_length()-1;x^=1<<k
        w=[a^b for a,b in zip(w,table[k])]
        # Exact projection. Only seek a few witnesses per geometry; none returned before cap is exact if cap exhaustive.
        B={}
        for j,c in enumerate(w):
            src=1<<j
            while c:
                d=c.bit_length()-1;q=B.get(d)
                if q is None:B[d]=(c,src);break
                c^=q[0];src^=q[1]
        z=h;y=0
        while z:
            p=z.bit_length()-1;q=B.get(p)
            if q is None:break
            z^=q[0];y^=q[1]
        else:
            if y:yield x,y
def main():
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--seed',type=int,default=0);p.add_argument('--pair-limit',type=int,default=528);p.add_argument('--skip',type=int,default=0);p.add_argument('--max-patterns',type=int,default=1023);p.add_argument('--candidate-limit',type=int,default=4);p.add_argument('--hold',type=int,nargs='*')
    a=p.parse_args();T=[tuple(t) for t in json.loads(a.input.read_bytes())['pool'][a.seed]['terms']];assert calc(T)==target
    cols=tc(T);Y=[triple(t) for t in T];R=[];t0=time.time();pairs=list(itertools.combinations(range(33),2))
    if a.hold:pairs=[x for x in pairs if x[0] in a.hold or x[1] in a.hold]
    for n,(s,t) in enumerate(pairs[a.skip:a.skip+a.pair_limit],a.skip):
        base={}
        for j in range(len(T)):
            if j in (s,t):continue
            for z in cols[j]:insert(base,z)
        h=rem(base,Y[s]^Y[t]);assert h, (s,t)
        count=0; row={'pair':[s,t],'linear_rank':len(base),'candidates':[]}
        for kill,change in ((s,t),(t,s)):
            for axis in range(3):
                free,Q=project_table(base,T[change],axis)
                for x,y in itertools.islice(rank1_solve(Q,h,a.max_patterns),a.candidate_limit):
                    u=list(T[change]);u[free[0]]=x;u[free[1]]=y
                    assert rem(base,h^triple(u))==0
                    row['candidates'].append({'kill':kill,'change':change,'replacement':u,'unchanged_axis':axis})
                    count+=1
        R.append(row)
        if count or n%12==0:
            print(n,(s,t),'rank',len(base),'candidates',count,'t',round(time.time()-t0,1),flush=True)
            a.output.write_text(json.dumps({'shape':[4,2,5],'seed':a.seed,'results':R,'elapsed':time.time()-t0},indent=2)+'\n')
    a.output.write_text(json.dumps({'shape':[4,2,5],'seed':a.seed,'results':R,'elapsed':time.time()-t0},indent=2)+'\n')
if __name__=='__main__':main()
