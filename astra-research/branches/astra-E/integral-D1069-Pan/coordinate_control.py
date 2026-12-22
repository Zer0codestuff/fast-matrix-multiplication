#!/usr/bin/env python3
from chart import *
from adaptive import load_prices
from adaptive_control import role,pareto,widths
import subprocess
@lru_cache(None)
def width(n,s):return np.array([a for a in widths(n,s)if s<=3 or len(set(a))<=2],dtype=np.int16)
def main():
    C,K=load_prices(48);P=' '.join(str(C[tuple(sorted(t))])for t in itertools.product(range(1,49),repeat=3))
    outer=[]
    for z in load():
        if max(z['format'])>4 or z['rank']>45:continue
        try:T=parse(z)
        except (ValueError,AssertionError,IndexError):continue
        if T is not None:outer.append((z,T,[role(T,a)for a in range(3)]))
    @lru_cache(None)
    def opt(o,a,n):
        z,T,R=outer[o];W=width(n,z['format'][a]);A,B=R[a]
        d=np.minimum((W[:,None,:]*A).max(axis=2),(W[:,None,:]*B).max(axis=2))
        return pareto(d,W)
    t0=json.loads((H/'fast-matched-pairs.json').read_text())['strict']
    opts={tuple(x['target']):x['GL2_no_pair']for x in t0}
    T=[tuple(map(int,x.split(',')))for x in sys.argv[1:]] or list(opts)
    results=[]
    for t in T:
        A=[];choice=[]
        for tt in sorted(set(itertools.permutations(t))):
            for o,(z,U,_r)in enumerate(outer):
                if not all(a>=b for a,b in zip(tt,z['format'],strict=True)):continue
                R=[opt(o,a,n)for a,n in enumerate(tt)]
                A.append(R);choice.append((tt,o,z['rank']))
        vals=[P,f'{len(A)} {opts.get(t,C[t])}']
        for M,(_,_,r)in zip(A,choice,strict=True):
            vals.append(str(r))
            for Y,W in M:
                vals.append(str(len(Y)))
                vals.extend(' '.join(map(str,row.tolist()))for row in Y)
        q=subprocess.run([str(H/'coordinate.run')],input='\n'.join(vals)+'\n',text=True,capture_output=True,check=True)
        r,h,i,j,k,n,m=map(int,q.stdout.split())
        z=None
        if h>=0:
            tt,o,_=choice[h]
            z=dict(source=outer[o][0]['file'],shape=tt,widths=[a[1][u].tolist()for a,u in zip(A[h],(i,j,k),strict=True)],
                children=list(zip(*[a[0][u].tolist()for a,u in zip(A[h],(i,j,k),strict=True)],strict=True)))
        results.append(dict(shape=t,control=r,coordinate_recipe=z,frontier_profiles=n,explicit=m,threshold=opts.get(t,C[t])))
        print(results[-1],flush=True)
    (H/'coordinate-control.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':main()
