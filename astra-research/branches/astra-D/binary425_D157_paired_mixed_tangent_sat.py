"""One exact pair of canceling quadratic slot updates plus unrestricted one-axis updates on others."""
from pathlib import Path
import collections,itertools,json,sys,time,subprocess
from binary425_D109_single_axis_tangent import D,bits,triple,calc,target,solve_lin
def paired(T,kill,prefix,lim,cross=False):
    live=[q for q in range(len(T))if q!=kill]
    A=[(q,a,i)for q in live for a,d in enumerate(D)for i in range(d)]
    C0=[triple(tuple(T[q][b]if a!=b else 1<<i for b in range(3)))for q,a,i in A]
    rhs=(calc(T)^target) if kill is None else triple(T[kill])
    p,K,rank=solve_lin(C0,rhs)
    if p is None:return {'status':'linear_fail','tangent_rank':rank}
    v=len(A)+len(K);C=[];X=[];tags={};loc={}
    for j,(q,a,i) in enumerate(A,1):
        if (q,a) not in tags:v+=1;tags[q,a]=v
        loc[q,a,i]=j
        C.append([-j,tags[q,a]])
    P=[];enable=collections.defaultdict(list);vartopl={}
    for i,j in itertools.combinations(live,2):
        for h,k in itertools.product(range(3),repeat=2):
            if h!=k:
                if not cross:continue
            elif T[i][h]!=T[j][h]:continue
            v+=1;w=v;P.append(w);vartopl[w]=(i,h,j,k)
            C += [[-w,-tags[i,h]],[-w,-tags[j,k]]]
            enable[i,h].append(w);enable[j,k].append(w)
            def same(q,a,r):
                for b in range(D[a]):
                    x,y=loc[q,a,b],loc[r,a,b];C.extend([[-w,-x,y],[-w,x,-y]])
            if h==k:
                for a in range(3):
                    if a!=h:same(i,a,j)
            else:
                for q,a,z in [(i,k,T[j][k]),(j,h,T[i][h])]:
                   for b in range(D[a]):
                      x=loc[q,a,b];C.append([-w,x if z>>b&1 else -x])
                a=3-h-k;same(i,a,j)
    if not P:return {'status':'no_packet','tangent_rank':rank}
    C.append(P)
    prev=None
    for x in P:
       v+=1;g=v;C.append([-x,g])
       if prev:C.extend([[-prev,g],[-x,-prev]])
       prev=g
    for q in live:
        for i,j in itertools.combinations(range(3),2):
            C.append([-tags[q,i],-tags[q,j]]+enable[q,3-i-j])
    dep=[[]for j in A]
    for i,c in enumerate(K,len(A)+1):
        for j in bits(c):dep[j].append(i)
    for j,z in enumerate(dep,1):
        if not z:C.append([j if p>>(j-1)&1 else -j])
        else:X.append([j if p>>(j-1)&1 else -j]+z)
    fn=Path(prefix+'.xcnf');S=Path(prefix+'.solver.log')
    with fn.open('w')as f:
      print('p cnf',v,len(C)+len(X),file=f)
      for c in C:print(*c,0,file=f)
      for c in X:print('x'+str(c[0]),*c[1:],0,file=f)
    with S.open('w')as f:
      try:r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),str(fn)],stdout=f,stderr=f,timeout=lim+5).returncode
      except subprocess.TimeoutExpired:r=0
    info={'status':r,'packets':len(P),'variables':v,'tangent_rank':rank,'nullity':len(K)}
    if r!=10:return info
    V={int(x)for l in S.read_text().splitlines()if l.startswith('v ')for x in l[2:].split()if int(x)>0}
    assert len(set(P)&V)==1
    pack=vartopl[next(iter(set(P)&V))]
    W=[list(t)for t in T]
    for j,(q,a,i) in enumerate(A,1):
      if j in V:W[q][a]^=1<<i
    if kill is not None:W.pop(kill)
    W=[tuple(z)for z in W if all(z)]
    assert calc(W)==target and len(W)<=32
    info.update({'terms':W,'rank':len(W),'packet':pack})
    return info
def main():
 lo,hi=map(int,sys.argv[1:3]);cross=len(sys.argv)>3 and sys.argv[3]=='cross'
 J=json.loads(Path('binary425-D142-exact-oblique-rank33-pool.json').read_bytes())['pool']
 R=[]
 for fn in ('binary425-D155-near-candidate-sat-0-170.jsonl','binary425-D155-near-candidate-sat-170-2941.jsonl'):
    for l in Path(fn).read_text().splitlines():
       z=json.loads(l)
       if z.get('status')==20:R.append(z)
 R.sort(key=lambda r:r['order'])
 out=[];t0=time.time();fn=Path(f'binary425-D157-paired-mixed-sat-{lo}-{hi}-cross{cross}.jsonl')
 with fn.open('w')as f:
  for m,r0 in enumerate(R[lo:hi],lo):
    i,k=r0['state'],r0['kill'];T=J[i]['terms'];z=paired(T,k,str(fn.with_suffix(''))+'.current',3.0,cross)
    z.update({'state':i,'kill':k,'order':r0['order']})
    print(json.dumps(z,separators=(',',':')),file=f,flush=True)
    if 'terms'in z:
       Path('binary425-D157-PAIRED-MIXED-RANK32-EXACT.json').write_text(json.dumps({'shape':[4,2,5],'input':J[i],'result':z},indent=2)+'\n')
       print('EXACT RANK',z['rank'],'state',i,'slot',k,'order',r0['order'],flush=True);return
    out.append(z.get('status'))
    if len(out)%20==0:print('tested',len(out),'statuses',collections.Counter(out),'t',round(time.time()-t0,3),flush=True)
 print('done',len(out),collections.Counter(out),round(time.time()-t0,3),flush=True)
if __name__=='__main__':main()
