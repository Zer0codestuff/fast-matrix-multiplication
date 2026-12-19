"""Fairer clipped-vs-homogeneous comparator: repeat published-style group search."""
from pathlib import Path
import sys,time,json,subprocess
from E45_adaptive_outer_scan import D
p=Path(__file__).parent
def run(N,rmax):
    tm=time.perf_counter();Q0=json.load(open(p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json'));S=Q0['sources'];K=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
    A={k:int(r)for k,r in zip(K,(p/f'F06-HOMOGENEOUS-CLOSED-TABLE-cap{N}.txt').read_text().split(),strict=True)}
    f=p/'F05-BROAD-UNGROUPED-TABLE-cap96.txt'
    if f.exists():
       Z=iter(map(int,f.read_text().split()))
       for a in range(1,97):
        for b in range(a,97):
         for c in range(b,97):
            r=next(Z);h=(a,b,c)
            if h in A:A[h]=min(A[h],r)
    M=[]
    for i,X in enumerate(S):
       U=X['masks'];G=X['groups']
       M.append(' '.join(map(str,(*X['shape'],X['rank'],len(G),i))))
       M.extend(' '.join(str(t)for V in H for t in V)for H in U)
       M.extend(' '.join(map(str,(j,len(q),*q)))for j,q in G)
    M='\n'.join(M)+'\n';D.N=N;D.A.tables={}
    for h,v in A.items():D.A.put('homogeneous-first+ungrouped',h,v)
    hist=[];focus=((32,57,64),(34,49,64),(41,51,64),(28,49,56))
    def evaluate(A,mode):
       text=f'{N} {len(S)} {mode}\n'+' '.join(str(A[h])for h in K)+'\n'+M
       r=subprocess.run([str(p/'F03_outer_common_factor_grouping.run')],input=text,text=True,stdout=subprocess.PIPE,check=True)
       W={}
       for row in r.stdout.splitlines():
           a,b,c,i,v,l,*G=map(int,row.split());assert len(G)==l
           shape=tuple(sorted((a,b,c)))
           D0=dict(dims=(a,b,c),i=i,groups=G,rank=v,saving=A[shape]-v)
           if shape not in W or v<W[shape]['rank']:W[shape]=D0
       return W
    for i in range(rmax):
       W=evaluate(A,0)
       for k,q in W.items():D.A.put(f'homogeneous-round-{i}',k,q['rank'])
       B=D.run() if W or i==0 else A;C=sum(B[k]<v for k,v in A.items())
       T=dict(round=i,direct=len(W),any=C,focus=[(k,B[k])for k in focus],sec=time.perf_counter()-tm)
       hist.append(T);A=B;print(T,flush=True)
       if C==0:break
       (p/f'F08-HOMOGENEOUS-FIXPOINT-cap{N}.json').write_text(json.dumps(hist,indent=2)+'\n')
    assert i<rmax-1 or C==0
    (p/f'F08-HOMOGENEOUS-FIXPOINT-cap{N}.txt').write_text(' '.join(str(A[h])for h in K)+'\n')
    W=evaluate(A,1)
    for k,q in W.items():D.A.put('ragged-unequal-clipping',k,q['rank'])
    B=D.run()
    T=dict(n=N,total_direct=len(W),after_plain_closure=sum(B[k]<v for k,v in A.items()),focus=[(k,A[k],W.get(k),B[k])for k in focus],largest=sorted(W.values(),key=lambda z:-z['saving'])[:12],secs=time.perf_counter()-tm)
    print(T,flush=True)
    (p/f'F08-RAGGED-VS-HOMOGENEOUS-FIXPOINT-cap{N}.json').write_text(json.dumps(dict(hist=hist,summary=T,all=list(W.values())),indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
