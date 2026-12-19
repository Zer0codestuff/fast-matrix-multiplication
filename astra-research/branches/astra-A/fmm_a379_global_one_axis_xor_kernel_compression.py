"""Independent exact Gaussian compression of the full mixed-axis binary Jacobian SAT model."""
from pathlib import Path
import argparse,collections,json,subprocess,time
from fmm_a288_independent_binary_pair_fiber_audit import inds

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);a=p.parse_args();Z=json.loads(a.source.read_bytes());n=Z['active_roots'];F=a.source.with_suffix('.xcnf');start=time.monotonic();X=[];C=[];G={};
 for l in F.open():
    z=l.split()
    if z[0]=='p':continue
    if z[0].startswith('x'):
       assert z[0][1]=='-';l=[-int(z[0][1:])]+list(map(int,z[1:-1]));assert all(1<=i<=n for i in l);X.append((len(l),sum(1<<j for j in l)))
    else:C.append(list(map(int,z[:-1])))
 # Sparse-first pivot selection; row elimination is exact F2 integer bit arithmetic.
 X.sort();ranks=[];stop=False
 for i,(_,x)in enumerate(X):
    if i%1024==0 and time.monotonic()-start>a.seconds*.70:stop=True;break
    while x:
       q=(x&-x).bit_length()-1
       y=G.get(q)
       if y is None:G[q]=x;break
       x^=y
    if i%8192==0:print(dict(processed=i,rank=len(G),rows=len(X),elapsed=time.monotonic()-start),flush=True)
 if stop:
    with a.out.open('x') as q:json.dump(dict(source=str(a.source),status='incomplete-column-span',rank_partial=len(G),processed=i,rows=len(X)),q,indent=2);q.write('\n')
    return
 F0=sorted(set(range(1,n+1))-G.keys());E={j:1<<i for i,j in enumerate(F0,1)}
 for j,x in sorted(G.items(),reverse=True):
    y=0
    for k in inds(x^(1<<j)):y^=E[k]
    E[j]=y
 # Substitution check for every original homogeneous XOR row.
 for _,x in X:
    y=0
    for j in inds(x):y^=E[j]
    assert y==0
 p0=len(F0);A={0:0};C0={};Y=[];D=[];h=0
 def fresh():
    nonlocal p0
    p0+=1;return p0
 def alias(v):
    if not v:return 0
    if v.bit_count()==1:return v.bit_length()-1
    if v not in A:A[v]=fresh();Y.append([A[v],*inds(v)])
    return A[v]
 for clause in C:
    out=set();skip=False
    for l in clause:
       k=abs(l)
       if k<=n:
          c=alias(E[k]);
          if c==0:
             if l<0:skip=True;break
             continue
       else:
          if k not in C0:C0[k]=fresh()
          c=C0[k]
       c=c if l>0 else -c
       if -c in out:skip=True;break
       out.add(c)
    if not skip:D.append(tuple(sorted(out)))
 D=sorted(set(D));print(dict(original_xors=len(X),rank=len(G),free_bits=len(F0),same_aliases=len(A),clauses=len(D),alias_xors=len(Y),vars=p0,elapsed=time.monotonic()-start),flush=True)
 f=a.out.with_suffix('.xcnf');
 with f.open('x') as q:
    print('p cnf',p0,len(D)+len(Y),file=q)
    for C0 in D:print(*C0,0,file=q)
    for l in Y:print('x'+str(-l[0]),*l[1:],0,file=q)
 exe='../astra-F/sat-local/cms/build/cryptominisat5';left=max(2,a.seconds-(time.monotonic()-start));
 try:r=subprocess.run([exe,'--maxtime',str(int(left)),'--verb','0',str(f)],capture_output=True,text=True,timeout=left+5)
 except subprocess.TimeoutExpired:r=None
 status=None
 if r is not None:
    f.with_suffix('.log').open('x').write(r.stdout+r.stderr);status={10:'sat',20:'unsat'}.get(r.returncode,'unknown');
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),original_xors=len(X),rank=len(G),free_bits=len(F0),same_aliases=len(A),clauses=len(D),alias_xors=len(Y),vars=p0,status=status,scope='Exact substitution of the entire mixed-axis Jacobian kernel into A378 one-axis and dead-slot clauses. All original XOR rows checked identically after substitution.'),q,indent=2);q.write('\n')
 print(dict(status=status,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
