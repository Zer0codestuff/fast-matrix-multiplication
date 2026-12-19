"""Pure binary factor model of entire exact fixed-axis fiber, using stacked tomography and saturation."""
from pathlib import Path
from itertools import product
import argparse,json,math,random,subprocess,time
from fractions import Fraction as F
from fmm_a26_integral_smith_basis import smith
from fmm_a288_independent_binary_pair_fiber_audit import inds
from fmm_a287_fixed_axis_full_nonlinear_pair_dependence import named
from collections import defaultdict, Counter

def basis_int(A):
 C=[]
 for w in A:
    w=list(map(F,w));m=math.lcm(*(x.denominator for x in w));u=[int(x*m) for x in w];g=math.gcd(*u);C.append([x//g for x in u]);
 return smith(list(map(list,zip(*C))))[1]

def bits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
def flat(a,b,j):return sum(b<<(i*j) for i in inds(a))

def main():
 p=argparse.ArgumentParser();p.add_argument('tomo',type=Path);p.add_argument('out',type=Path);p.add_argument('--projection',type=int,choices=(0,1,2),default=2);p.add_argument('--seconds',type=int,default=45);a=p.parse_args();Z=json.loads(a.tomo.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];L=R-275;keys=[c['mode'] for c in Z['factor_subspace_bounds']]+[Z['fixed_axis']];A=[T[k] for k in keys];dims=[len(v[0]) for v in A];start=time.monotonic()
 H=Z['factor_subspace_bounds'];assert any(all(r['basis'] is not None for r in C['slots']) for C in H), 'need one-sided coverage for projection argument';BB=[basis_int(A[q][275:]) for q in range(3)];K=[]
 for B in BB:
    J={}
    for r in B:
       b=bits(r)
       for i,v in J.items():
          if b>>i&1:b^=v
       assert b;J[(b&-b).bit_length()-1]=b
    K.append(list(J));
 Q=[[[int(w) for w in v] for v in A[q][275:]] for q in range(3)];C0=[]
 for q in range(2):C0.append([basis_int(r['basis']) if r['basis'] is not None else BB[q] for r in H[q]['slots']])
 # First bit 1 represents False, bit 2 represents True; all other IDs are Boolean variables.
 CL=[[-1],[2]];XR=[];n=2;rankeq={};u0=[];u1=[];Y=[];N=[]
 def var():
    nonlocal n
    n+=1;return n
 def mkxor(xs,b=0):
    xs^=int(bool(xs&2))*2;b^=int(bool(xs&4));xs^=int(bool(xs&4))*4;L=list(inds(xs))
    if not L:
       if b:CL.append([])
    elif len(L)==1:CL.append([L[0] if b else -L[0]])
    else:XR.append((L,b))
 def mkand(a,b):
    if a==1 or b==1:return 1
    if a==2:return b
    if b==2:return a
    if a==b:return a
    z=var();CL.extend([[-z,a],[-z,b],[z,-a,-b]]);return z
 def rawforms(B,C):
    W=[0]*len(B[0]);
    for a,b in zip(B,C):
       for r in inds(bits(a)):W[r]^=1<<b
    return W
 for r in range(L):
    U=[var() for q in C0[0][r]];V=[var() for q in C0[1][r]];N.append((U,V));CL.extend([U,V]);u0.append(rawforms(C0[0][r],U));u1.append(rawforms(C0[1][r],V));W=[[mkand(x,y) for y in V] for x in U];
    field=[bits(Q[k][r]) for k in range(3)];dyad={}
    for i,b in enumerate(C0[0][r]):
       for j,c in enumerate(C0[1][r]):
          a0=bits(b);b0=bits(c);need=1<<W[i][j];
          for u,v in product(inds(a0),inds(b0)):dyad[u*dims[1]+v]=dyad.get(u*dims[1]+v,0)^need
          for u,v,w in product((x for x in inds(a0) if x in K[0]),(x for x in inds(b0) if x in K[1]),(x for x in inds(field[2]) if x in K[2])):
             rankeq[u,v,w]=rankeq.get((u,v,w),0)^need
    for u,v,w in product(*[[x for x in inds(field[k]) if x in K[k]] for k in range(3)]):rankeq[u,v,w]=rankeq.get((u,v,w),0)^4
    Y.append(dyad)
 for e in rankeq.values():mkxor(e)
 # Need a dependence in one projected pair, after exact F2 quotient by all 275 anchor columns.
 mode=a.projection;i,j=(mode+1)%3,(mode+2)%3;B={};
 def reduce(b,c=0):
    for u,(v,p) in B.items():
       if b>>u&1:b^=v;c^=p
    return b,c
 for r in range(275):
    d=flat(bits(A[i][r]),bits(A[j][r]),dims[j]);z,w=reduce(d,1<<r);assert z;B[(z&-z).bit_length()-1]=(z,w)
 slope=[var() for t in range(L)];CL.append(slope);X0={};AA={}
 def alias(e):
    if not e:return 1
    if e.bit_count()==1:return e.bit_length()-1
    if e not in AA:AA[e]=var();mkxor(e^(1<<AA[e]));
    return AA[e]
 for r in range(L):
    if mode==2:Y0=Y[r]
    elif mode==0:Y0={k*dims[2]+j:y for k,y in enumerate(u1[r]) if y for j in inds(bits(Q[2][r]))}
    else:Y0={j*dims[0]+k:y for k,y in enumerate(u0[r]) if y for j in inds(bits(Q[2][r]))}
    S0={}
    for k,y in Y0.items():
       if not y:continue
       z,_=reduce(1<<k)
       for l in inds(z):S0[l]=S0.get(l,0)^y
    for l,y in S0.items():
       if y:X0[l]=X0.get(l,0)^(1<<mkand(slope[r],alias(y)))
 for e in X0.values():mkxor(e)
 f=a.out.with_suffix('.xcnf')
 with f.open('x') as q:
    print('p cnf',n,len(CL)+len(XR),file=q)
    for c in CL:print(*c,0,file=q)
    for xs,b in XR:print('x'+str(xs[0] if b else -xs[0]),*xs[1:],0,file=q)
 print(dict(fixed=keys[2],pivot_pair=keys[i]+keys[j],factor_variables=sum(len(u)+len(v) for u,v in N),vars=n,cl=len(CL),xr=len(XR),elapsed=time.monotonic()-start),flush=True)
 exe='../astra-F/sat-local/cms/build/cryptominisat5';left=max(2,a.seconds-(time.monotonic()-start));
 try:r=subprocess.run([exe,'--maxtime',str(int(left)),'--verb','0',str(f)],capture_output=True,text=True,timeout=left+5)
 except subprocess.TimeoutExpired:r=None
 status=None;scheme=None;log=f.with_suffix('.log')
 if r is not None:
    log.open('x').write(r.stdout+r.stderr);status={10:'sat',20:'unsat'}.get(r.returncode,'unknown');
    if status=='sat':
       model={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0};X=[[bits(v) for v in A[k]] for k in range(3)]
       for u,(J0,J1) in enumerate(N,275):
          for m,J in enumerate((J0,J1)):
             x=0
             for i0,b in zip(J,C0[m][u-275]):
                if i0 in model:x^=bits(b)
             assert x;X[m][u]=x
       B0=0;C1=0
       for r,t in enumerate(slope,275):
          if t in model:B0^=flat(X[i][r],X[j][r],dims[j]);C1^=1<<r
       assert C1;z,w=reduce(B0,C1);assert z==0
       v=next(inds(w));
       for p0 in inds(w^(1<<v)):X[mode][p0]^=X[mode][v]
       ids=[i for i in range(R) if i!=v and all(X[k][i] for k in range(3))];
       S={keys[k]:[[X[k][i]>>j&1 for j in range(dims[k])] for i in ids] for k in range(3)}
       f0=a.out.with_name(a.out.stem+'-BINARY-RANK312-candidate.json');
       with f0.open('x') as q:json.dump(dict(n=T['n'],m=len(ids),**S),q,separators=(',',':'));q.write('\n')
       scheme=dict(path=str(f0),m=len(ids),dependency=list(inds(w)),pivot=v)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],tomography=str(a.tomo),fixed_axis=keys[2],projected_pair=keys[i]+keys[j],compact_indices=K,variables=n,clauses=len(CL),xors=len(XR),status=status,scheme=scheme,scope='Pure F2 relaxation for full exact fixed-axis fiber with ternary factors and 275 anchors fixed. Rational slot factors are confined by lifted cocircuit stacks, using saturated integer subspaces before reduction. SAT is a valid new binary scheme after actual tensor verification; UNSAT bars that pair projection for ternary Q solutions.'),q,indent=2);q.write('\n')
 print(dict(status=status,scheme=scheme,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
