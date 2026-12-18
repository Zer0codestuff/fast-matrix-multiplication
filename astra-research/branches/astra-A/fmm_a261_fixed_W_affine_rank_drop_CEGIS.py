"""Complete affine-tangent lattice search at bounded coefficient values, followed by exact quadratic checks."""
from fmm_a254_native313_fixed_output_full_rational_tangent import *
from fmm_a209_local_hensel_2adic import ev
import z3

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('tangent',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=58);p.add_argument('--target-even',type=int,default=0);p.add_argument('--rounds',type=int,default=55);p.add_argument('--merge-screen',type=Path,required=True);p.add_argument('--known-rows',type=Path);p.add_argument('--op',choices=('zero','merge','all'),default='all');a=p.parse_args();start=time.monotonic()
 A=json.loads(a.seed.read_bytes());T=[np.array(A[k],dtype=np.int64) for k in ('u','v','w')];F=[v[275:] for v in T];Y=ev(F);D=[w.shape[1] for w in F];off=[0,38*D[0]];base=np.concatenate([v.ravel() for v in F[:2]]);Z=json.loads(a.tangent.read_bytes());G=Z['local_fixed_W_orbit_support_generators'];n=len(G);N=[[0]*n for _ in base];
 for i,d in enumerate(G):
    for j,u in d:N[j][i]=u
 Q=[j for j,v in enumerate(N) if any(v)];
 assert all(abs(int(base[j]))<=1 for j in range(len(base)) if j not in set(Q))
 # Choose a well-scaled invertible raw coefficient minor whose values are the integer parameters.
 P=[];B={};p0=65521
 for j in sorted(Q,key=lambda i:(sum(bool(x) for x in N[i]),max(map(abs,N[i])),sum(map(abs,N[i])),i)):
    w={i:x%p0 for i,x in enumerate(N[j]) if x%p0}
    while w:
        h=min(w)
        if h not in B:
           u=pow(w[h],-1,p0);B[h]={i:x*u%p0 for i,x in w.items()};P.append(j);break
        c=w[h]
        for i,v in B[h].items():
           q=(w.get(i,0)-c*v)%p0
           if q:w[i]=q
           elif i in w:del w[i]
    if len(P)==n:break
 assert len(P)==n
 C=fmpz_mat([N[j] for j in P]).transpose();E=fmpz_mat([N[j] for j in Q]).transpose();Z0=C.solve(E);L={}
 for i,j in enumerate(Q):
    den=math.lcm(*(int(Z0[k,i].denominator) for k in range(n)));v=[int(Z0[k,i].numerator)*(den//int(Z0[k,i].denominator)) for k in range(n)];
    g=math.gcd(den,*v);den//=g;v=[b//g for b in v];L[j]=(den,v)
    assert all(sum(v[k]*N[P[k]][u] for k in range(n))==den*N[j][u] for u in range(n))
 ranges=(-1,0,1) if a.target_even==0 else (-2,-1,0,1,2)
 z=z3.Solver();z.set(timeout=7000);X=[z3.Int('t'+str(j)) for j in range(n)];E={};const=0;K=[]
 for i,v in enumerate(X):z.add(v>=min(ranges),v<=max(ranges))
 for j,(d,v) in L.items():
    y=sum(w*(X[k]-int(base[P[k]])) for k,w in enumerate(v) if w)+d*int(base[j]);
    if d==1:Z1=y;z.add(Z1>=min(ranges),Z1<=max(ranges))
    else:
       Z1=z3.Int('c'+str(j));z.add(Z1>=min(ranges),Z1<=max(ranges),d*Z1==y)
    E[j]=Z1
    if a.target_even:K.append((z3.Or(Z1==2,Z1==-2),1))
 if a.target_even:z.add(z3.PbLe(K,a.target_even))
 print(dict(full_raw_tangent_dim=n,affected=len(Q),max_pivot_denominator=max(d for d,v in L.values()),constraints=len(z.assertions()),target_even=a.target_even),flush=True)
 def elem(i,j,k):
    acc=[]
    for u in range(38):
       w=int(F[2][u,k]);
       if not w:continue
       h=off[0]+u*D[0]+i;l=off[1]+u*D[1]+j
       a0=E.get(h,int(base[h]));b=E.get(l,int(base[l]));
       if (isinstance(a0,int) and not a0) or (isinstance(b,int) and not b):continue
       acc.append((w,a0,b))
    return acc
 choices=[];A0=[np.concatenate((T[k][:275],F[k]),axis=0) for k in range(3)]
 def node(r,k,i):
     if r<275 or k==2:return int(T[k][r,i])
     j=off[k]+(r-275)*D[k]+i;return E.get(j,int(base[j]))
 def equal0(a0,b0,axis,num,den):
     return [den*node(a0,axis,j)==num*node(b0,axis,j) for j in range(D[axis])]
 for C0 in json.loads(a.merge_screen.read_bytes())['affine_feasible']:
     K0=C0['kind'];slots=C0['slots'];
     if K0=='zero_factor':
         if a.op!='merge':choices.append(z3.And([node(slots[0],C0['axis'],i)==0 for i in range(D[C0['axis']])]))
     elif a.op!='zero':
         if K0=='shares_W_plus_one_mode':
             u,d=C0['ratio'];choices.append(z3.And(equal0(*slots,C0['axis'],u,d)))
         else:
             choices.append(z3.And(equal0(*slots,0,*C0['ratios'][0])+equal0(*slots,1,*C0['ratios'][1])))
 z.add(z3.Or(choices));print('rank-drop alternatives',len(choices),flush=True)
 R=[];visited=set();best=None;status='incomplete';root_solver=None
 if a.known_rows:
     for C0 in json.loads(a.known_rows.read_bytes())['history']:
         for e in C0['learned']:
             e0,b=divmod(e,D[1]*D[2]);e1,e2=divmod(b,D[2]);I=(e0,e1,e2)
             z.add(sum(c*u*v for c,u,v in elem(*I))==int(Y[I]));visited.add(e)
 for i in range(a.rounds):
    if time.monotonic()-start>a.seconds:break
    res=z.check();
    if root_solver is None:root_solver=str(res)
    if res!=z3.sat:status=str(res);break
    m=z.model();V=base.copy();H=[m.eval(x).as_long() for x in X]
    for j,(d,v) in L.items():
        x=d*int(base[j])+sum(w*(H[k]-int(base[P[k]])) for k,w in enumerate(v) if w);assert x%d==0;V[j]=x//d
    assert set(map(int,V))<=set(ranges)
    U=[V[:off[1]].reshape(38,D[0]),V[off[1]:].reshape(38,D[1]),F[2]];P0=ev(U)-Y;w0=np.nonzero(P0);count=len(w0[0]);
    if not count:best=U;status='exact';break
    C=[]
    for s,t,w in zip(*w0):
        f=int((s*D[1]+t)*D[2]+w)
        if f in visited:continue
        G0=elem(s,t,w);pr=sum(int(not isinstance(u,int) and not isinstance(v,int)) for c,u,v in G0);C.append((pr,len(G0),f,(int(s),int(t),int(w)),G0))
    C.sort(key=lambda t:t[:3]);assert C;learn=[]
    for pr,l,e,I,J in C[:4]:
        z.add(sum(c*u*v for c,u,v in J)==int(Y[I]));visited.add(e);learn.append(e)
    R.append(dict(iteration=i,nonzero_residual=count,learned=learn));print(R[-1],flush=True)
 result=None
 if best is not None:
    V=[np.concatenate((w[:275],q),axis=0).tolist() for w,q in zip(T,best)];f=a.out.with_name(a.out.stem+'-EXACT.json')
    W=[tuple(tuple(F(z) for z in v) for v in x) for x in zip(*V) if all(any(v) for v in x)]
    while True:
       P=[primitive_triple(w) for w in W];choice=None
       for k in range(3):
           i,j=(k+1)%3,(k+2)%3;B={}
           for z,(u,s) in enumerate(P):
               q=u[i],u[j]
               if q not in B:B[q]=z;continue
               y=B[q];v,t=P[y];K=list(u);K[k]=tuple(t*a+s*b for a,b in zip(v[k],u[k]));
               W=[w for h,w in enumerate(W) if h not in (y,z)];
               if any(K[k]):W.append(tuple(tuple(map(F,v)) for v in K))
               choice=True;break
           if choice:break
       if not choice:break
    assert len(W)<313 and all(x.denominator==1 for w in W for v in w for x in v)
    from fmm_a03_targeted_flips import render
    render(A['n'],W,f)
    result=dict(path=str(f),rank=len(W),ternary=all(abs(x)<=1 for w in W for v in w for x in v))
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),tangent=str(a.tangent),tangent_dim=n,pivot_coefficients=P,target_even=a.target_even,scope='Fixed-W affine tangent slice with a finite disjunction of local rank-drop sufficient relations. UNSAT or timeout does not rule out rank 312 globally.',
     candidate_supports=len(Q),linear_feasibility=root_solver,status=status,history=R,exact_result=result),q,indent=2);q.write('\n')
 print(dict(linear_feasibility=root_solver,terminal=status,exact=result),flush=True)
if __name__=='__main__':main()
