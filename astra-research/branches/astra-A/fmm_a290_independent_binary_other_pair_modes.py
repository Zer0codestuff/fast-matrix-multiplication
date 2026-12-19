"""Independent pure F2 encoding: raw local tensor equations, slot-rank minors, full pair-column dependence."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,time
from fractions import Fraction as F
from fmm_a285_fixed_axis_nonlinear_pair_merger_screen import raw_dyad
from fmm_a286_fixed_axis_nonlinear_ternary_merger_CEGIS import named
from collections import defaultdict

def inds(x):
 while x:
    u=x&-x;yield u.bit_length()-1;x^=u

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('learned',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=35);p.add_argument('--with-fixed',type=int,choices=(0,1),required=True);p.add_argument('--limit',type=int,default=80);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];L=R-275;V=T[Z['fixed_axis']];dims=[len(T[k][0]) for k in Z['variable_axes']];M=raw_dyad(Z,T);ix={};Q=[];CL=[[-1],[2]];XR=[];K={};n=2;start=time.monotonic()
 def var():
    nonlocal n
    n+=1;return n
 def mkxor(xs,b=0):
    S=set()
    for t in xs:
       if t==1:continue
       if t==2:b^=1;continue
       if t in S:S.remove(t)
       else:S.add(t)
    Q=sorted(S)
    if not Q:
       if b:CL.append([])
    elif len(Q)==1:CL.append([Q[0] if b else -Q[0]])
    else:XR.append((Q,b))
 def mkand(a,b):
    if a==1 or b==1:return 1
    if a==2:return b
    if b==2:return a
    if a==b:return a
    z=var();CL.extend([[-z,a],[-z,b],[z,-a,-b]]);return z
 for r,G in enumerate(M[275:],275):
    W={}
    for k,e in G.items():
       if len(e)==1 and 0 in e:W[k]=2 if abs(e[0])==1 else 1;continue
       h,_=named(e)
       if h not in ix:ix[h]=var()
       W[k]=ix[h]
    Q.append(W);CL.append(sorted(set(W.values())))
 out={};target={}
 axes=Z['variable_axes']
 for r in range(275,R):
    u,w=[T[a][r] for a in axes];v=V[r]
    for i,j in product((i for i,a in enumerate(u) if a),(j for j,a in enumerate(w) if a)):
       k=i*dims[1]+j
       for l,x in enumerate(v):
          if x:target[l,k]=target.get((l,k),0)^1
    for k,t in Q[r-275].items():
       for l,x in enumerate(v):
          if x:out.setdefault((l,k),[]).append(t)
 for h in out.keys()|target.keys():mkxor(out.get(h,[]),target.get(h,0))
 def reduce(b):
    for i,v in K.items():
       if b>>i&1:b^=v
    return b
 def mkor(P):
    G=sorted(set(P)-{1})
    if not G:return 1
    if 2 in G:return 2
    if len(G)==1:return G[0]
    h=var();CL.extend([[-v,h] for v in G]);CL.append([-h,*G]);return h
 dfix=len(V[0]);active_axis=axes[a.with_fixed];Qpair=[]
 for r in range(275,R):
    W=Q[r-275];B=defaultdict(list)
    for k,v in W.items():B[divmod(k,dims[1])[a.with_fixed]].append(v)
    Qpair.append({i*dfix+j:q for i,w in B.items() if (q:=mkor(w))!=1 for j,t in enumerate(V[r]) if t});
 for r in range(275):
    v=sum(1<<(i*dfix+j) for i,t in enumerate(T[active_axis][r]) if t for j,b in enumerate(V[r]) if b);w=reduce(v);assert w;K[(w&-w).bit_length()-1]=w
 # Quotient columns in the physical raw pair basis, using a distinct bitset eliminator.
 J0={k:reduce(1<<k) for W in Qpair for k in W};C={};C0=[var() for r in range(L)];CL.append(C0)
 for r,W in enumerate(Qpair):
    J=defaultdict(list)
    for k,z in W.items():
       for l in inds(J0[k]):J[l].append(z)
    for l,P in J.items():
       S=set()
       for u in P:
          if u in S:S.remove(u)
          else:S.add(u)
       if not S:continue
       if len(S)==1:v=next(iter(S))
       else:v=var();mkxor([v,*sorted(S)])
       C.setdefault(l,[]).append(mkand(C0[r],v))
 for h in sorted(C):mkxor(C[h])
 before=(len(CL),len(XR));learn=json.loads(a.learned.read_bytes());assert learn['fixed_axis']==Z['fixed_axis'];H=[]
 def addminor(c):
    r,a,b,c,d=c;G=Q[r-275];mkxor([mkand(G.get(a,1),G.get(b,1)),mkand(G.get(c,1),G.get(d,1))]);
 for l in learn['learned_rank_minors']:
    for t in l:addminor(t)
 exe='../astra-F/sat-local/cms/build/cryptominisat5';status=None
 for it in range(a.limit):
    f=a.out.with_name(a.out.stem+f'-iter-{it}.xcnf');
    with f.open('x') as q:
       print('p cnf',n,len(CL)+len(XR),file=q)
       for c in CL:print(*c,0,file=q)
       for xs,b in XR:print('x'+str(xs[0] if b else -xs[0]),*xs[1:],0,file=q)
    left=a.seconds-(time.monotonic()-start)
    if left<=0:break
    p=subprocess.run([exe,'--maxtime',str(max(1,int(left))),'--verb','0',str(f)],capture_output=True,text=True,timeout=left+5)
    log=f.with_suffix('.log');log.open('x').write(p.stdout+p.stderr);status={10:'sat',20:'unsat'}.get(p.returncode,'unknown');print(dict(iter=it,status=status,vars=n,cl=len(CL),xr=len(XR),elapsed=time.monotonic()-start),flush=True)
    if status!='sat':break
    V0={int(x) for l in p.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0};bad=[]
    for r,W in enumerate(Q,275):
       U={k for k,v in W.items() if v in V0};assert U
       z=min(U);i,j=divmod(z,dims[1]);
       for s,t in product(range(dims[0]),range(dims[1])):
          a0,b,c=s*dims[1]+t,i*dims[1]+t,s*dims[1]+j
          if (a0 in U)!=((b in U) and (c in U)):bad.append((r,z,a0,b,c))
    if not bad:
       q=a.out.with_name(a.out.stem+'-parity-witness.json');q.open('x').write(json.dumps(dict(dyads_by_support=[[k for k,v in W.items() if v in V0] for W in Q],projected_dependency=[i+275 for i,v in enumerate(C0) if v in V0]),indent=2));break
    bad=bad[:32];H.append(bad)
    for c in bad:addminor(c)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],fixed_axis=Z['fixed_axis'],projection=active_axis+Z['fixed_axis'],dyad_fiber=str(a.source),raw_tensor_equations=len(out.keys()|target.keys()),anchor_pair_quotient_rows=len(C),ternary_alias_bits=len(ix),base_clauses=before[0],base_xors=before[1],status=status,new_rank_one_cuts=H,scope='Pure F2 relaxed model: direct local tensor equations, exact same-raw-entry aliases from the Q fiber, arbitrary pair dependence modulo anchors through the row/column supports of the nonzero dyads, and necessary rank-one minors. UNSAT independently rules out characteristic-zero ternary pair rank drop in this fiber.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
