"""Exact rectangular MM fixed-W SAT strengthened by tight-slice biorthogonality."""
from pathlib import Path
import itertools,json,argparse,subprocess
from binary425_D128_pinned_involution_sat import SAT
from binary425_D129_binary_fixed_axis_confinements import X,DIM,bits,lookup,common,bases,xor,solve_lin
from binary425_D131_fixedW_affine_tight_screen import contractions
def run(a):
 J=json.loads(Path('binary425-D129-fixed-axis-curated-results.json').read_bytes())['results']
 R=next(q for q in J if q['source']==a.case and q['fixed_axis']==2);assert 'confinements'in R
 W=R['direction'];A,B=R['confinements'];n=len(W)
 S=SAT()
 x=[[S.var()for v in V]for V in A];y=[[S.var()for v in V]for V in B]
 def lith(V,H):
    if not H:return 0
    if len(H)==1:return V[H[0]]
    q=S.var();S.xor.append(([q]+[V[i]for i in H],0));return q
 form=[[[lith(U,[j for j,x0 in enumerate(V)if x0>>i&1])for i in range(d)]for U,V in zip(Q,F)]for d,Q,F in ((8,x,A),(20,y,B))]
 for U in x+y:S.cnf.append(U)
 groups={}
 for i,w in enumerate(W):
    if w in groups:
      j=groups[w];assert A[j]==A[i]and B[j]==B[i]
      S.lexico(x[j],x[i])
    groups[w]=i
 eq=[set()for _ in range(1600)]
 for k,w in enumerate(W):
    for i,u in enumerate(A[k]):
     for j,v in enumerate(B[k]):
      s=S.prod(x[k][i],y[k][j])
      for t,p,q in itertools.product(bits(u),bits(v),bits(w)):
       eq[(t*20+p)*10+q].add(s)
 H={(i*20+j)*10+k for i,j,k in X}
 for t,c in enumerate(eq):
    if not c:assert t not in H
    else:S.xor.append((sorted(c),t in H))
 tight=[]
 for q,R0,C0,L,M in contractions():
   I=[i for i,w in enumerate(W)if (q&w).bit_count()%2]
   assert len(I)>=len(C0)
   if len(I)!=len(C0):continue
   tight.append(q)
   from binary425_D114_pair_span_exact_hyperplanes import rep
   for i,j in itertools.product(I,I):
    F=set()
    for l,a0 in enumerate(A[j]):
      z=rep(L,a0);assert z is not None
      for m,b0 in enumerate(B[i]):
       if (z&b0).bit_count()%2:F.add(S.prod(x[j][l],y[i][m]))
    if not F:assert i!=j
    else:S.xor.append((sorted(F),i==j))
 if a.anchor:
    from binary425_D129_binary_fixed_axis_confinements import lifts_to_original
    k,j=map(int,(a.case.split('-')[1],a.case.split('drop')[1]))
    T=lifts_to_original(json.loads(Path('binary425-D108-input-bits.json').read_bytes())['pool'][k]['terms']);T.pop(j)
    for i in a.anchor:
      for u,v in enumerate(T[i][:2]):
       for b,z in enumerate(form[u][i]):
        m=v>>b&1
        if not z:
         if m:print('anchor outside exact confinement',i,u,b,flush=True);return
        else:S.cnf.append([z if m else -z])
 p=a.output.with_suffix('.xcnf');l=a.output.with_suffix('.solver.log');S.write(p)
 out={'case':a.case,'tight_slices':tight,'variables':S.v,'constraints':len(S.cnf),'xors':len(S.xor),'anchored':a.anchor}
 print(out,flush=True)
 with l.open('w')as f:
    try:s=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(a.limit),'--random',str(a.seed),str(p)],stdout=f,stderr=f,timeout=a.limit+5).returncode
    except subprocess.TimeoutExpired:s=0
 out['status']=s
 if s==10:
    V={int(x)for t in l.read_text().splitlines()if t.startswith('v ')for x in t[2:].split()if int(x)>0}
    T=[(xor(u for x0,u in zip(x[i],A[i])if x0 in V),xor(v for y0,v in zip(y[i],B[i])if y0 in V),W[i])for i in range(n)]
    G=set(X)
    for u,v,w in T:
      assert all((u,v,w))
      G.symmetric_difference_update(itertools.product(bits(u),bits(v),bits(w)))
    assert not G
    out['terms']=T;out['rank']=len(T)
    print('EXACT RANK',len(T),flush=True)
 else:print('completion status',s,flush=True)
 a.output.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
 P=argparse.ArgumentParser();P.add_argument('case');P.add_argument('output',type=Path);P.add_argument('--limit',type=float,default=90);P.add_argument('--seed',type=int,default=425);P.add_argument('--anchor',type=int,nargs='*',default=[]);run(P.parse_args())
