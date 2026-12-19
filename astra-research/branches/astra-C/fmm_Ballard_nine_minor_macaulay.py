"""Degree k+1 Macaulay consequences of low slice-rank obstructions, over Q."""
from pathlib import Path
src=Path('fmm_Ballard_lowrank_span_power_fast.py').read_text().split('\nO=[];tries=0')[0]
exec(src)
from math import factorial
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

def comps(ms):
    exps=np.zeros((len(ms),n),dtype=np.int64)
    for i,mon in enumerate(ms):
        for j in mon:exps[i,j]+=1
    return exps

def solve(D,h):
    try:
        # Exact over Q, modular membership is only a sieve.
        aa=DomainMatrix.from_Matrix(Matrix(D.tolist()).T).convert_to(ZZ)
        bb=DomainMatrix.from_Matrix(Matrix(h.tolist())).convert_to(ZZ)
        yy,den=aa.solve_den(bb,method='rref')
        assert aa*yy==bb*den
        return [v/den for v in yy.to_Matrix()]
    except Exception:
        try:
            aa=Matrix(D.tolist()).T; bb=Matrix(h.tolist())
            yy=aa.gauss_jordan_solve(bb)[0]
            assert aa*yy==bb
            return list(yy)
        except ValueError:return None

S={}
for f in ['C-FMM-323-Ballard-nine-uniform-audit.json','C-FMM-279-Ballard-nine-critical-rankone-audit.json','C-FMM-308-Ballard-nine-lowrank-minor-powers.json']:
    C=json.loads(Path(f).read_text());S[f]={tuple(r['ids']) for r in C.values() if 'ids' in r} if isinstance(C,dict) else {tuple(r['ids']) for r in C}
proofs=set().union(*S.values())
records=[r for r in records if tuple(r['ids']) not in proofs]
print('Starting',len(records), {f:len(q) for f,q in S.items()},flush=True)
O=[];tested=0
for r in records:
 ids=r['ids'];goal=r['goal'];W=[terms[ids,m,:].T for m in range(3)]
 W=[V[[j for j,k in piv(V.T)[1]],:] for V in W]
 did=False
 for m in sorted(range(3),key=lambda j:-W[j].shape[0]):
    A,B,C=[W[(m+j)%3] for j in range(3)];n,b,c=A.shape[0],B.shape[0],C.shape[0]
    k=goal-n+2
    if not 2<=k<=min(a.max_minor,b,c):continue
    M=np.einsum('ir,jr,kr->jki',A,B,C)
    G,mons,locs=determinant_coeffs(M,k)
    did=True;_,qq=piv(G);prof0=[j for _,j in qq]
    def macaulay(ext):
      higher=list(combinations_with_replacement(range(n),k+ext))
      increments=list(combinations_with_replacement(range(n),ext))
      pos={u:i for i,u in enumerate(higher)}
      WW=np.zeros((len(increments)*len(prof0),len(higher)),dtype=np.int64)
      for j,e in enumerate(increments):
          zz=[pos[tuple(sorted(e+mm))] for mm in mons]
          WW[j*len(prof0):(j+1)*len(prof0),zz]=G[prof0]
      return higher,increments,WW
    for ext in (1,2):
     if ext==2 and k+n>10: continue
     pows,inc,G2=macaulay(ext);R,pivots=piv(G2);prof=[j for _,j in pivots]
     H=np.asarray(pows);d=k+ext
     mul=np.asarray([factorial(d)//math.prod(factorial(mm.count(i)) for i in set(mm)) for mm in pows],dtype=np.int64)
     hits=False
     for sz in range(1,a.max_support+1):
        U=candidates(n,sz);V=np.prod(U[:,H],axis=2)*mul[None,:]
        Z0=V.copy()%p
        for z,(pos,_) in enumerate(pivots):Z0[:,pos:]=(Z0[:,pos:]-Z0[:,pos,None]*R[z,pos:][None,:])%p
        for f in np.flatnonzero(np.all(Z0==0,axis=1)):
            co=solve(G2[prof],V[f])
            if co is None:continue
            pp=[]
            for j,c0 in zip(prof,co):
                if not c0:continue
                l,t=divmod(j,len(prof0));pp.append(dict(minor=locs[prof0[t]],monomial=[inc[l].count(i) for i in range(n)],coeff=str(c0)))
            O.append(dict(ids=ids,mode=m,linear=[str(v) for v in U[f]],power=d,minor_size=k,certificate=pp));hits=True;break
        if hits:break
     if hits:break
    if hits:break
 if did:
  tested+=1
  if len(O) and tuple(O[-1]['ids'])==tuple(ids):
      print('new',tested,len(O),ids,'d',O[-1]['power'],'terms',len(O[-1]['certificate']),flush=True)
      Path(a.out).write_text(json.dumps(O,indent=2))
  elif tested%10==0:print('tested',tested,'proved',len(O),flush=True)
Path(a.out).write_text(json.dumps(O,indent=2))
print('finished',tested,'proved',len(O),flush=True)
