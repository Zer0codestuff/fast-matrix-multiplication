"""Universal monomial-span dual certificates for single fixed-dyad deletions in the 14D atlas."""
from flint import fmpq as Q,fmpq_mat as M
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys,null
from itertools import product
import gzip,json,time

def flat(a,b):return tuple(x*y for x in a for y in b)
def run():
 t0=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);conv=lambda X:[[list(map(Q,v))for v in U]for U in X];A0=[A,*conv(J['A_directions'])];C0=[C,*conv(J['C_directions'])];H=matdyad(A,C)*M(B)
 data=[]
 for t in range(n):
    E=[];seen=set()
    for X,Y in product(A0,C0):
      if not any(X[t])or not any(Y[t]):continue
      w=flat(X[t],Y[t]);g=next(v for v in w if v);w=tuple(v/g for v in w)
      if w not in seen:seen.add(w);E.append(w)
    data.append(E)
 out=[];stats={}
 for t in range(n):
    F=M([w for i,S in enumerate(data)if i!=t for w in S]);U=rows(F,ys(F.transpose()));N=null(U).transpose();y=N*H;rt=y.rank();stats[rt]=stats.get(rt,0)+1
    rec=dict(slot=t,span_rank=U.nrows(),target_residual_rank=rt)
    if rt:
       i=next(i for i,v in enumerate(y.tolist())if any(v));rec['annihilator_row']=[[i,str(v)]for i,v in enumerate(N.tolist()[i])if v]
    out.append(rec)
 print('target residue census',stats,'unresolved',[u['slot']for u in out if not u['target_residual_rank']],time.perf_counter()-t0,flush=True)
 O=dict(source=J['source'],stats=stats,certificates=out,scope='For any values of the full 9A +3C controls before packet basis flip. For a selected deleted slot, span every coefficient of each other original dyad. A nonzero target residue rules out that deletion identically; zero is inconclusive. The common-A packet flip cannot be included as an unchanged dyad deletion on its two slots.')
 open('F463-ORLY74-A-LOCKED-UNIVERSAL-DELETION.json','w').write(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run()
