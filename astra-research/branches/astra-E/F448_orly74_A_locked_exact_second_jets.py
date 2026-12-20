"""Make the quadratic corrections preserve the A collision, then audit cubics."""
from flint import fmpq as Q,fmpq_mat as M
from F366_orly74_full_exact_tangent import load_sparse,show
from F40_cross_group_rank_substitution import cols,rows,ys
import F380_orly74_full_exact_cubic_lift as lift
import json,sys

def run():
 src='F440-ORLY74-A-COLLISION-locked-quad-restricted.json';J=json.load(open(src));T=json.load(open(J['exact_tangent']));S=json.load(open('F435-ORLY74-A-COLLISION-TANGENT-ALIGNMENT.json'));p0=T['modulus'];d=len(T['variables']);a=12;n=len(J['chart_basis']);m=len(J['quadratic_corrections']);assert n==15 and m==120
 X=M([load_sparse(T['tangent'][i],d)for i in T['gauge_extra_tangent_ids']]).transpose();math=M(a,d,[int(tuple(z)==(33,0,i))-int(tuple(z)==(49,0,i))for i in range(a)for z in T['variables']]);V=M([load_sparse(v,d)for v in J['quadratic_corrections']]).transpose();R=math*X;W=math*V;I=ys(R);C=cols(R,I);K=ys(C.transpose());assert len(I)==len(K)==5
 Z=-rows(C,K).inv()*rows(W,K);E=C*Z+W
 unresolved=[J['monomials'][i]for i in range(m)if any(cols(E,[i]).entries())]
 out=dict(source=J['source'],quadratic=src,monomials=m,successful=m-len(unresolved),unresolved=unresolved,correction_rank=(cols(X,I)*Z).rank());print(out,flush=True);open('F448-ORLY74-A-LOCKED-EXACT-SECOND-JETS.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
 if unresolved:return
 Y=V+cols(X,I)*Z;assert not any((math*Y).entries());J['quadratic_corrections']=[show(v)for v in Y.transpose().tolist()]
 src1='F448-ORLY74-A-LOCKED-EXACT-QUADRATIC-CORRECTIONS.json';open(src1,'w').write(json.dumps(J,separators=(',',':'))+'\n')
 s=lift.run.__code__;lift.run.__code__=s.replace(co_consts=tuple(x.replace('F380','F448') if isinstance(x,str)else x for x in s.co_consts));lift.run(src1,p0)
if __name__=='__main__':run()
