"""Deform each quadratic linear branch using the exact certified second jets."""
from flint import fmpq as Q,fmpq_mat as M
from F366_orly74_full_exact_tangent import load_sparse,show
from F40_cross_group_rank_substitution import cols,null
from itertools import combinations_with_replacement
import gzip,json,sys
from pathlib import Path
import F380_orly74_full_exact_cubic_lift as lift

def run(branch):
 J=json.load(gzip.open('F434-ORLY74-A-COLLISION-EXACT-QUADRATIC.json.gz','rt'));V=json.load(open(J['quadratic']));A=json.load(open(V['exact_tangent']));S=json.load(open('F435-ORLY74-A-COLLISION-TANGENT-ALIGNMENT.json'));d=len(A['variables']);C=V['chart_basis'];v0=len(C);assert v0==20
 if branch=='main':N=M(v0,18,[int(i==j+2)for i in range(v0)for j in range(18)])
 else:N=null(M([list(map(Q,v))for v in S['split_matrix']]))
 X=M([load_sparse(v,d)for v in C]).transpose()*N
 mons=list(combinations_with_replacement(range(N.ncols()),2));basis2=M([load_sparse(v,d)for v in J['quadratic_corrections']]).transpose()
 T=M([[(N[i,k]*N[j,l]+(N[i,l]*N[j,k]if k!=l else 0))for k,l in mons]for i,j in V['monomials']]);Y=basis2*T
 D=dict(source=J['source'],exact_tangent=V['exact_tangent'],exact_all_quadratics_lifted=len(mons),chart_basis=[show(v)for v in X.transpose().tolist()],monomials=mons,quadratic_corrections=[show(v)for v in Y.transpose().tolist()])
 out=f'F440-ORLY74-A-COLLISION-{branch}-quad-restricted.json';Path(out).write_text(json.dumps(D,separators=(',',':'))+'\n')
 s=lift.run.__code__;lift.run.__code__=s.replace(co_consts=tuple(x.replace('F380',f'F440-{branch}') if isinstance(x,str)else x for x in s.co_consts));lift.run(out,V['prime'])
if __name__=='__main__':run(sys.argv[1])
