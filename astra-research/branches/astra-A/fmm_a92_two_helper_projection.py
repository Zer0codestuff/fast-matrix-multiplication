"""One exact substitution for each survivor pair; allow the other helper in the base tensor."""
from fmm_a89_helper_substitution_audit import *
from fmm_a78_independent_audit import coordinates
import subprocess
def main():
  import sys
  src,pr,hyp,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());H=json.loads(hyp.read_bytes())
  ids=H['ids'];rows=[]
  for r in H['open_pairs']:
     for side in range(2):
       a,b=r['pair'][side],r['pair'][1-side]
       U,A=mk_compact(T,[*ids,b]);ds=list(map(len,U));V=[primitive(x) for x in T[a]]
       k,=r['remaining_modes'][side]
       # Distinct projective quotient lines are necessary; the exact anchor here uses
       # the compact base with the retained helper, then reduces all coordinates mod 3.
       assert any(Span(U[k]).rem(V[k][0]))
       J=[coordinates([tuple(map(int,u)) for u in U[z]],[V[z][0]])[0] for z in range(3) if z!=k]
       s=V[0][1]*V[1][1]*V[2][1];assert s.denominator==1
       txt=' '.join(map(str,[*ds,k,s.numerator%3]+[z%3 for M in A for row in M for z in row]+sum(J,[])))+'\n'
       E={**os.environ,"FMM_SHIFT_BUDGET":"11"}
       Y=subprocess.run(['./tmp/a85_helper'],input=txt,text=True,capture_output=True,check=True,env=E)
       *V,j=Y.stdout.splitlines();total,*counts,N=map(int,j.split()[1:])
       assert total==3**ds[k]==sum(counts)+N and len(V)==N
       e=dict(projected=a,retained=b,outside_axis=k,total=total,closures=counts,
              survivors=N,shifts=V,input_K=J,input_scalar_mod3=s.numerator%3)
       rows.append(e);print(a,b,counts,N,flush=True)
       if N==0:break
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,results=rows),q,indent=2);q.write('\n')
if __name__=='__main__':main()
