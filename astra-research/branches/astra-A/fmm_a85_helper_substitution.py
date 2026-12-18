"""Enumerate substitutions in the lone outside axis for exceptional helpers."""
from fmm_a78_independent_audit import *
def main():
  import sys
  src,pr,hp,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());H=json.loads(hp.read_bytes())
  ids=next(v['ids'] for v in P['optimal_relaxed_partition'] if v['dirty_size']==10)
  U,A=mk_compact(T,ids);ds=list(map(len,U));rows=[]
  for e in H['remaining_nonzero_helpers']:
     i=e['id'];k,=e['outside_modes'];V=[primitive(x) for x in T[i]]
     K=[coordinates([tuple(map(int,u)) for u in U[z]],[V[z][0]])[0] for z in range(3) if z!=k]
     λ=V[0][1]*V[1][1]*V[2][1];assert λ.denominator==1
     txt=' '.join(map(str,[*ds,k,λ.numerator%3]+[z%3 for M in A for r in M for z in r]+sum(K,[])))+'\n'
     Y=subprocess.run(['./tmp/a85_helper'],input=txt,text=True,capture_output=True,check=True)
     *V,j=Y.stdout.splitlines();total,*counts,N=map(int,j.split()[1:])
     assert total==3**ds[k]==sum(counts)+N and len(V)==N
     r=dict(helper=i,outside_axis=k,total=total,first_closing_mode_counts=counts,survivors=N,shifts=V,
            input_K=K,input_scalar_mod3=λ.numerator%3)
     rows.append(r);print(i,counts,N,flush=True)
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,results=rows),q,indent=2);q.write('\n')
if __name__=='__main__':main()
