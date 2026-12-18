"""Supply exact chart to independent packed-ternary C++ projective rank census."""
from fmm_a76_quotient_rank_metric import *
import subprocess

def coordinates(E,Y):
    H=Span();k=len(E)
    for i,w in enumerate(E):assert H.add([*w,*(int(i==j) for j in range(k))])
    C=[]
    for w in Y:
        v=H.rem([*w,*([0]*k)])
        assert not any(v[:-k])
        C.append([(-a)%3 for a in v[-k:]])
    assert all(all((a-sum(b*c for b,c in zip(x,y)))%3==0 for a,y in zip(w,zip(*E))) for w,x in zip(Y,C))
    return C

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atom',type=int,required=True)
  p.add_argument('--mode-caps',nargs='+',required=True)
  p.add_argument('--compare',type=Path)
  p.add_argument('--contractions',action='store_true')
  p.add_argument('--helper',nargs='*',type=int,default=[])
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());B=next(x for x in D['optimal_relaxed_partition'] if x['dirty_size']==a.atom)
  ids=[*B['ids'],*a.helper];Y,A=mk_compact(T,ids);rows=[]
  R=json.loads(a.compare.read_bytes())['results'] if a.compare else None
  for s in a.mode_caps:
      k,cap=map(int,s.split(':'))
      E=chart(T,Y,ids,k);S=rot(A,k);d,n=len(S[0]),len(S[0][0]);
      W=[sum(M,[]) for M in S]
      if a.contractions:E=list(Span(W).B.values())
      C=coordinates(E,W)
      def row(x):return ' '.join(str(a%3) for a in x)+'\n'
      txt=f'{d} {n} {len(E)} {cap} {len(C)}\n'+''.join(map(row,E+C))
      P=subprocess.run(['./tmp/a78_ternary'],input=txt,text=True,capture_output=True,check=True)
      *K,end=P.stdout.splitlines();Z=[list(map(int,line.split())) for line in K]
      other=int(end.split()[1]);assert sum(x[1] for x in Z)+other==(3**len(E)-1)//2
      if R:
         expect=next(x for x in R if x['mode']==k)['metric'][:cap]
         assert Z==[[v['rank'],v['exact_rank_count'],v['rank_le_span'],v['tensor_deficit']] for v in expect]
      t=next((x[0]-1 for x in Z if x[3]==0),cap);r=rankp(C,3)
      rows.append(dict(mode=k,full_contraction_rank=r,lines_above_cap=other,metric=Z,
          necessary_n_outside=t+Z[0][3],rank_lower_bound=r+t,extension_dimension_lower_bound=t,
          packed_audit_matches=bool(R)))
      print(a.atom,rows[-1],flush=True)
  with a.output.open('x') as q:json.dump(dict(format=sh,ids=ids,atom=a.atom,contractions_only=a.contractions,results=rows),q,indent=2);q.write('\n')
if __name__=='__main__':main()
