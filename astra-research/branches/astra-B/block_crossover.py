"""Scalar-operation crossover with classical b×b leaves; not a runtime benchmark."""
from pathlib import Path
import sys,json
from scheme_source import by_file

def threshold(m,n,p,r,c):
 save=m*n*p-r;assert save>0
 gap=c-m*p*(n-1)
 b=max(1,(gap+save)//(2*save)+1)
 def margin(x):return save*(2*x-1)-gap
 assert margin(b)>0 and (b==1 or margin(b-1)<=0)
 return dict(block_size=b,save_at_first_size=b*b*margin(b),square_block_products_saved=save)
if __name__=='__main__':
 for fname in sys.argv[1:]:
    p=Path(fname);d=json.loads(p.read_text());m,n,c=d['format'];r=d['rank'];sh=f'{m}x{n}x{c}'
    alias=by_file(d['source'])[2];cse=json.loads(Path(f'CSE-{alias}-summary.json').read_text());al=d['best_linear_mix'];signed=cse['results']['1']['total_linear']
    print(dict(shape=sh,circuit=p.name,new=threshold(m,n,c,r,al),signed_pair=threshold(m,n,c,r,signed)))
