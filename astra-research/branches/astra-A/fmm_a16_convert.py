"""Translate explicit integral factors to and from bit-packed GF(2) lists."""
from fmm_a01_extract import *
from fmm_a03_targeted_flips import render
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('--reverse',action='store_true');a=p.parse_args()
  if not a.reverse:
    shape,T=data(a.input)
    def bits(v):
       return sum(((f.numerator & 1)<<i) for i,f in enumerate(v) if f.denominator%2)
    assert all(f.denominator%2 for t in T for v in t for f in v)
    with a.out.open('x') as q:
       print(*shape,len(T),file=q)
       for t in T:print(*(bits(v) for v in t),file=q)
  else:
    L=a.input.read_text().splitlines();m,n,p,R=map(int,L[0].split())
    T=[[tuple(F((x>>i)&1) for i in range(d)) for d,x in zip((m*n,n*p,p*m),map(int,w.split()))] for w in L[1:]]
    assert len(T)==R;render((m,n,p),T,a.out)
if __name__=='__main__':main()
