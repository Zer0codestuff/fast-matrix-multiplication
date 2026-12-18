"""Inject two cancelling products into a known 2×2 tensor and obscure both via independent flips."""
from fmm_a01_extract import *
from fmm_a03_targeted_flips import flipped,render

def unit(i):return tuple(F(j==i) for j in range(4))
def main():
  p=argparse.ArgumentParser();p.add_argument('out',type=Path);a=p.parse_args()
  mats=(2,2,2)
  T=[(unit(2*i+j),unit(2*j+k),unit(2*k+i)) for i in range(2) for j in range(2) for k in range(2)]
  u,v,w=unit(0),unit(2),unit(3)
  T.extend([(u,v,w),(sc(u,-1),v,w)])
  T=flipped(T,0,0,8,F(2));T=flipped(T,0,8,0,F(3))
  T=flipped(T,1,2,9,F(-2));T=flipped(T,1,9,2,F(2))
  render(mats,T,a.out)
if __name__=='__main__':main()
