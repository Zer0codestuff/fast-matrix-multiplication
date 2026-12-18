from fmm_a39_mod3_small_circuits import *
def main():
  p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('stem',type=Path);a=p.parse_args()
  sh,T=data(a.input)
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     with Path(str(a.stem)+str(k)+'.txt').open('x') as q:
       print(len(T[0][i]),len(T[0][j]),len(T),file=q)
       for t in T:print(*pack(primitive(t[i])[0]),*pack(primitive(t[j])[0]),file=q)
if __name__=='__main__':main()
