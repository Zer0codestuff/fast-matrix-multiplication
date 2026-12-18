"""Pack mod-3 circuits and an independent 8-row finite-field compression for DFS."""
from fmm_a40_sylvester_tight import *
def main():
  ap=argparse.ArgumentParser()
  ap.add_argument('input',type=Path);ap.add_argument('circuits',type=Path);ap.add_argument('out',type=Path)
  ap.add_argument('--planes',type=Path,action='append');ap.add_argument('--size',type=int,default=6)
  a=ap.parse_args();sh,T=data(a.input)
  rr=json.loads(a.circuits.read_bytes())
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     Y=[primitive(u[i])[0] for u in T];Z=[primitive(u[j])[0] for u in T]
     B,C=compressed(Y,P,983),compressed(Z,P,5984)
     S={tuple(t['ids']) for t in rr['results'][k]['circuits']}
     if a.planes:
        for pp in a.planes:
           q=json.loads(Path(str(pp)+str(k)+'.json').read_bytes())
           assert q['complete'];S.update(map(tuple,q['supports']))
     with Path(str(a.out)+str(k)+'.txt').open('x') as q:
        print(P,len(T),len(S),a.size,file=q)
        for t in B+C:print(*t,file=q)
        for t in sorted(S,key=lambda z:(len(z),z)):print(len(t),*t,file=q)
if __name__=='__main__':main()
