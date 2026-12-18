"""Transfer successful simultaneous gauge choices by exact orbit labels."""
import json,sys
from C22_simultaneous_gauge import init,eliminate,materialize,labels,BASE

def run(n,maxtr=2):
    S,Z,live,rows,cols=init(n);P=[list(x[2]) for x in Z];A=labels(n//2);d=n//2;
    if maxtr>=1:P[1][3*n-1]=A['T',0,2,d,2]
    if maxtr>=2:P[1][n-1]=A['T',0,2,d,4]
    if maxtr>=3:P[1][2*n+6]=A['T',0,1,2,3]
    E=[eliminate(B,D,p) for B,D,p in [(x[0],x[1],p) for x,p in zip(Z,P)]];out=materialize(n,S,live,E,P,f'bootstrap-n{n}-k{maxtr}');
    (BASE/f'C-FMM-26-bootstrap-n{n}-k{maxtr}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='pivots'},flush=True)

if __name__=='__main__':
    for arg in sys.argv[2:]:run(int(arg),int(sys.argv[1]))
