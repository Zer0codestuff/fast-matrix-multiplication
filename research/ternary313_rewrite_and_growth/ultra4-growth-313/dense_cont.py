"""Finite dense rational basis witness; does not certify optimum over the dense orbit."""
from dense_probe import *
from fractions import Fraction as Q
def start():
    T=local();p=json.loads((P/'dense_wells313.json').read_text())
    for m in p['moves']:act(T,*m)
    return T
def score(T):
    z=convertT(T);assert brent(z)==194481
    mass=Q(0);peak=0;E=[Q(0)]*63
    for u,v,w in zip(*z):
        a=sum(map(abs,u))*sum(map(abs,v));ws=[a*abs(c) for c in w];E=[x+y for x,y in zip(E,ws)];mass+=sum(ws);peak=max(peak,max(ws))
    return {'unrestricted_mean':qr(mass/63),'max_single_edge':qr(Q(peak)),'stationary_factor':qr(max(E)),'equations':194481}
def run():
    T=start();p=subprocess.run([str(P/'dense_cont'),'120'],input=inp(T),text=True,capture_output=True,check=True)
    moves=[list(map(int,l.split())) for l in p.stdout.splitlines()]
    for k,i,j,q in moves:act(T,k,i,j,Q(q,16))
    out={'parent':'dense_wells313.json','moves_denominator_16':moves,'result':score(T)}
    Path(sys.argv[1]).write_text(json.dumps(out,indent=2)+'\n');print('dense dyadic probe',len(moves),float(Q(*out['result']['unrestricted_mean'])))
if __name__=='__main__':
    if sys.argv[1]=='--verify':
        f=json.loads(Path(sys.argv[2]).read_text());q=start()
        for k,i,j,s in f['moves_denominator_16']:act(q,k,i,j,Q(s,16))
        assert score(q)==f['result'];print('exact dense dyadic control verified')
    else:run()
