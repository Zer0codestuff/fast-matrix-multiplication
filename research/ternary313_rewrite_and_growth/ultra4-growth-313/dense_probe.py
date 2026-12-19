"""One-sided scope test, fixed factors and dense unimodular shears only (no flips)."""
from wells import *
from replay import inp
import subprocess
def act(T,k,i,j,s):
    p,x=(k+2)%3,(k+1)%3
    for A,B in zip(T[k],T[p]):
        for h in range(DIMS[x]):A[DIMS[x]*i+h]+=s*A[DIMS[x]*j+h]
        for h in range(DIMS[p]):B[DIMS[k]*h+j]-=s*B[DIMS[k]*h+i]
def compute(moves):
    t=local()
    for k,i,j,s in moves:act(t,k,i,j,s)
    assert brent(convertT(t))==194481
    C=forms(t);x=real_run(C);v=verify(t,C,x)
    lo=Q(*v['certified_mass_lower'])/(9*63);hi=Q(*v['witness_mass_upper'])/(9*63)
    return dict(moves=moves,raw_mass_scaled9=sum(C.values()),gauges=[qr(a) for a in x],diagonal_orbit_after_shears=v,mean_interval_outward_1e_5=[lo*100000//1,-((-hi)*100000//1)])
def run():
    T=local();c=subprocess.run([str(P/'dense_probe')],input=inp(T),text=True,capture_output=True,check=True)
    moves=[list(map(int,l.split()))[:4] for l in c.stdout.splitlines()]
    result=compute(moves);Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n');print(result['mean_interval_outward_1e_5'],len(moves))
if __name__=='__main__':
    if sys.argv[1]=='--verify':
        f=json.loads(Path(sys.argv[2]).read_text());q=local()
        for m in f['moves']:act(q,*m)
        assert brent(convertT(q))==194481 and verify(q,forms(q),[Q(*x) for x in f['gauges']])==f['diagonal_orbit_after_shears']
        print('verified finite dense-basis scope probe')
    else:run()
