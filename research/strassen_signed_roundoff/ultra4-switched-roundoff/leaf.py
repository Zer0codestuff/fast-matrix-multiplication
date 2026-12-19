"""Finite two-level exact perturbation magnitudes, both switch and control."""
from scout import *
import subprocess
def emit(T):
    U,V,W=T
    for g in range(16):
        ix=[i for i in range(len(W))if W[i][g]];assert ix
        s=[len(U[0]),len(ix)]
        for t in (U,V):
            for i in ix:
                a=[(k,c)for k,c in enumerate(t[i])if c];s.append(len(a));s.extend(u for p in a for u in p)
        yield ' '.join(map(str,s))
def main():
    picks=range(128) if '--all' in sys.argv else [0,11,13,19,21,106,108,114,116]
    inp='\n'.join(l for h in picks for l in emit(bind(h)))+'\n'
    s=subprocess.run([str(P/'leaf')],input=inp,text=True,capture_output=True,check=True)
    data=[list(map(int,l.split()))for l in s.stdout.splitlines()]
    result={str(h):data[16*i:16*(i+1)]for i,h in enumerate(picks)}
    
    if '--all' in sys.argv:
        m=min(max(r[0]for r in v)for v in result.values()); print('Min exact two-level peak:',m,'masks:',[h for h,v in result.items()if max(r[0]for r in v)==m])
    else:
        for h,v in result.items():print(h,max(r[0]for r in v),[r[0]for r in v])
    f=P/('leaf-all.json' if '--all' in sys.argv else 'leaf.json')
    if '--verify' in sys.argv:assert json.loads(f.read_text())==result
    else:f.write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
