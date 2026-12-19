"""Reconstruct the Boolean or signed witness and replay every exact row-lattice check."""
import argparse,json,math,tempfile,subprocess
from itertools import combinations
from pathlib import Path
from verify import D,states
def verify(name,suffix):
    spec=json.loads((D/name).read_text());hs=spec['checks'];n=len(states);p=len(hs)
    assert n==283 and p==24 and spec['first_universal_pair_checks']==11
    if 'boolean' in name:assert {x for a,b in hs for t in (a,b) for x in t}<={0,1}
    cols=[[sum(w[z]*a[z%7]*b[z//7] for z in range(63)) for a,b in hs] for w in states]
    first=[x[:11] for x in cols]+[[int(j==i) for j in range(11)] for i in range(11)]
    assert all(math.gcd(*v)==1 for v in first)
    for u,v in combinations(first,2):
        assert math.gcd(*(u[i]*v[j]-u[j]*v[i] for i,j in combinations(range(11),2)))==1
    counts=[]
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);fixture=tmp/'lattice.in';exe=tmp/'lattice'
        with fixture.open('w') as f:
            print(n,p,file=f)
            for w,c in zip(states,cols):print(*w,*c,file=f)
        subprocess.run(['c++','-O3','-std=c++17',str(D/'lattice_four.cpp'),'-o',str(exe)],check=True)
        for k in range(1,5):
            out=subprocess.run([str(exe),str(fixture),str(k)],text=True,capture_output=True,check=True)
            line=out.stdout.strip();expected=(D/f'universal-two-{suffix}lattice-{k}.txt').read_text().strip()
            assert line==expected,(line,expected)
            t=line.split();info={x:int(t[t.index(x)+1]) for x in ['subsets','deletion-sets','gcd-one','HNF','violations']}
            assert info['subsets']==math.comb(n,k) and info['deletion-sets']==math.comb(p,4-k)
            assert info['gcd-one']+info['HNF']==info['subsets']*info['deletion-sets'] and info['violations']==0
            counts.append(info)
    return dict(witness=name,first_prefix_pair_checks=math.comb(n+11,2),universal_cases=sum(i['subsets']*i['deletion-sets'] for i in counts),breakdown=counts,products={'clean':390,'worst':481})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--signed-control',action='store_true');v=a.parse_args()
    print(json.dumps(verify('universal-two-24.json','') if v.signed_control else verify('universal-two-boolean24.json','boolean-'),indent=2))
