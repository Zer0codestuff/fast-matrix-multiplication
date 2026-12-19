"""Rebuild the prefix fixture and independently replay all three auxiliary axes."""
import json, tempfile, subprocess, math
from pathlib import Path
from adaptive_three_online import build_input, D,P
s=4
for _ in range(59):s=(s*s-2)%P
assert s==0
count=sum(math.comb(286,i) for i in range(1,4));root_limit=62*math.comb(count,2)
assert root_limit<P-2
with tempfile.TemporaryDirectory() as td:
    dest=Path(td);u=dest/'witness';exe=dest/'verify'
    build_input(u)
    subprocess.run(['c++','-O3','-std=c++17',str(D/'triple_budget.cpp'),'-o',str(exe)],check=True)
    data=[]
    for axis in range(3):
        q=subprocess.run([str(exe),str(u),str(axis)],check=True,text=True,capture_output=True)
        assert q.stdout==(D/f'triple-axis{axis}.txt').read_text()
        assert q.stderr==(D/f'triple-axis{axis}-heavy.txt').read_text()
        tok=q.stdout.split();hist=list(map(int,tok[-8:]))
        assert max(i for i,v in enumerate(hist) if v)==4 and 'zero-hash 0' in q.stdout
        data.append(q.stdout.strip())
print(json.dumps(dict(prefix_candidate_support_count=count,adaptive_root_bound=root_limit,axis_checks=data),indent=2))
