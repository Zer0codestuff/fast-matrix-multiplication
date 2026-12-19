from replay import *
import sys
def get(d):
    t=original(d['rank'])
    if d.get('reflected'):t=reflect(t)
    for m in d['moves']:act(t,m)
    assert h(t)==d['end_digest'];return t
if __name__=='__main__':
    f=Path(sys.argv[1]);o=Path(sys.argv[2]);seed=int(sys.argv[3]);its=int(sys.argv[4])
    d=json.loads(f.read_text());t=get(d)
    s=subprocess.run([str(P/'basin'),str(seed),str(its)],input=inp(t),text=True,capture_output=True,check=True)
    lines=s.stdout.splitlines();val=int(lines[0]);moves=[list(map(int,l.split())) for l in lines[1:]]
    for m in moves:act(t,m)
    M=metrics(t);assert M['growth']['sum']==val and M['max_coefficient']==1
    d['moves'].extend(moves);d.update(end_digest=h(t),final=M,equations=brent(t),anneal_parent=f.name,anneal_seed=seed,anneal_steps=its)
    o.write_text(json.dumps(d,separators=(',',':'))+'\n');print(f,len(moves),val)
