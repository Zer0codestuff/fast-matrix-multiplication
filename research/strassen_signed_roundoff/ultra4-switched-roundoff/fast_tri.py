from block import *
import subprocess
def main():
    dep=int(sys.argv[1]);masks=[int(x)for x in sys.argv[2:]if not x.startswith('--')]or[11,13,19,21]
    out={}
    for m in masks:
        T=makeblock(dep,m)
        inp='\n'.join(emit(T))+'\n'
        s=subprocess.run([str(P/'fast_tri')],input=inp,text=True,capture_output=True,check=True)
        a=[list(map(int,l.split()))for l in s.stdout.splitlines()]
        z=[Q(b,c)*Q(d,e)for b,c,d,e,_ in a];k=z.index(max(z));h=max(p[-1]for p in a)
        print(dep,m,float(max(z))**(.5/dep),math.sqrt(float(max(z))),k,h,flush=True)
        out[str(m)]={'per_output':a,'max_gram_sq':Qlist(max(z)),'max_standard':h}
    f=P/f'depth{dep}_{len(masks)}.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==out
    else:f.write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
