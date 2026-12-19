"""Exact two-level multiplicative-growth certificates. No floating-point arithmetic."""
from replay import *
import sys
def loadcert(file):
    d=json.loads(file.read_text())
    T=original(d['rank']);T=reflect(T) if d.get('reflected') else T
    assert h(T)==d['start_digest']
    for m in d['moves']:act(T,m)
    assert h(T)==d['end_digest'] and metrics(T)==d['final']
    assert brent(T)==d['equations']
    return T
def data(O,I):
    E=metrics(I)['growth']['map']
    L=[[sum(map(abs,u))*sum(map(abs,v))*abs(a) for a in w] for u,v,w in zip(*O)]
    return E,L
def measure(E,L,s):
    G=[[0]*63 for _ in range(63)]
    for v,shift in zip(L,s,strict=True):
        assert 0<=shift<63
        row=[E[((j//7+shift//7)%9)*7+(j%7+shift%7)%7] for j in range(63)]
        for k,t in enumerate(v):
            if t:
                for j,q in enumerate(row):G[k][j]+=q*t
    mx=max(map(max,G));sums=[sum(c) for c in G]
    return {'growth_two_levels':mx,'stationary_orientation_no_mix':max(E)*max(map(sum,zip(*L))),'lower_bound_all_inner_output_permutations':(max(sums)+62)//63,'outer_row_maxima':list(map(max,G)),'growth_table_digest':sha256(json.dumps(G,separators=(',',':')).encode()).hexdigest()}
def main():
    if len(sys.argv)==3 and sys.argv[1]=='--verify':
        t=json.loads(Path(sys.argv[2]).read_text())
        E,L=data(loadcert(P/t['outer']),loadcert(P/t['inner']));assert measure(E,L,t['shifts'])==t['metrics']
        print('verified two-level table',t['metrics']['growth_two_levels']);return
    oo,ii,ff=map(Path,sys.argv[1:4]);seed=int(sys.argv[4]) if len(sys.argv)>4 else 23
    sweeps=int(sys.argv[5]) if len(sys.argv)>5 else 25
    E,L=data(loadcert(oo),loadcert(ii))
    inp=' '.join(map(str,[len(L),*E,*[j for row in L for j in row]]))+'\n'
    c=subprocess.run([str(P/'mix'),str(seed),str(sweeps)],input=inp,text=True,capture_output=True,check=True)
    (v,lb),s=[list(map(int,row.split())) for row in c.stdout.splitlines()]
    result=measure(E,L,s);assert result['growth_two_levels']==v and result['lower_bound_all_inner_output_permutations']==lb
    ff.write_text(json.dumps({'outer':oo.name,'inner':ii.name,'seed':seed,'sweeps':sweeps,'shifts':s,'metrics':result},indent=2)+'\n')
    print(oo.name,ii.name,v,lb)
if __name__=='__main__':main()
