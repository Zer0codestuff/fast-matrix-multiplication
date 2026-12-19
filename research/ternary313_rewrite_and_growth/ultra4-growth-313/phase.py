"""Reproducible finite-state all-depth growth certificates."""
from mix import *
def verify(E,L,shift):
    assert len(shift)==len(L) and all(0<=s<63 for s in shift)
    # Node state s, output digit x: weight for rank r is L[r,x+s].
    # Rank r transitions to s+h[r]. Sum over predecessor states for a fixed destination t:
    # sum_r L[r,x+t-h[r]], a translate of the vector col below.
    def add(x,y,z=1):return ((x//7+z*(y//7))%9)*7+(x%7+z*(y%7))%7
    col=[sum(v[add(x,s,-1)] for v,s in zip(L,shift)) for x in range(63)]
    # Independently build all 63 exact transfer matrices to check the closed form.
    # Also compute depth two from the regular transfer product for unshifted root.
    twomax=0; maxcol=0
    for x in range(63):
        T=[[0]*63 for _ in range(63)]
        for s in range(63):
            for r,h in enumerate(shift):T[s][add(s,h)]+=L[r][add(x,s)]
        sums=list(map(sum,zip(*T)))
        assert sums==[col[add(x,t)] for t in range(63)]
        assert list(map(sum,T))==[E[add(x,s)] for s in range(63)]
        maxcol=max(maxcol,max(sums))
        for y in range(63):twomax=max(twomax,sum(c*E[add(y,t)] for t,c in enumerate(T[0])))
    peak=max(max(row) for row in L);total=sum(E);assert total==sum(col)
    return dict(column_sums=col,max_column_sum=maxcol,mean_numerator=total,mean_denominator=63,max_single_edge=peak,stationary_factor=max(E),two_level_same_phase_rule=twomax,states=63)
def main():
    if len(sys.argv)==3 and sys.argv[1]=='--verify':
        f=Path(sys.argv[2]);z=json.loads(f.read_text());T=loadcert(P/z['base']);E,L=data(T,T)
        assert verify(E,L,z['shifts'])==z['metrics'];print('phase certificate verified',z['metrics']['max_column_sum']);return
    f,o=map(Path,sys.argv[1:3]);seed=int(sys.argv[3]) if len(sys.argv)>3 else 73
    T=loadcert(f);E,L=data(T,T);inp=' '.join(map(str,[len(L),*[q for row in L for q in row]]))+'\n'
    c=subprocess.run([str(P/'phase'),str(seed),'100000'],input=inp,text=True,capture_output=True,check=True)
    (b,tot,peak),h=[list(map(int,l.split())) for l in c.stdout.splitlines()]
    result=verify(E,L,h);assert [b,tot,peak]==[result[k] for k in ('max_column_sum','mean_numerator','max_single_edge')]
    o.write_text(json.dumps({'base':f.name,'seed':seed,'shifts':h,'metrics':result},indent=2)+'\n');print(result)
if __name__=='__main__':main()
