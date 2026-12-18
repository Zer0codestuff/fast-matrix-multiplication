"""E07 replay/negative tests for the standalone orbit-sum checker."""
from fractions import Fraction
import gzip, json,subprocess,tempfile
from pathlib import Path
from run_orbit_verify import make_meta, invoke, HERE


def emit(archive,root):
    p=root/'representatives.txt.gz';q=root/'labels.txt';r=root/'sizes.txt'
    make_meta(archive,q)
    m,n,k=archive['format']
    reps=archive['reps']
    with gzip.open(p,'wt') as f:
        f.write(f'FMMQ1 {m} {n} {k} {len(reps)}\n')
        for i,j,term in reps:
            fs,num,den=term
            z=[num,den]
            for shape in fs:
                z.append(len(shape))
                for pos,value in shape:z.extend((pos,value))
            f.write(' '.join(map(str,z))+'\n')
    r.write_text('FMMOS1 '+str(len(reps))+'\n'+'\n'.join(str(j) for i,j,t in reps)+'\n')
    return p,q,r


def bad_check(A,folder):
    rows=[]
    sub=folder/'wrong-size';sub.mkdir();v=list(A['reps']);a,b,c=v[-1];v[-1]=[a,b+1,c]
    for tag,a,expected in [('wrong-size',dict(A,reps=v),'incorrect orbit size')]:
        p,q,r=emit(a,sub);z=subprocess.run([HERE/'verify_orbit_sums',p,q,r],capture_output=True,text=True)
        assert z.returncode and expected in z.stderr;rows.append((tag,expected))
    sub=folder/'wrong-weight';sub.mkdir();v=list(A['reps']);a,b,c=v[0];f,x,y=c;u=Fraction(x,y)+1
    if not u:u+=1
    v[0]=[a,b,[f,u.numerator,u.denominator]]
    p,q,r=emit(dict(A,reps=v),sub);z=subprocess.run([HERE/'verify_orbit_sums',p,q,r],capture_output=True,text=True)
    assert z.returncode and 'coefficient-orbit sum mismatch' in z.stderr
    rows.append(('wrong-weight','coefficient-orbit sum mismatch'))
    return rows


if __name__=='__main__':
    archives=json.loads((HERE/'orbit-canonical-archive.json').read_text())['archives'];out=[];negative=None
    with tempfile.TemporaryDirectory(dir=HERE,prefix='orbit-sum-verification-') as name:
        root=Path(name)
        for i,data in enumerate(archives):
            A=json.loads(gzip.decompress((HERE/data['archive']).read_bytes()))
            folder=root/f'model-{i}';folder.mkdir()
            p,q,r=emit(A,folder)
            result=invoke(HERE/'verify_orbit_sums',p,q,r)
            assert result['expanded_rank']==data['rank'] and result['all_equations']==data['raw_coefficient_equations']
            assert result['term_representatives']==data['representatives']
            assert result['coefficient_orbits_touched']<=data['distinct_coefficient_orbits']
            out.append(dict(file=data['file'],certificate=result))
            if i==0:negative=bad_check(A,folder)
    print(json.dumps({'orbit_sum_checks':out,'negative_controls':negative},indent=2))
