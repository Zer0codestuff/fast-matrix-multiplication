"""E06: exact orbit verifier, metadata derivation and adversarial checks."""
from fractions import Fraction
import gzip, json,subprocess,tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
SRC=HERE.parents[2]/'schemes'


def make_meta(A,out):
    groups=[G for G in A['paired_groups'] if len(G)>1]; d=A['block_half_size']
    lookup={i:(g,k) for g,G in enumerate(groups) for k,i in enumerate(G)}
    data=[f"FMMORB1 {' '.join(map(str,A['format']))} {len(groups)}"]
    for role in A['original_axes']:
        for a in role:
            if a<2*d and (a%d) in lookup:
                group,pos=lookup[a%d];data.append(f'{group} {pos} {a//d}')
            else:data.append('-1 0 0')
    out.write_text('\n'.join(data)+'\n')


def fork(src,dst,row):
    with gzip.open(src,'rt') as f:raw=f.read().splitlines()
    v=raw[row].split();w=Fraction(int(v[0]),int(v[1]))+1
    if not w:w+=1
    v[:2]=map(str,(w.numerator,w.denominator));raw[row]=' '.join(v)
    with gzip.open(dst,'wt') as f:f.write('\n'.join(raw)+'\n')


def invoke(*args):
    r=subprocess.run(tuple(map(str,args)),capture_output=True,text=True)
    if r.returncode:raise RuntimeError(r.stderr)
    return json.loads(r.stdout)


def negative_check(src,A,meta):
    with tempfile.TemporaryDirectory(dir=HERE,prefix='orbit-verify-negative-') as name:
        root=Path(name);results=[]
        for category,row in (('non-equivariant',next(j for j,s,w in A['reps'] if s>1)),
                               ('equivariant-but-wrong',next(j for j,s,w in A['reps'] if s==1))):
            path=root/f'{category}.txt.gz';fork(src,path,row)
            r=subprocess.run([HERE/'verify_orbit',path,meta],capture_output=True,text=True)
            msg='weighted symmetry confirmation failed' if category=='non-equivariant' else 'coefficient mismatch on representative orbit'
            assert r.returncode and msg in r.stderr
            results.append(dict(category=category,expected_rejection=msg,row=row))
        return results


if __name__=='__main__':
    R=json.loads((HERE/'orbit-canonical-archive.json').read_text())['archives'];rows=[];negative=None
    for data in R:
        local=HERE/data['archive'];A=json.loads(gzip.decompress(local.read_bytes()));F=SRC/data['file']
        meta=HERE/Path(data['file'].replace('.txt.gz','.labels.txt'))
        make_meta(A,meta)
        orbit=invoke(HERE/'verify_orbit',F,meta)
        full=invoke(HERE/'verify_full_wrapper',F)
        assert orbit['equations']==data['distinct_coefficient_orbits']
        assert orbit['all_equations']==full['equations']==data['raw_coefficient_equations']
        assert not orbit['mismatches'] and not full['mismatches']
        if negative is None:negative=negative_check(F,A,meta)
        rows.append(dict(file=data['file'],orbit=orbit,full=full))
    print(json.dumps({'verifications':rows,'negative_controls':negative},indent=2))
