"""Join independently checked matrix-space isomorphisms to completed exact quotient flags."""
from pathlib import Path
import argparse,json,collections,hashlib,math
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.load(open('FMM-A308-native313-packet19-complete-binary-dyad-quotient.json'));A=json.load(open(T['source']));P=T['packet'];Q=[basis([bits(A[k][i])for i in P])for k in 'uvw'];names=['FMM-A322-native313-packet19-plus305-substitution-classes.json','FMM-A328-packet19-directional-shifts-297-w5.json','FMM-A328-packet19-directional-shifts-302-w5.json']+[f'FMM-A335-packet19-triple-directional-shifts-{i}-w{w}.json'for i,w in [(297,'0x1000'),(300,'0x1000'),(302,'0x1020'),(300,'0x1020')]]
 cases=[json.load(open(f))for f in names];B0=[];pending=[];hist=collections.Counter();
 b0=Path('FMM-A317-packet19-complete-quotient-flags.log');assert b0.read_text().splitlines()[-1].startswith('DONE 1 1 1 ')
 for o in Z['orbits']:
    x,y=o['rep'];known=None
    if x==0 and y==0:known=b0
    else:
       possibilities=[Path(f'FMM-A331-packet19-shift-orbit-{x}-{y:03}.log'),Path(f'FMM-A334-packet19-shift-orbit-{x}-{y:03}-fast.log'),Path(f'FMM-A338-packet19-shift-orbit-{x}-{y:03}-fast.log'),Path(f'FMM-A351-packet19-shift-orbit-{x}-{y:03}-fast.log')]
       for f in possibilities:
          if not f.exists():continue
          S=f.read_text().splitlines()
          if not S or not S[-1].startswith('DONE 1 1 1 ') or any(l.startswith('WIN ')for l in S):continue
          known=f;break
       if known:
          f=Path(f'FMM-A331-packet19-shift-orbit-{x}-{y:03}-input.txt');S=list(map(int,f.read_text().split()));assert S[:4]==[7,8,14,0];assert S[4:]==[int(q,16)for q in cases[x]['classes'][y]['compact_image_rows']]
    if known is None:pending.append(o['rep']);continue
    B0.append(dict(rep=o['rep'],orbit=o['orbit'],log=str(known),sha256=hashlib.sha256(known.read_bytes()).hexdigest()));
    for i,c in o['orbit']:hist[i]+=1
 if pending:
    print(dict(pending=pending,completed=len(B0),covered=dict(hist)));return
 assert len(B0)==31 and sum(hist.values())==896 and all(hist[i]==128 for i in range(7))
 def xor(V):
    x=0
    for v in V:x^=v
    return x
 C0=[]
 for W,sk in [([305],0),([297,302],2),([297,300,310],4),([300,302,310],6)]:
    assert len(basis([red(Q[0],bits(A['u'][j]))for j in W]))==len(W)
    factors=[bits(A['w'][j])for j in W];
    if len(W)>1:
       survivor=300 if len(W)==3 else 302;t=W.index(survivor);V=[red(Q[2],factors[j])for j in range(len(W))if t!=j];assert len(basis(V))==len(W)-1
       delta=xor(factors);assert red(Q[2],delta)==0;
       assert int(cases[sk]['helper_w'],16)==bits([(delta>>j)&1 for j in T['raw_pivots'][2]])
    C0.append(dict(helpers=W,local_rank_F2_and_Z=19+len(W),shift_family=sk))
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),complete_flags=B0,verified_perturbations=sum(hist.values()),perturbation_rank_lower_F2=19,helper_conclusions=C0,proof='For each case, project the first mode preserving the old span and killing one decomposition term per independent outside helper first factor. For multiple helpers then project the third mode killing all helpers except the marked survivor, whose third factor becomes the old-span sum of the helper third factors. The image is one certified directional perturbation with binary rank >=19. The projection removed as many terms as helpers, giving the original enlarged tensor rank >=19+#helpers. The displayed original decompositions give equal upper bounds. Integer bounds follow by reduction modulo 2. Does not close the genuinely joint triple 297,302,305 or the eight genuinely joint quadruples.'),q,indent=2);q.write('\n')
 print(dict(completed=len(B0),determined_shifts=sum(hist.values()),helper_conclusions=C0),flush=True)
if __name__=='__main__':main()
