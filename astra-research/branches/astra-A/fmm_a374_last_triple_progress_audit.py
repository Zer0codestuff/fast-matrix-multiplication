"""Reconcile completed exact double-shift orbit runs and remaining shared perturbations."""
from pathlib import Path
import argparse,json,collections,hashlib

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=Z['representatives'];S=[{q['u']*128+q['v']:q for q in json.load(open(f'FMM-A356-packet19-last-triple-two-shift-profile-{j}.json'))['classes']}for j in (297,302)];H={};files={};bad=[]
 for pat in ('FMM-A359-last-triple-double-shift-?-?????.log','FMM-A366-last-triple-orbit-?-?????.log','FMM-A369-last-triple-orbit-?-?????.log','FMM-A371-last-triple-orbit-?-?????.log','FMM-A376-last-triple-orbit-?-?????.log','FMM-A401-last-triple-orbit-?-?????.log'):
    for f in Path('.').glob(pat):
       v=f.read_text().splitlines();
       if not v:continue
       ax,r=map(int,f.stem.split('-')[-2:]);g=f.with_name(f.stem+'-input.txt')
       if not g.exists():g=Path('FMM-A369-'+f.stem.removeprefix('FMM-A371-')+'-input.txt')
       assert g.exists();x=list(map(int,g.read_text().split()));assert x[:4]==[7,8,14,0] and x[4:]==[int(s,16)for s in S[ax][r]['image_rows']]
       if any(w.startswith('WIN ')for w in v):bad.append(str(f))
       elif v[-1].startswith('DONE 1 1 1 '):H[ax,r]=str(f);files[str(f)]=hashlib.sha256(f.read_bytes()).hexdigest()
 D={};treated=[];by=collections.Counter();profile=collections.Counter()
 for q in T:
    proofs={(a,b):H[a,b]for a,b in q['orbit']if (a,b)in H};
    if proofs:treated.append(dict(rep=q['rep'],orbit=q['orbit'],proven=[dict(case=p,log=f) for p,f in sorted(proofs.items())]));
    for dir0,b in q['orbit']:
       if proofs:by[dir0]+=1;profile[q['zero_span_rank']]+=1
       else:D.setdefault((dir0,b%128),[]).append((dir0,b));
 potential=[z for z in range(1,128)if (0,z)in D and (1,z)in D];fully=not potential
 S0=dict(checked_orbits=len(treated),total_orbits=len(T),certified_images=sum(by.values()),total_images=Z['cases'],covered_by_direction=dict(by),covered_by_zero_span=dict(profile),still_possible_shared_nonzero_vectors=len(potential),candidate_wins=bad)
 print(S0,flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),summary=S0,treated=treated,log_hashes=files,remaining_shared_vectors=potential,final_triple_locally_ruled_out=fully,scope='Every completion log matched to its actual compact tensor input and accepted only with DONE 1 1 1. The triple reduces to two rank<=18 directional tensors sharing the same nonzero old-U coefficient z. If no shared z survives, the triple is exactly additive, but no global lower bound follows.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
