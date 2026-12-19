from pathlib import Path
import argparse,json,subprocess
from fmm_a510_collapsed_rank55_macro_lifting_gap import read_mpl,primitive
from fmm_a522_one_sided_color_split_optimization import group

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();T=read_mpl(a.source);G,N=group(T);assert len(G)==55 and all(n==1 for n in N.values());L=[]
 for m in (0,1):
  f=a.out.with_name(a.out.stem+f'-axis{m}.txt');
  with f.open('x')as fp:
   print(len(T),file=fp);
   for u,v,w in T:print(*(z%3 for z in primitive(w if m==0 else u)),file=fp)
  with f.open()as fp:r=subprocess.run(['tmp/fmm_a525_rankone_plane_split_prime3'],stdin=fp,capture_output=True,text=True,timeout=125,check=True);
  L0=r.stdout.splitlines();count,minw,n=map(int,L0[0].split()[1:]);Q=[tuple(map(int,z.split()[1:]))for z in L0[1:]if z.startswith('MIN ')];assert len(Q)==n;print('axis',m,'count',count,'min',minw,'4-site lower',4*minw,flush=True);L.append(dict(axis=m,planes=count,minweight=minw,minweight_planes=Q,hist=[tuple(map(int,z.split()[1:]))for z in L0[1:]if z.startswith('W ')],all_q_colour_split_lower=4*minw));
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),results=L,scope='For distinct output lines of exact rational rank55 recipe, each grouped matrix H has rank1. Splitting one private axis into four inner planes costs one term per nonzero restriction of H. Any rational E saturates to dimension2 at 3; projective incidence contraction can only lose, never add signs support rank. Therefore 4 times the minimal F3 plane weight bounds all rational one-sided splitting, even when separate rational planes reduce with overlaps. Explicitly not a lower bound for arbitrary rank algorithms.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
