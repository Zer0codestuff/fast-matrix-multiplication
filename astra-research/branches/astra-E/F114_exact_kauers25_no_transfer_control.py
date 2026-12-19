"""Independent exact no-transfer construction tying both physical F106/F111 witnesses."""
from pathlib import Path
from itertools import product
import json,sys
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F40_cross_group_rank_substitution import cols,rows,rankfactor,sha
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from F107_no_transfer_p7_r25_complete_AB import first_nonzero
from five_cut_transport import ROOT
p=Path(__file__).parent
J=json.loads((p/'F98-PUBLIC-CATALOG-DESIGNATED-RECEIVER-n12.json').read_text())['wins'][49];Q=(2,2,7);File=J['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T=[tuple(C(V.tolist())for V in U)for U in outer_read(Q,S0)];assert check_q(Q,T);W=[first_nonzero(z[0].entries())for z in T];G=J['group_tags'];r=3;Cut=[0,1,6];Z=[]
for A in G:
   assert all(T[i][0]/W[i]==T[A[0]][0]/W[A[0]]for i in A)
   x=fmpq_mat(2*r,2*r)
   for i in A:
      u=cols(T[i][1],Cut).entries();v=rows(T[i][2],Cut).entries();x+=fmpq_mat([[W[i]*a*b for b in v]for a in u]);
   L,R=rankfactor(x);assert L*R==x;Z.append(dict(group=A,high=sha(x),factorization=[sha(L),sha(R)],rank=x.rank()))
H=[z['rank'] for z in Z];assert H==J['move']['after']
C0=[]
for q,h,a,b,leafs,case in [(9,5,46,47,{32:(32612,'32x46x47_m32612_Q_F106-E50-physical.txt.gz'),46:(40205,'46x46x47_m40205_Q_odd_LITA_successive_defect_fill.txt.gz')},'F106'),(1,10,24,24,{13:(4214,'13x24x24_m4214_Q_F111-Orly-pinned.txt.gz'),24:(6476,'24x24x24_m6476_Q_even_F07-inner-LITA.txt.gz')},'F111')]:
  W0=[q+h if i in Cut else q for i in range(7)];L0=[];R=0
  for G0,z in zip(G,H,strict=True):
     n=q*len(G0)+h*z;c0=leafs[n];R+=c0[0];L0.append(dict(shape=[a,b,n],source=c0[1],rank=c0[0]))
  O=dict(shape=[2*a,2*b,sum(W0)],widths=[[a]*2,[b]*2,W0],high_cut=Cut,rank=R,leaves=L0,did_not_use_transfer=True);C0.append(O)
  j=next(p.glob('x'.join(map(str,O['shape']))+f'_m{R}_Q_{case}-exceptional-group-transfer-certificate.json'));U=json.loads(j.read_text());U['scope']='exact physical example of an exceptional channel move at a fixed stencil only. Its previous compared scoped catalog value is not a robust frontier: F114 attains the same bound without any cross-group move.';U['equally_good_no_transfer_control']='F114-KAUERS-R25-EXACT-NO-TRANSFER-TIE-CERTIFICATE.json';U['best_verified_no_transfer_same_outer_and_same_physical_leaf_palette']=R;j.write_text(json.dumps(U,indent=2)+'\n')
J0=dict(source=File,outer_Brent=784,exact_group_instructions=Z,after_rank_profile=H,controls=C0,scope='explicit exact hierarchical comparator; same already verified physical leaves. Every high contraction is independently factored within its own group only; changed wide slots from (0,1,5) to (0,1,6) gives an exact tie. No second 236 MB flat copy needed.');(p/'F114-KAUERS-R25-EXACT-NO-TRANSFER-TIE-CERTIFICATE.json').write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k!='exact_group_instructions'else len(v)for k,v in J0.items()},flush=True)
