"""Ordinary fixed-point comparison under every matched no-transfer literal cutoff, not just positive moves."""
from collections import Counter
from pathlib import Path
import subprocess,sys,json,time
p=Path(__file__).parent;D=p.parent/'astra-D'
def run(cap):
 J=json.loads((p/'F112-PUBLIC-TRANSFER-PROFILE-DOMINANCE-n12.json').read_text());L=json.loads((p/'F112-ALL-LITERAL-NO-TRANSFER-ATLAS-n12.json').read_text())['controls'];C0=json.loads((p/'F118-EXACT-ONE-SIDED-SHEAR-ORBIT-CLASSIFICATION-n116.json').read_text());known={(z['fixture'],z['method']):z['exact_equivalent']for z in C0['fixtures'] if z['exact_equivalent']};S=[z['translated']for z in J['survivors'] if (z['original_fixture'],z['method']) not in known];base_literal=len(L)
 for z in J['all']:
    k=(z['original_fixture'],z['method'])
    if k not in known:continue
    V=z['translated'];L.append(dict(source=V['source'],shape=V['shape'],cut=V['cut'],group_sizes=list(map(len,V.get('group_tags')or V['groups'])),ranks=V['move']['after'],exact_G=known[k]))
 # Exact no-transfer sample from proved rational paired singleton atlas (all listed group ranks).
 for h in (0,2):
    K1=json.loads((p/f'F123-R45-EXACT-SINGLETON-ATLAS-orientation{h}.json').read_text())
    for U in K1['cases']:
       for z in U['certified_rank_vectors']:
          L.append(dict(source=K1['source'],shape=K1['shape'],cut=list(range(U['r'])),group_sizes=K1['group_sizes'],ranks=z['ranks'],exact_G=z['G'],from_atlas=h))
 Q0=json.loads((p/'F141-R45-POST-NONGAUGE-TRANSFER-SEARCH-k4.json').read_text())['results'];Q1=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results']
 new={}
 for e in Q0:
    V=next(z['source']for z in Q1 if z['actual_shape']==e['shape'])
    if not e['moves']:continue
    V=dict(V,move=dict(V['move'],after=e['ranks']),full_exact_transport=e);S.append(V)
 Z0=json.loads((p/'F144-R45-NEUTRAL-BEAM-start0-w48-d10.json').read_text());V0=Q1[0]['source'];V0=dict(V0,move=dict(V0['move'],after=Z0['ranks']),full_exact_transport=Z0);S.append(V0)
 K0=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)];P=dict(zip(K0,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));A={k:v for k,v in P.items()if k[-1]<=cap};
 for U in json.loads((p/'F48-TRANSFERRED-RANK-PROFILE-PORTFOLIO-cap96.json').read_text())['results']:
    h=tuple(U['shape']);A[h]=min(A[h],U['rank']);
 for s,n in [((46,57,86),97114),((46,57,84),96023),((46,82,92),140713),((49,84,96),153610),((32,57,64),52500),((32,48,58),41260),((12,67,68),27393),((12,72,74),31291)]:
    if s[-1]<=cap:A[s]=min(A[s],n)
 def extension(A):
    z=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items());J=subprocess.check_output([D/'audit_E_close.run',str(cap),'pad','allranks'],input=z,text=True);return {tuple(t[:3]):t[3]for t in json.loads(J)}
 def canon(x):return tuple(sorted(Counter(x).items()))
 def label(s,kind):
   v=s['group_sizes'] if not kind else list(map(len,s.get('group_tags')or s['groups']));u=s['ranks']if not kind else s['move']['after'];return tuple(s['shape']),len(s['cut']),canon(zip(v,u,strict=True));
 R=[{label(s,0):i for i,s in enumerate(L)},{label(s,1):i for i,s in enumerate(S)}];T0=[f'{cap} {sum(map(len,R))}',' '.join(str(v)for v in A.values())];tm=time.perf_counter()
 for md,Un in enumerate(R):
   for (shape,r,K),j in Un.items():T0.append(' '.join(map(str,(md,j,*shape,r,len(K)))));T0.extend(' '.join(map(str,(*x,q)))for x,q in K)
 W=subprocess.check_output([p/'F113_price_full_literal_controls.run'],input='\n'.join(T0)+'\n',text=True);B=A.copy();R0={};before={};X=[]
 for l in W.splitlines():
   md,a,b,c,v,i,x,y,z,h=map(int,l.split());q=(a,b,c)
   if not md:B[q]=min(B[q],v);before[q]=dict(rank=v,fixture=i,params=[x,y,z,h]);continue
   R0[q]=dict(rank=v,fixture=i,params=[x,y,z,h]);
 B=extension(B);Result=[];A1=B.copy()
 for q,V in R0.items():
   if V['rank']<B[q]:
     i=V['fixture'];a,b,c,h=V['params'];d=S[i];p0,p1,p2=d['shape'];A1[q]=V['rank'];Result.append(dict(sorted_shape=q,actual_shape=[p0*a,p1*b,p2*c+len(d['cut'])*h],rank=V['rank'],old=B[q],save=B[q]-V['rank'],params=V['params'],no_transfer_same_shape=before.get(q),source=d,idx=i))
 C=extension(A1);Result.sort(key=lambda t:-t['save']);D0=dict(cap=cap,literal_and_equivalent_no_transfer_profiles=len(R[0]),literal_base_labels=base_literal,gauge_equivalent_raw_added=len(known),transfer_profiles=len(R[1]),direct=len(Result),closed=sum(C[h]<v for h,v in B.items()),scope='all literal coordinate cutoffs in first dozen exact outer sources, three cyclic modes, physical two-sided contraction within group, all uniform AB widths, both zero-core and positive-core low regions and ordinary closure; added prior F48/F12 verified portfolio; all 16 exact one-sided F118 plus F123 full exact representative group profiles are in baseline; F141/F144 cumulative after profiles; not all rational C gauges',secs=time.perf_counter()-tm,results=Result)
 (p/f'F151-EXTENDED-CUMULATIVE-PORTFOLIO-cap{cap}.json').write_text(json.dumps(D0,indent=2)+'\n');print({k:v if k!='results'else v[:3]for k,v in D0.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
