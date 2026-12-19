#!/usr/bin/env python3
"""Resume high-coverage n9 local queue after the universal mod4 screen."""
from pathlib import Path
import json,sys,subprocess,time
H=Path(__file__).resolve().parent
P=H/'deep_removals_AT47_n9_postcodim1_masks_local_outer_mod4_0_201.json'
C=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
while not P.exists():time.sleep(10)
Q=P.with_name(P.stem+'_joint_out_0_201_isotopes.json')
J=set(json.loads((Q if Q.exists() else P).read_text())['not_blocked'])
N=0;plans=[]
for i,T in enumerate(C):
    R=tuple(T['rank_type']);K=len(set(T['masks'])&J)
    if K==0:continue
    print(i,R,K,len(T['masks']),flush=True)
    N+=K;plans.append((-K,0 if min(R)==6 else 1,i))
assert N==len(J)
skip={137,134,153,72,283,301}  # independent high-coverage queue already running
if len(sys.argv)>1:skip.update(map(int,sys.argv[1:]))
plans.sort()
# Exact per-type logs make the queue safely resumable.
for minus,_,i in plans:
    if i in skip:continue
    L=H/f'deep_n9_fano_fast_{i}.log'
    if L.exists() and L.read_text().splitlines()[-1].startswith('summary '):continue
    t=time.monotonic()
    P0=subprocess.run([sys.executable,'-B',str(H/'deep_n9_fano_fast.py'),str(i)],capture_output=True,encoding='utf-8')
    o=P0.stdout.strip().splitlines()
    if P0.returncode:print('FAILED',i,P0.stderr,flush=True);continue
    print('COMPLETE',i,-minus,o[-1],time.monotonic()-t,flush=True)
    if any(v.startswith('NEW ') for v in L.read_text().splitlines()):
        P1=subprocess.run([sys.executable,'-B',str(H/'deep_n9_candidate_ambient.py'),f'deep_n9_fano_fast_{i}.json',P.name],capture_output=True,encoding='utf-8')
        print('AMBIENT',i,P1.returncode,P1.stdout,P1.stderr,flush=True)
