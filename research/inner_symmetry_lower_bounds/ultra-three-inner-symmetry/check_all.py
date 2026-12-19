#!/usr/bin/env python3
"""Read-only umbrella replay of every evidence artifact; run from any directory."""
from pathlib import Path
import hashlib,subprocess,sys
D=Path(__file__).resolve().parent
def run():
    manifest=(D/'SHA256SUMS').read_text().splitlines()
    for line in manifest:
        sha,name=line.split('  ',1)
        if hashlib.sha256((D/name).read_bytes()).hexdigest()!=sha:raise ValueError('digest: '+name)
    rows=[('verify','audit'),('modular_test','modular-audit'),('orbit_test','orbit-audit'),
          ('bundle_test','bundle-audit'),('truncated_test','truncated-audit'),('descent_test','descent-audit'),('valuation_test','valuation-audit')]
    rows += [(s+'_test',s+'-audit') for s in ('affine6','affine12','dihedral8','truncated32','modular6')]
    rows += [(s+'_test',s+'-factors','--factors') for s in ('affine6','affine12','dihedral8','truncated32','modular6')]
    rows += [('character_subgroups_test','character-subgroups-audit'),('nonsplit_test','nonsplit-audit'),
             ('three_index_test','three-index-audit'),('three_index_test','three-index-factors','--factors')]
    rows += [('same_phase_test','same-phase-audit'),('same_phase_test','same-phase-factors','--factors'),
             ('low_phase_test','low-phase-audit')]
    rows += [('transvection_test','transvection-audit')]
    rows += [('full_linear_test','full-linear-audit'),('full_linear_test','full-linear-f3-n3','--factors','3','3')]
    rows += [('independent_linear_test','independent-linear-audit'),
             ('independent_linear_test','independent-linear-f3-n2','--factors')]
    rows += [('common_linear_test','common-linear-audit')]
    rows += [('common_all_fields_test','common-all-fields-audit')]
    rows += [('hybrid_linear_test','hybrid-linear-audit'),('hybrid_linear_test','hybrid-linear-factors','--factors')]
    rows += [('contragredient_test','contragredient-audit'),
             ('contragredient_test','contragredient-f4-factors','--factors')]
    rows += [('signed_frames_test','signed-frames-audit')]
    rows += [('poset_linear_test','poset-linear-audit'),('poset_linear_test','poset-linear-f3-factors','--factors')]
    rows += [('borel_triangle_test','borel-triangle-audit')]
    rows += [('borel_cycle_test','borel-cycle-audit')]
    for name,file,*opts in rows:
        got=subprocess.run([sys.executable,'-B',str(D/(name+'.py')),*opts],cwd=D,check=True,stdout=subprocess.PIPE).stdout
        if got!=(D/(file+'.json')).read_bytes():raise ValueError('replay: '+file)
        print('OK',file+'.json')
    print(f'{len(manifest)} manifest entries; {len(rows)} exact replays.')
if __name__=='__main__':run()
