"""Exact same-stencil replacement of the C-only leaf after lambda-only pricing."""
from pathlib import Path
import json,sys
from replay_B_C_lower_outer_hierarchy import run
HERE=Path(__file__).resolve().parent
rows={
 (76,81,65):('B-E35-UPPER-ANCHOR-164213-EXACT-INVENTORY.json','40x41x41_m27962_*full-paired-chart*-certificate.json'),
 (66,69,53):('B-E35-PARTIAL-ANCHOR-101874-EXACT-INVENTORY.json','34x35x35_m17984_*full-paired-chart*-certificate.json'),
}
def main(S):
 inventory,pat=rows[S];P=json.loads((HERE/inventory).read_text());assert len(P)==1;K=P[0];Q=next(p for p in HERE.glob(pat));R=json.loads(Q.read_text());assert R['verification']['violations']==0
 orig=K['repairs'][0]['rank'];old=K['new'];replacement=R['rank'];prior=K['repairs'][0];prior.update(rank=replacement,stem=Q.name.removesuffix('-certificate.json'));K.update(old=old,new=old-orig+replacement,gain=orig-replacement)
 p=HERE/f'B-E35-LAMBDA-ONLY-{K["new"]}-EXACT-INVENTORY.json';p.write_text(json.dumps(P,indent=2)+'\n');run(S,p,'lambda-only')
if __name__=='__main__':main(tuple(map(int,sys.argv[1].split('x'))))
