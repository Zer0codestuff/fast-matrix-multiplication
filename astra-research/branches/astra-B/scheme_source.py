"""Resolve existing FMM input or a pinned local colleague branch copy."""
from pathlib import Path
import csv,json
HERE=Path(__file__).absolute().parent
FMM=HERE.parents[2]
assert (FMM/'results.csv').is_file(),FMM

def records():
 p=HERE/'BRANCH-SCHEMES.json'
 return json.loads(p.read_text()) if p.is_file() else {}

def by_name(name):
 R=records()
 if name in R:
    rec=R[name];p=(HERE/rec['path']).resolve();assert p.is_relative_to(HERE/'sources') and p.name==rec['source']
    return p,rec
 hits=list((FMM/'schemes').glob(name+'_*.gz'));assert len(hits)==1,(name,hits)
 row=next(row for row in csv.DictReader(open(FMM/'results.csv')) if row['format']==name)
 return hits[0],row

def by_file(name):
 for alias,R in records().items():
    if R['source']==name:
        q,row=by_name(alias);return q,row,alias
 alias=name.split('_')[0];p,row=by_name(alias);assert p.name==name
 return p,row,alias
