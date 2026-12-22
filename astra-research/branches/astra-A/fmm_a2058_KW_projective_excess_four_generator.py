"""A2058: PG(3,2) triangle quotient completion of exact binary excess four."""
from pathlib import Path
src=Path('fmm_a2026_KW_fano_triangle_completion.cc').read_text()
src=src.replace('const El &W,const El &N){','const El &W,const El &N,const unordered_map<X,Small,H>&prod,int e){')
src=src.replace('array<X,3> L{x,y,x^y};sort(L.begin(),L.end());string k;', '''array<X,3> L{x,y,x^y};sort(L.begin(),L.end());string k;
  if(prod.count(L[0])||prod.count(L[1])||prod.count(L[2]))return;''')
src=src.replace('int t=search(V,1);V.pop_back();V.pop_back();','int t=search(V,e-2);V.pop_back();V.pop_back();')
src=src.replace('const bool triangles=!complete&&e==3&&def>=2&&n<=13;','const bool triangles=!complete&&n<=13&&((e==3&&def>=2)||(e==4&&def>=5));')
src=src.replace('missing_triangles(V,S,W,N)','missing_triangles(V,S,W,N,P,e)')
Path('fmm_a2058_KW_projective_excess_four.cc').open('x').write(src)
