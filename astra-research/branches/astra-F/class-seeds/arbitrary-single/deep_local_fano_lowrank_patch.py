#!/usr/bin/env python3
"""Replace the quadratic line generator by rank≤3 fibers of the native slices."""
from pathlib import Path
H=Path(__file__).resolve().parent
src=(H/'deep_local_fano_rankcap.cpp').read_text()
a=src.index('int main(')
src=src[:a]+'''// A quotient line is exactly an unordered triple of nonzero labels whose
// rank-one representatives sum to an element of the native slice space.
struct Fact{
 unsigned n=0;
 unsigned x[4]={},y[4]={};
};
static Fact factor(U w){
 Fact f{};
 unsigned V[16]={};
 for(unsigned i=0;i<ra;i++){
  unsigned b=(w>>(i*rb))&((1u<<rb)-1),t=0;
  if(!b)continue;
  for(unsigned j=0;j<(1u<<f.n);j++)if(V[j]==b){t=j;break;}
  if(!t){
   if(f.n==3){f.n=4;return f;}
   f.y[f.n]=b;
   for(unsigned j=0;j<(1u<<f.n);j++)V[j|(1u<<f.n)]=V[j]^b;
   t=1u<<f.n++;
  }
  while(t){unsigned j=__builtin_ctz(t);t^=1u<<j;f.x[j]|=1u<<i;}
 }
 return f;
}
static std::vector<std::array<unsigned,3>> lowrank_lines(const Row&P){
 const unsigned A=1u<<ra,B=1u<<rb,trimA=A-1,trimB=B-1;
 std::vector<unsigned> lab(A*B);
 for(unsigned x=1;x<A;x++)for(unsigned y=1;y<B;y++)lab[x*B+y]=H.get(P.red(mat(x,y)));
 std::vector<U> v;
 auto put=[&](unsigned a,unsigned b,unsigned c){
  if(!a||!b||!c||a==b||b==c||a==c)return;
  if(a>b)std::swap(a,b);if(b>c)std::swap(b,c);if(a>b)std::swap(a,b);
  v.push_back((U(c)<<32)|(U(b)<<16)|a);
 };
 for(unsigned x=1;x<A;x++)
  for(unsigned y=1;y<B;y++)for(unsigned z=y+1;z<B;z++)if((y^z)>z)
   put(lab[x*B+y],lab[x*B+z],lab[x*B+(y^z)]);
 for(unsigned y=1;y<B;y++)
  for(unsigned x=1;x<A;x++)for(unsigned z=x+1;z<A;z++)if((x^z)>z)
   put(lab[x*B+y],lab[z*B+y],lab[(x^z)*B+y]);
 unsigned ct[4]={};
 for(unsigned s=1;s<(1u<<rc);s++){
  U w=0;for(unsigned i=0;i<rc;i++)if(s>>i&1)w^=T[i];
  Fact g=factor(w);if(!g.n||g.n>3)continue;
  ++ct[g.n];
  std::vector<unsigned>X,Y;
  std::array<bool,256> cx{},cy{};
  for(unsigned t=1;t<(1u<<g.n);t++){
   unsigned x=0,y=0;
   for(unsigned j=0;j<g.n;j++)if(t>>j&1){x^=g.x[j];y^=g.y[j];}
   X.push_back(x);Y.push_back(y);cx[x]=cy[y]=true;
  }
  auto try1=[&](unsigned x,unsigned y){
   const unsigned p=x*B+y,k=lab[p];if(!k)return;
   Fact f=factor(w^mat(x,y));if(!f.n||f.n>2)return;
   auto emit=[&](unsigned u,unsigned v,unsigned z,unsigned h){
    unsigned b=u*B+v,c=z*B+h;if(p>=b||p>=c)return;put(k,lab[b],lab[c]);
   };
   if(f.n==1){
    const unsigned u=f.x[0],v=f.y[0];
    for(unsigned b=1;b<B;b++)if(b<(b^v))emit(u,b,u,b^v);
    for(unsigned a=1;a<A;a++)if(a<(a^u))emit(a,v,a^u,v);
   }else{
    const unsigned u=f.x[0],v=f.y[0],z=f.x[1],h=f.y[1];
    emit(u,v,z,h);emit(u,v^h,u^z,h);emit(z,v^h,u^z,v);
   }
  };
  if(g.n==1){
   for(unsigned x=1;x<A;x++)for(unsigned y=1;y<B;y++)try1(x,y);
  }else if(g.n==2){
   for(unsigned x:X)for(unsigned y=1;y<B;y++)try1(x,y);
   for(unsigned y:Y)for(unsigned x=1;x<A;x++)if(!cx[x])try1(x,y);
  }else for(unsigned x:X)for(unsigned y:Y)try1(x,y);
 }
 std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());
 std::vector<std::array<unsigned,3>> out;out.reserve(v.size());
 for(U a:v)out.push_back({unsigned(a&65535),unsigned((a>>16)&65535),unsigned(a>>32)});
 std::sort(out.begin(),out.end());
 std::cerr<<"native low ranks "<<ct[1]<<" "<<ct[2]<<" "<<ct[3]<<" quotient lines "<<out.size()<<"\\n";
 return out;
}
''' + src[a:]
src=src.replace('ra>7||rb>7','ra>8||rb>8')
begin=src.index(' for(unsigned i=1;i<n;i++)for(unsigned j=i+1;j<n;j++){')
end=src.index(' lines=Lines.size();',begin)
src=src[:begin]+''' Lines=lowrank_lines(P);
 std::vector<std::vector<unsigned>> AdjHeavy(n);
 for(auto [i,j,k]:Lines){
  Adj[i].push_back(j);Adj[i].push_back(k);
  Adj[j].push_back(i);Adj[j].push_back(k);
  Adj[k].push_back(i);Adj[k].push_back(j);
  if(L[i]>=2){AdjHeavy[j].push_back(i);AdjHeavy[k].push_back(i);}
  if(L[j]>=2){AdjHeavy[i].push_back(j);AdjHeavy[k].push_back(j);}
  if(L[k]>=2){AdjHeavy[i].push_back(k);AdjHeavy[j].push_back(k);}
 }
#ifdef CHECK_LINES
 size_t oldlines=0;
 for(unsigned i=1;i<n;i++)for(unsigned j=i+1;j<n;j++){
  const unsigned k=H.get(Q[i]^Q[j]);if(k<=j)continue;
  if(!std::binary_search(Lines.begin(),Lines.end(),std::array<unsigned,3>{i,j,k}))std::abort();
  ++oldlines;
 }
 if(oldlines!=Lines.size())std::abort();
#endif
''' +src[end:]
src=src.replace('std::sort(ss.begin(),ss.end(),[&](unsigned a,unsigned b){return Adj[a].size()<Adj[b].size();});',
'''if(base+4*maxweight<want)continue;
  const bool needs_heavy=base+4<want;
  const auto& adjacency=needs_heavy?AdjHeavy:Adj;
  std::sort(ss.begin(),ss.end(),[&](unsigned a,unsigned b){return adjacency[a].size()<adjacency[b].size();});''')
src=src.replace('for(unsigned h:Adj[ss[d]])','for(unsigned h:adjacency[ss[d]])')
src=src.replace('if((p && p<h)||(q && q<h)||(r && r<h))continue;',
'''auto smaller=[&](unsigned j){return j && j<h && (!needs_heavy || L[j]>=2);};
   if(smaller(p)||smaller(q)||smaller(r))continue;''',1)
(H/'deep_local_fano_lowrank.cpp').write_text(src)
