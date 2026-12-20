  std::array<unsigned,64> val{};
  for(unsigned u=0;u<64;u++){
   unsigned j=0;
   for(unsigned e=0;e<7;e++)for(unsigned f=A.foot[e];f;f&=f-1){
    const unsigned p=H.encode(embed(e,__builtin_ctz(f)));
    val[u]|=(__builtin_popcount(u&p)&1)<<j++;
   }
  }
  std::array<int,1024> enc;enc.fill(-1);for(unsigned u=0;u<64;u++)enc[val[u]]=u;
  std::map<Point,unsigned> refs;
  for(const auto&P:A.options){refs[P.p]++;refs[P.r]++;}
  bool square=false;
  for(const auto&P:A.options){
   if(square)break;
   const auto& F=graph(P.p);
   const auto& G0=graph(P.r);
   const unsigned p=enc[P.v],q=enc[P.w],r=enc[P.z];
   assert(p<64&&q<64&&r<64&&p&&q&&r);
   Lin S;S.add(p);S.add(q);S.add(r);assert(S.r==3);
   auto allowed_point=[&](Point p){return p!=P.p&&p!=P.q&&p!=P.r&&p!=P.s&&p!=P.t;};
   struct View{std::vector<unsigned> E;std::unordered_map<Point,std::vector<unsigned>> M;W cov=0;};
   auto view=[&](const Graph &F){
    View V;
    for(unsigned i=0;i<F.E.size();i++){
     const auto&e=F.E[i];if(!allowed_point(e.a)||!allowed_point(e.b))continue;
     Lin X=S;if(!X.add(e.v))continue;
     MM Z;if(!join(P.g,e.g,Z))continue;
     V.E.push_back(i);V.M[e.a].push_back(i);V.M[e.b].push_back(i);V.cov|=W(1)<<e.v;
    }
    return V;
   };
   auto U=view(F),V=view(G0);++candidate_option_pairs;
   Lin K=S;for(W z=U.cov|V.cov;z;z&=z-1)K.add(__builtin_ctzll(z));
   if(K.r>=6){
    unsigned overlap=0;for(auto &[p,q]:U.M)if(V.M.count(p)&&++overlap==4)break;
    if(overlap>=4)for(auto rid:U.E){
     if(square)break;
     const auto &e=F.E[rid];
     Lin Z=S;if(!Z.add(e.v))continue;
     auto u=V.M.find(e.a),v=V.M.find(e.b);
     if(u==V.M.end()||v==V.M.end())continue;
     MM AE;if(!join(P.g,e.g,AE))continue;
     for(auto t:u->second){
      if(square)break;
      const auto &h=G0.E[t];const Point c=(h.a==e.a?h.b:h.a);if(c==e.b||!U.M.count(c))continue;
      Lin X=Z;if(!X.add(h.v))continue;
      MM AH;if(!join(AE,h.g,AH))continue;
      for(auto s:v->second){
       if(square)break;
       const auto &n=G0.E[s];const Point d=(n.a==e.b?n.b:n.a);if(d==c||d==e.a||!U.M.count(d))continue;
       Lin Y=X;if(!Y.add(n.v))continue;
       MM AN;if(!join(AH,n.g,AN))continue;
       for(auto k:U.M.at(c)){
        const auto &w=F.E[k];if(w.a!=d&&w.b!=d)continue;
        ++edge_squares;if(w.v!=(e.v^h.v^n.v))continue;
        MM AW;if(!join(AN,w.g,AW))continue;
        ++compatible;square=true;
        std::cout<<"witness";
        for(auto t:{P.p,P.q,P.r,P.s,P.t,e.a,e.b,c,d})std::cout<<' '<<t;
        for(auto u:{p,q,r,e.v,h.v,n.v})std::cout<<' '<<u;
        for(W g:AW)std::cout<<' '<<__builtin_ctzll(g);
        std::cout<<'\n';break;
       }
      }
     }
    }
   }
   for(Point p0:{P.p,P.r})if(!--refs[p0])graphs.erase(p0);
  }
