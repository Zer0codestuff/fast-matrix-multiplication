struct Mat {array<U,10> a{};};
Mat matrix(V x,int d,int n){Mat M;for(int i=0;i<d;i++)for(int j=0;j<n;j++)if(x.test(i*n+j))M.a[i]|=U(1)<<j;return M;}
V vec(Mat A,int d,int n){V x;for(int i=0;i<d;i++){U u=A.a[i];while(u){int j=__builtin_ctz(u);u&=u-1;x.set(i*n+j);}}return x;}
Mat operator^(Mat A,const Mat&B){for(int i=0;i<10;i++)A.a[i]^=B.a[i];return A;}
int mrank(Mat A,int d,int cap=20){
 array<U,20>P{};int r=0;
 for(int i=0;i<d;i++){U x=A.a[i];while(x){int k=31-__builtin_clz(x);if(!P[k]){P[k]=x;if(++r>cap)return r;break;}x^=P[k];}}
 return r;
}
vector<pair<U,U>> mdecomp(Mat A,int d){
 array<U,20>P{},R{};vector<pair<U,U>>S;
 for(int j=0;j<d;j++){
   U x=A.a[j],r=0;
   while(x){
    int k=31-__builtin_clz(x);if(!P[k]){P[k]=x;R[k]=U(1)<<S.size();S.push_back({0,x});r^=R[k];break;}
    x^=P[k];r^=R[k];
   }
   for(int i=0;i<int(S.size());i++)if((r>>i)&1)S[i].first|=U(1)<<j;
 }
 return S;
}
Mat improve(Mat A,vector<Mat> H,int d,int goal,unsigned seed,int budget,bool two){
 mt19937 gen(seed);int br=mrank(A,d),r=br;Mat best=A,cur=A;
 int nodes=0;
 vector<int> t(H.size());for(int j=0;j<int(t.size());j++)t[j]=j;
 for(int k=0;k<budget;k++){
   if(k%24==23){cur=best;for(int j=0,g=gen()%5+1;j<g;j++)cur=cur^H[gen()%H.size()];r=mrank(cur,d);}
   shuffle(t.begin(),t.end(),gen);
   int br1=r+1,choice=-1;Mat u{};
   for(int i:t){
    Mat x=cur^H[i];int b=mrank(x,d,br1);
    if(b<br1){u=x;br1=b;choice=i;}
   }
   if(two && br1>=r){
    for(int q=0;q<min(16,int(H.size()));q++){
     int i=t[q];
     for(int s=q+1;s<int(H.size());s++){
      int j=t[s];Mat x=cur^H[i]^H[j];int b=mrank(x,d,br1);
      if(b<br1){u=x;br1=b;choice=i;}
     }
    }
   }
   if(choice<0){cur=cur^H[gen()%H.size()];r=mrank(cur,d);continue;}
   r=br1;cur=u;
   if(r<br){best=cur;br=r;if(br<=goal)break;}
 }
 return best;
}
