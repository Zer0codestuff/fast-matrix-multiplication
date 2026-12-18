#define main metric_main
#include "fmm_a78_ternary_rank_audit.cpp"
#undef main
int D[3];
int A[MX][MX][MX];
int K[3][MX];
int outside,scalar,budget;
uint64_t cases=0,which[3]={},survive=0;
bool attainable=false;
std::array<T,MX> Low={};
M sum(M const&A,M const&B,int s=1){
    M C;
    for(int j=0;j<m;j++)C[j]=add(A[j],s==1?B[j]:flip(B[j]));
    return C;
}
void rec(int i,M const&A,T mask){
    if(attainable)return;
    if(i==d){
        if(rank_m(A)<=cap){
            insert(Low,mask);
            attainable=dim(Low)==d;
        }
        return;
    }
    rec(i+1,A,mask);
    T v=mask;v.x|=U(1)<<i;rec(i+1,sum(A,E[i]),v);
    v=mask;v.y|=U(1)<<i;rec(i+1,sum(A,E[i],2),v);
}
int coeff(int k,int i,int j,int h){
    int q[3];q[k]=i;q[(k+1)%3]=j;q[(k+2)%3]=h;
    return (A[q[0]][q[1]][q[2]]+scalar*K[0][q[0]]*K[1][q[1]]*K[2][q[2]])%3;
}
bool verify(int k){
    int ar=D[k],br=D[(k+1)%3],cr=D[(k+2)%3];
    E.clear();d=0;m=br;n=cr;
    // Build an independent basis directly via elimination on row+column lexicographic pivots.
    M Piv[MX][MX]={};
    for(int i=0;i<ar;i++){
        M z;
        for(int j=0;j<br;j++)for(int h=0;h<cr;h++){
            int t=coeff(k,i,j,h);
            if(t==1)z[j].x|=U(1)<<h;
            else if(t==2)z[j].y|=U(1)<<h;
        }
        M q=z;
        for(int j=0;j<br;j++)for(int h=0;h<cr;h++){
            int t=how(q[j],h);if(!t)continue;
            if(!how(Piv[j][h][j],h)){
                if(t==2)for(int r=j;r<br;r++)q[r]=flip(q[r]);
                Piv[j][h]=q;E.push_back(z);++d;goto done;
            }
            for(int r=j;r<br;r++)q[r]=add(q[r],t==1?flip(Piv[j][h][r]):Piv[j][h][r]);
        }
        done:;
    }
    if(!d)return false;
    cap=budget+1-d;
    if(cap>=std::min(m,n))return false;
    Low={};attainable=false;
    for(int i=0;i<d;i++)rec(i+1,E[i],{U(1)<<i,0});
    return !attainable;
}
void shift(int i){
    if(i==D[outside]){
        ++cases;
        // strongest modes first; each certificate is independent.
        for(int k: {2,0,1})if(verify(k)){++which[k];return;}
        ++survive;
        for(int j=0;j<D[outside];j++)std::cout<<K[outside][j];std::cout<<"\n";
        return;
    }
    for(int j=0;j<3;j++){K[outside][i]=j;shift(i+1);}
}
int main(){
    std::cin>>D[0]>>D[1]>>D[2]>>outside>>scalar;
    budget=10;
    if(const char* x=std::getenv("FMM_SHIFT_BUDGET"))budget=std::atoi(x);
    for(int i=0;i<D[0];i++)for(int j=0;j<D[1];j++)for(int k=0;k<D[2];k++)std::cin>>A[i][j][k];
    for(int k=0;k<3;k++)if(k!=outside)for(int j=0;j<D[k];j++)std::cin>>K[k][j];
    shift(0);
    std::cout<<"total "<<cases<<" "<<which[0]<<" "<<which[1]<<" "<<which[2]<<" "<<survive<<"\n";
}
