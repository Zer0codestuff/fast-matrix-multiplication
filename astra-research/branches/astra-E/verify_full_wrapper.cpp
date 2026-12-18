#define main legacy_fmm_verify_main
#include "../../../verify.cpp"
#undef main
#include <chrono>
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    try {
        using Clock=std::chrono::steady_clock;
        auto a=Clock::now(); Scheme s(argv[1]);auto b=Clock::now();
        if(s.bound<=std::numeric_limits<I>::max())s.brent<I>();else s.brent<Wide>();
        auto c=Clock::now();
        auto us=[](auto a,auto b){return std::chrono::duration_cast<std::chrono::microseconds>(b-a).count();};
        std::cout<<"{\"equations\":"<<std::int64_t(s.a)*s.b*s.c<<",\"mismatches\":0,\"parse_microseconds\":"<<us(a,b)
                 <<",\"equation_microseconds\":"<<us(b,c)<<"}\n";
    } catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}
