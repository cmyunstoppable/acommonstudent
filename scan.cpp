// Exhaustive search over starts 9 mod 10 up to each published cutoff.
// Compile with g++ -O3 -std=c++17. Pass "bits" for the second algorithm.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string>
#include <map>
#include <cstdlib>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using N = uint64_t;
using W = __uint128_t;
const W safe = W(1)<<120;
struct Record { N count=0, first=0; };
std::map<int,Record> table;
N X;
int cutoff;

void assess(N x) {
    W y=x;
    int n=0;
    for (;;) {
        assert(y<safe && n<10000);
        y=3*y+1;
        while(!(y&1)) y/=2;
        if(y%10!=9) break;
        ++n;
    }
    if(n>=cutoff){
        auto &r=table[n];
        ++r.count;
        if(!r.first || x<r.first) r.first=x;
    }
}

// Candidates x+d*i, current shortcut state y+b*i, b odd, i >= 0.
// t counts completed transitions between odd states ending in 9.
// Once the threshold is reached we evaluate all remaining candidates directly.
bool done(N x,N d,W y,W b,int t){
    if(x>X) return true;
    assert(d<=X*16 && y<safe && b<safe && b%2==1);
    if(t>=cutoff || d>X-x){
        for(N a=x;;a+=d){ assess(a); if(d>X-a) break; }
        return true;
    }
    return false;
}
void blocks(N x,N d,W y,W b,int t){
    if(done(x,d,y,b,t)) return;
    N j=1-(y&1);
    blocks(x+d*j,d*2,(3*(y+b*j)+1)/2,3*b,t+1);
    // Inverse of an odd b modulo 16 is b^3.
    N u=b%16;
    j=((16-y%16)*u*u*u)%16;
    blocks(x+d*j,d*16,(y+b*j)/16,b,t);
}
void bits(N x,N d,W y,W b,int t,int zeros){
    if(done(x,d,y,b,t)) return;
    for(N i=0;i<2;++i){
        W z=y+b*i;
        if(z%2==0) bits(x+i*d,d*2,z/2,b,t,(zeros+1)%4);
        else if(zeros==0) bits(x+i*d,d*2,(3*z+1)/2,3*b,t+1,0);
    }
}
int main(int argc,char**argv){
    if(argc!=2 || (std::string(argv[1])!="blocks" && std::string(argv[1])!="bits")) return 2;
    puts("limit,transitions,count,least_start");
    for(auto v: {1000000ULL,1000000000000ULL,1000000000000000000ULL}){
        X=v; cutoff=X==1000000?17:(X==1000000000000ULL?38:55);
        table.clear();
        if(std::string(argv[1])=="blocks") blocks(9,10,14,15,0);
        else bits(9,10,14,15,0,0);
        for(auto &p:table) printf("%llu,%d,%llu,%llu\n",v,p.first,
           (unsigned long long)p.second.count,(unsigned long long)p.second.first);
    }
}
