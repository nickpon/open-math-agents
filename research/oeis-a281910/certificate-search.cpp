#include <array>
#include <algorithm>
#include <cstdlib>
#include <cstdio>
#include <string>
#include <vector>
#include <cstdint>
#include <unordered_set>
using V=std::array<int,7>;
long long cc[65][9]; int M,levels;
V step(V x,int sign){x[0]+=sign;for(int i=1;i<7;i++)x[i]+=x[i-1];return x;}
struct H { size_t operator()(V const& x) const {size_t a=123;for(int v:x){a^=v+0x9e3779b97f4a7c15+(a<<6)+(a>>2);}return a;}};
bool valid(V x){for(int h:{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,18,20,22,24,26,30,35,40}){long long bound=M+cc[h+6][7];long long val=x[6];for(int e=1;e<=6;e++)val+=cc[h+e-1][e]*x[6-e];if(std::abs(val)>bound)return false;}return true;}

#include <unordered_map>
#include <fstream>
std::unordered_map<V,int,H> active;
std::unordered_set<V,H> dead;
std::string word;
long long nodes=0;
int bound=100000;
V norm(V a){for(int x:a)if(x){if(x<0)for(int &i:a)i=-i;break;}return a;}

struct Frame {V x;char phase;};
bool explore(int rule){
 std::vector<Frame> path{{V{},0}};
 while(!path.empty()){
  auto &u=path.back();V c=norm(u.x);
  if(u.phase==0){
   if(++nodes>1600000 || path.size()>3500)return false;
   if(auto it=active.find(c);it!=active.end()){printf("CYCLE %d %lu\n",it->second,word.size()-it->second);puts(word.c_str());return true;}
   if(dead.count(c)||!valid(u.x)){path.pop_back();if(word.size())word.pop_back();continue;}
   active[c]=word.size();
  }
  if(u.phase==2){active.erase(c);dead.insert(c);path.pop_back();if(word.size())word.pop_back();continue;}
  int sign=(u.phase++==0)?1:-1;
  auto x=u.x;
  long long value=0;
  int coeff[7]; unsigned r=12323*rule+1;int damp=2+rule%5;
  for(int a=6;a>=0;a--){r=r*1664525+1013904223;int v=(1+(r>>27));coeff[a]=v;for(int z=0;z<6-a;z++)coeff[a]*=damp;value+=(long long)coeff[a]*x[a];}
  if(value>0)sign=-sign;
  word+=sign>0?'+':'-';path.push_back({step(x,sign),0});
 }
 return false;
}
int main(int argc,char**argv){M=2124;
 for(int n=0;n<65;n++){cc[n][0]=1;for(int k=1;k<=8;k++)if(n)cc[n][k]=cc[n-1][k]+cc[n-1][k-1];}
 for(int k=2;k<2000;k++){nodes=0;dead.clear();active.clear();word.clear();if(explore(k)){fprintf(stderr,"k %d nodes %lld\n",k,nodes);return 0;}}}
