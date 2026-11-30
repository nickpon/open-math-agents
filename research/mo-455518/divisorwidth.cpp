#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <queue>
#include <unordered_map>
#include <vector>
using B=uint64_t;
struct Check{
 int n;B pred[64],succs[64];std::vector<std::vector<B>> levels;std::vector<int> counts;
 Check(int v):n(v),levels(v+1),counts(v+1,0){for(int i=0;i<n;i++){pred[i]=succs[i]=0;for(int j=0;j<i;j++)if((i+1)%(j+1)==0)pred[i]|=B(1)<<j;for(int j=i+1;j<n;j++)if((j+1)%(i+1)==0)succs[i]|=B(1)<<j;}}
 void gen(int i,B s,int k){if(i==n){levels[k].push_back(s);counts[k]++;return;}gen(i+1,s,k);if((s&pred[i])==pred[i])gen(i+1,s|(B(1)<<i),k+1);}
 int match(int k,bool up){auto &L=levels[k];auto &R=levels[k+(up?1:-1)];std::unordered_map<B,int> ids;ids.reserve(2*R.size());for(int i=0;i<R.size();i++)ids[R[i]]=i;
 std::vector<int> l(L.size(),-1),r(R.size(),-1),lay(L.size());int matched=0;
 auto neigh=[&](int i,auto call){B x=L[i],v=up?(((B(1)<<n)-1)^x):x;while(v){int j=__builtin_ctzll(v);v&=v-1;if(up?(x&pred[j])==pred[j]:!(x&succs[j])){auto f=ids.find(x^(B(1)<<j));if(f==ids.end())abort();if(call(f->second))return true;}}return false;};
 for(;;){std::queue<int> q;std::fill(lay.begin(),lay.end(),-1);for(int i=0;i<L.size();i++)if(l[i]<0){lay[i]=0;q.push(i);}bool found=false;while(!q.empty()){int i=q.front();q.pop();neigh(i,[&](int j){if(r[j]<0)found=true;else if(lay[r[j]]<0){lay[r[j]]=lay[i]+1;q.push(r[j]);}return false;});}if(!found)break;
 auto augment=[&](auto&&self,int i)->bool{bool good=neigh(i,[&](int j){if(r[j]<0||(lay[r[j]]==lay[i]+1&&self(self,r[j]))){l[i]=j;r[j]=i;return true;}return false;});if(!good)lay[i]=-1;return good;};
 for(int i=0;i<L.size();i++)if(l[i]<0&&augment(augment,i))matched++;}
 return matched;}
 void run(){gen(0,0,0);int peak=std::max_element(counts.begin(),counts.end())-counts.begin();printf("n=%d peak=%d size=%d ",n,peak,counts[peak]);fflush(stdout);int def=0;for(int k=0;k<=n;k++)if(k!=peak){int c=match(k,k<peak);if(c<counts[k]){printf(" shortfall k=%d:%d",k,counts[k]-c);def++;if(abs(k-peak)==1)printf(" COUNTEREXAMPLE");}}printf(" deficient=%d\n",def);fflush(stdout);}
};
int main(int ac,char**v){for(int n=atoi(v[1]);n<=atoi(v[2]);n++){Check c(n);c.run();}}
