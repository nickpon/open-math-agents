#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <queue>
#include <unordered_map>
#include <vector>
using U=uint64_t;using I=int64_t;
struct Edge{int to,rev;I cap;};
struct Flow{std::vector<std::vector<Edge>> adj;std::vector<int> dep,ptr;int sink;Flow(int n):adj(n),dep(n),ptr(n),sink(n-1){}
 void edge(int a,int b,I f){adj[a].push_back({b,(int)adj[b].size(),f});adj[b].push_back({a,(int)adj[a].size()-1,0});}
 I dfs(int a,I f){if(a==sink)return f;for(int&i=ptr[a];i<adj[a].size();i++){
 Edge &e=adj[a][i];if(e.cap>0&&dep[e.to]==dep[a]+1){I add=dfs(e.to,std::min(f,e.cap));if(add){e.cap-=add;adj[e.to][e.rev].cap+=add;return add;}}}return 0;}
 I maxflow(){I tot=0;for(;;){std::fill(dep.begin(),dep.end(),-1);std::queue<int>q;q.push(0);dep[0]=0;while(!q.empty()){int u=q.front();q.pop();for(auto&e:adj[u])if(e.cap&&dep[e.to]<0){dep[e.to]=dep[u]+1;q.push(e.to);}}if(dep[sink]<0)return tot;std::fill(ptr.begin(),ptr.end(),0);while(I f=dfs(0,INT64_MAX/4))tot+=f;}}
};
struct Group{int start,t,m;std::vector<int> ps;};
struct Orb{
 int n,R;std::vector<int> number,core;std::vector<Group> groups;U pred[64]{},succs[64]{};int index[80],grp[80];I ch[65][65]{};
 std::vector<std::unordered_map<U,I>> levels;
 Orb(int nn):n(nn),levels(n+1){std::map<int,std::vector<int>> gs;std::vector<bool> big(n+1);
 for(int p=2;p<=n;p++){bool prime=true;for(int d=2;d*d<=p;d++)if(p%d==0)prime=false;if(prime&&p*p>n){gs[n/p].push_back(p);for(int m=p;m<=n;m+=p)big[m]=true;}}
 for(int x=1;x<=n;x++)if(!big[x])core.push_back(x);number=core;R=core.size();std::fill(grp,grp+80,-1);
 for(auto &[t,ps]:gs){int start=number.size();groups.push_back({start,t,(int)ps.size(),ps});for(int p:ps)for(int i=1;i<=t;i++){grp[number.size()]=groups.size()-1;number.push_back(p*i);}}
 for(int i=0;i<n;i++)index[number[i]]=i;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j && number[i]%number[j]==0){pred[i]|=U(1)<<j;succs[j]|=U(1)<<i;}
 for(int i=0;i<=n;i++){ch[i][0]=ch[i][i]=1;for(int j=1;j<i;j++)ch[i][j]=ch[i-1][j-1]+ch[i-1][j];}}
 void build(int i,U s,int rank){if(i==R){next(0,s,rank,1);return;}build(i+1,s,rank);if((s&pred[i])==pred[i])build(i+1,s|(U(1)<<i),rank+1);}
 void next(int h,U s,int rank,I w){if(h==groups.size()){levels[rank].emplace(s,w);return;}
 auto &g=groups[h];std::vector<int> opts;
 for(int v=0;v<1<<g.t;v++){bool valid=true;U z=s|(U(v)<<g.start);for(int j=0;j<g.t;j++)if((v>>j&1)&&(z&pred[g.start+j])!=pred[g.start+j])valid=false;if(valid)opts.push_back(v);}
 auto run=[&](auto &&self,int p,int used,U b,int rk,I wt)->void{
 if(used==g.m){next(h+1,b,rk,wt);return;}if(p==opts.size())return;
 int val=opts[p];U bb=b;for(int m=0;m<=g.m-used;m++){self(self,p+1,used+m,bb,rk+m*__builtin_popcount(val),wt*ch[g.m-used][m]);if(used+m<g.m)bb|=U(val)<<(g.start+g.t*(used+m));}
 };run(run,0,0,s,rank,w);}
 U canon(U s,int j){int h=grp[j];if(h<0)return s;auto &g=groups[h];U mask=(1ULL<<g.t)-1;
 int idx=(j-g.start)/g.t;U v=(s>>(g.start+idx*g.t))&mask;
 while(idx+1<g.m){int v2=(s>>(g.start+(idx+1)*g.t))&mask;if(v<=v2)break;U e=(v^v2)<<(g.start+idx*g.t);s^=e|(e<<g.t);++idx;}
 while(idx>0){int v2=(s>>(g.start+(idx-1)*g.t))&mask;if(v>=v2)break;U e=(v^v2)<<(g.start+(idx-1)*g.t);s^=e|(e<<g.t);--idx;}return s;}
 I match(int k,int dir,I lim,I opposite){auto &l=levels[k],&r=levels[k+dir];Flow f(l.size()+r.size()+2);std::unordered_map<U,int> ptr;ptr.reserve(r.size());int i=1+l.size();for(auto [s,w]:r){ptr[s]=i;f.edge(i++,f.sink,w*lim);}
 i=0;for(auto [s,w]:l){++i;f.edge(0,i,w*opposite);U b=dir<0?s:((1ULL<<n)-1)^s;std::vector<int> neigh;
 while(b){int j=__builtin_ctzll(b);b&=b-1;if(dir<0?(s&succs[j])!=0:(s&pred[j])!=pred[j])continue;U z=canon(s^(1ULL<<j),j);auto q=ptr.find(z);if(q==ptr.end())abort();neigh.push_back(q->second);}
 std::sort(neigh.begin(),neigh.end());neigh.erase(std::unique(neigh.begin(),neigh.end()),neigh.end());for(int j:neigh)f.edge(i,j,lim*opposite);}
 return f.maxflow();}
 void run(bool full){build(0,0,0);std::vector<I> sizes(n+1);size_t nodes=0;for(int k=0;k<=n;k++){nodes+=levels[k].size();for(auto [s,w]:levels[k])sizes[k]+=w;}
 int peak=std::max_element(sizes.begin(),sizes.end())-sizes.begin();printf("n=%d orbitstates=%zu peak(%d)=%lld ",n,nodes,peak,(long long)sizes[peak]);fflush(stdout);
 for(int k=0;k<=n;k++)if(k!=peak&&(full||abs(k-peak)==1)){int dir=(k<peak?1:-1);I target=sizes[k]*sizes[k+dir];I f=match(k,dir,sizes[k],sizes[k+dir]);if(f!=target)printf("shortfall k=%d d=%lld ",k,(long long)(target-f));}
 puts("done");fflush(stdout);}
};int main(int ac,char**v){for(int i=atoi(v[1]);i<=atoi(v[2]);i++){Orb c(i);c.run(atoi(v[3]));}}
