from pathlib import Path as P
from functools import lru_cache
from string import ascii_lowercase as alphabet
small=['']+'one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen'.split()
tens=['','']+'twenty thirty forty fifty sixty seventy eighty ninety'.split()
scales=['','thousand','million','billion','trillion','quadrillion']
def spell3(n):
 h,r=divmod(n,100)
 return (small[h]+'hundred' if h else '')+(small[r] if r<20 else tens[r//10]+small[r%10])
def name(n):
 return ''.join(spell3(n//(1000**j)%1000)+scales[j] for j in reversed(range(6)) if n//(1000**j)%1000)
def prefixTables(c):
 out=[]
 for j in range(6):
  row=[0]
  for n in range(1000):row.append(row[-1]+(spell3(n)+scales[j]).count(c) if n else row[-1])
  out.append(row)
 return out
target=1001001001001998
def work(c):
 ps=prefixTables(c)
 @lru_cache(None)
 def cum(n):
  count=0; s=1
  for t in ps:
   a,r=divmod(n,s); hi,d=divmod(a,1000)
   count+=hi*t[-1]*s+t[d]*s+(t[d+1]-t[d])*r
   s*=1000
  return count
 hits=[];calls=0
 def scan(a,b):
  nonlocal calls
  calls+=1
  if cum(a)>=b-1 or cum(b)<a:return
  if b==a+1:
   hits.append(a);return
  mid=(a+b)//2;scan(a,mid);scan(mid,b)
 scan(1,target+1)
 return hits,calls
if __name__=='__main__':
 result={}
 for c in alphabet:
  v,n=work(c); print(c,len(v),n,v[-4:],flush=True);result[c]=v
 import json
 P('english_hits.json').write_text(json.dumps(result));a=sorted(set().union(*result.values()));print('total',len(a),a[-3:])
