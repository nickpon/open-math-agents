from pathlib import Path
from math import comb
def step(v,sign):
    next=[]
    for u in v:
        sign+=u
        next.append(sign)
    return tuple(next)

def may_continue(v):
    lo=hi=v
    for _ in range(41):
        if lo[-1]>2123 or hi[-1]<-2123:
            return False
        lo=step(lo,-1)
        hi=step(hi,1)
    return True
states=[(0,)*7]
sizes=[1]
while states and len(sizes)<=110:
    states=[s for u in states for sign in [-1,1] if may_continue(s:=step(u,sign))]
    sizes.append(len(states))
assert not states
h,w=Path('sevenclean.log').read_text().splitlines()
_,k,l=h.split();k,l=int(k),int(l)
u=(0,)*7
states=[u]
for c in w:
    u=step(u,1 if c=='+' else -1)
    states.append(u)
assert states[k]==states[k+l] and len(w)==k+l
print('first empty level',len(sizes)-1,'peak',max(sizes),'surviving prefixes in total',sum(sizes))
print('prefix',k,'cycle',l,'endpoint',u,'absolute maximum',max(abs(z[-1]) for z in states))
