#!/usr/bin/env python3
"""Tests of exact statements in the proof of Theorem 1 on small cases, each with a control.

1. The lemma on wrong neighbours (section "Wrong neighbours pay for themselves"): one element x and 8 others with levels, all
   3^8 ways to join them; and three elements x with random edges.  Control: without the assumption that there is no conflict
   the conclusion must fail in many cases.
2. The claim in step 1 of the proof that almost all diagrams have a core: an element v and two neighbours of v whose sets have
   different indices, both joined to the same u.  The result must never be a Hasse diagram.  Control: with equal indices it can be.
3. The lemma on blocks: random systems of blocks, also with K = 4 and blocks of up to 18 pairs.
4. The number of patterns on a cycle of length 3 to 8 without two neighbours, with and without prescribed common neighbours.
Needs the package numpy.   Last line: RESULT ALL CHECKS PASSED
"""
import sys
import itertools, random, cmath, math
random.seed(5)
def closure(n,E):
    r=[[False]*n for _ in range(n)]
    for a,b in E: r[a][b]=True
    for k in range(n):
        for i in range(n):
            if r[i][k]:
                for j in range(n):
                    if r[k][j]: r[i][j]=True
    return r
def hasse(n,E,r=None):
    r=r or closure(n,E)
    if any(r[i][i] for i in range(n)): return False
    for a,b in E:
        for c in range(n):
            if r[a][c] and r[c][b]: return False
    return True
def conflict(L,s,J,r):
    le=lambda x,y: x==y or r[x][y]
    for x in L:
        for y in L:
            if x==y: continue
            if r[x][y] and s[x]>=s[y]: return True
            if s[y]>=s[x]+2 and any(le(p,x) and le(y,q) for p,q in J): return True
    return False
# --- 1. x outside Lam, no conflict in Lam with respect to J: levels of the wrong neighbours and lost pairs
def lemW(L,s,J,r,x):
    le=lambda a,b: a==b or r[a][b]
    up=[t for t in L if (x,t) in J]; dn=[t for t in L if (t,x) in J]
    st={i:[t for t in up if s[t]==i+1]+[t for t in dn if s[t]==i-1] for i in range(-1,5)}
    i=max(range(-1,5),key=lambda j:len(st[j]))
    if not st[i]: return True
    wr=[t for t in up+dn if t not in st[i]]
    for w in wr:
        if (s[w]-i)%2: return False
        for v in st[i]:
            if abs(s[w]-s[v])==1:
                u1,u2=(w,v) if s[w]<s[v] else (v,w)
                if not (r[u1][u2] or any(le(p,u1) and le(u2,q) for p,q in J)): return False
            elif abs(s[w]-s[v])!=3: return False
    return True
cnt=viol=ctrl=0
Lam=list(range(8)); s={t:t//2 for t in Lam}
for pat in itertools.product((0,1,2),repeat=8):      # one element x, all attachments
    J={(8,t) if c==1 else (t,8) for t,c in enumerate(pat) if c}
    r=closure(9,J)
    if not hasse(9,J,r): continue
    if conflict(Lam,s,J,r): ctrl+= not lemW(Lam,s,J,r,8); continue
    cnt+=1; viol+= not lemW(Lam,s,J,r,8)
print('wrong neighbours, one element, all 3^8 attachments: without conflict',cnt,', counterexamples',viol,'; with conflict',ctrl)
problems=[]
if viol or not cnt or not ctrl: problems.append('wrong neighbours, one element')
cnt=viol=wrong=0
for _ in range(60000):                                 # three elements outside
    n=11; J=set(); s={t:random.randrange(4) for t in Lam}
    for x in (8,9,10):
        i=random.randrange(-1,5)
        for t in Lam:
            if s[t]==i+1 and random.random()<.6: J.add((x,t))
            elif s[t]==i-1 and random.random()<.6: J.add((t,x))
            elif random.random()<.08: J.add(random.choice([(x,t),(t,x)]))
    for a,b in ((8,9),(9,10),(8,10)):
        if random.random()<.3: J.add((a,b))
    r=closure(n,J)
    if not hasse(n,J,r) or conflict(Lam,s,J,r): continue
    cnt+=1
    for x in (8,9,10): viol+= not lemW(Lam,s,J,r,x)
print('wrong neighbours, three elements, random: without conflict',cnt,', counterexamples',viol)
if viol or not cnt: problems.append('wrong neighbours, three elements')
# --- 2. v = 0, two neighbours 1 and 2 of v with levels l1, l2 and directions d1, d2, and u = 3 of level m joined to both
bad=tot=ct=0
for par in (0,1):
    lv=[l for l in range(4) if l%2!=par]; own=[l for l in range(4) if l%2==par]
    for (l1,d1),(l2,d2) in itertools.product(itertools.product(lv,(1,-1)),repeat=2):
        for m in own:
            if abs(m-l1)!=1 or abs(m-l2)!=1: continue
            E={(0,1) if d1==1 else (1,0),(0,2) if d2==1 else (2,0),(1,3) if l1<m else (3,1),(2,3) if l2<m else (3,2)}
            same=(l1-d1)==(l2-d2); h=hasse(4,E); tot+=1
            if not same and h: bad+=1
            if same and h: ct+=1
print('index of an element: cases',tot,', counterexamples',bad,'; equal index and allowed',ct)
if bad or not ct: problems.append('index of an element')
# --- 3. blocks: |sum z^|S| prod f_B| <= q^|F| 2^(gamma M), f_B different from 1 only for fewer than K pairs
def gam(K,b):
    L=-math.log2(math.cos(b/2)); q=2*math.cos(b/2)
    return max(min(L*t,math.log2(1+2*sum(math.comb(t,j) for j in range(K))*q**(-t))) for t in range(1,60))
worst=-9
for _ in range(400):
    F=11; b=random.choice((.3,.6,.9)); K=2; M=random.randrange(1,6); z=cmath.exp(1j*b); q=abs(1+z)
    Bs=[random.getrandbits(F) for _ in range(M)]
    if random.random()<.5: Bs=[Bs[0]&~(1<<random.randrange(F)) for _ in range(M)]
    w=[[cmath.exp(-1j*b*(k-bin(B).count('1')/2)*random.choice((0,1,1.5)))for k in range(K)] for B in Bs]
    tot=0
    for S in range(1<<F):
        v=z**bin(S).count('1')
        for B,wb in zip(Bs,w):
            c=bin(S&B).count('1')
            if c<K: v*=wb[c]
        tot+=v
    worst=max(worst,math.log2(abs(tot))-F*math.log2(q)-gam(K,b)*M)
print('blocks, K = 2, 400 random systems: largest log2(|sum|) - bound: %.4f (must be <= 0)'%worst)
if worst>1e-9: problems.append('blocks, K = 2')
# --- 4. subsets of a cycle, sorted by the set of positions j with j and j+1 both in the subset
res=[]
for c in range(3,9):
    cn={}
    for p in itertools.product((0,1),repeat=c):
        V=tuple(j for j in range(c) if p[j] and p[(j+1)%c]); cn[V]=cn.get(V,0)+1
    res.append((c,cn[()],max(cn.values())==cn[()],round(math.log2(cn[()])/c,4)))
print('patterns on a cycle (c, L_c, L_c is the maximum, log2(L_c)/c):',res)
if not all(r[2] and r[3]<=math.log2(7)/4+1e-4 for r in res): problems.append('patterns on a cycle')

# --- 3. blocks, K = 4, large and small blocks, phases chosen against the sum
import numpy as np
F=18; idx=np.arange(1<<F,dtype=np.uint32)
pc=lambda x: sum(((x>>k)&1).astype(np.int8) for k in range(F))
size=pc(idx); worst=-9
for it in range(40):
    b=(.12,.3,.6)[it%3]; z=cmath.exp(1j*b); q=abs(1+z); v=np.exp(1j*b*size); M=1+it%4
    for _ in range(M):
        t=random.choice((3,8,12,16,17,18)); B=sum(1<<k for k in random.sample(range(F),t)); c=pc(idx&np.uint32(B))
        tab=np.ones(F+1,dtype=complex)
        for k in range(4): tab[k]=cmath.exp(-1j*b*(k-t/2)) if it%2 else cmath.exp(2j*math.pi*random.random())
        v=v*tab[c]
    worst=max(worst,math.log2(abs(v.sum()))-F*math.log2(q)-gam(4,b)*M)
print('blocks, K = 4, 18 pairs, 40 systems: largest log2(|sum|) - bound: %.4f (must be <= 0)'%worst)
if worst>1e-9: problems.append('blocks, K = 4')
if problems:
    print('RESULT VIOLATION in:',', '.join(problems)); sys.exit(1)
print('RESULT ALL CHECKS PASSED')
