"""Link compiled HarshadSweep slices. Each join checks the exact ordered list in Lean."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import json,sys,subprocess as sp,os,time
from dispatch import root,base,leanfile
m={int(i):v for i,v in json.loads((root/'layers.json').read_text()).items()}
jobs=json.loads((root/'jobs.json').read_text())
def cat(pairs):
    if len(pairs)==1:return pairs[0]
    n=len(pairs)//2
    a,u=cat(pairs[:n]);b,v=cat(pairs[n:])
    return f'({a} ++ {b})',f'(verify_append (a := {a}) (b := {b}) {u} {v})'
def lev(i):return f'level{i:03}'
def comb(v):
    if len(v)==1:return '',v[0]
    j=len(v)//2
    left,(a,b,u)=comb(v[:j]);right,(c,d,w)=comb(v[j:])
    assert b+1==c
    name=f'route{a:03}_{d:03}'
    code=f"""
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem {name} : Route (input {lev(a)}) {d-a+1} (output {lev(d)}) :=
  Route.join {u} {w} (by decide +kernel)
"""
    return left+right+code,(a,d,name)
def write_group(g):
    g=list(g);name=f'H16Group{g[0]:03}_{g[-1]:03}'
    code='import HarshadRoute\n'
    code+=''.join(f'import {f}\n' for i in g for f,_ in m[i])
    code+='\nopen HarshadSweep\nnamespace H16Data\n'
    parts=[]
    for i in g:
        l=lev(i)
        rows,proof=cat([(x,x+'_ok') for _,x in m[i]])
        code+=f"""
def {l} : List Row := {rows}

theorem valid{i:03} : verify {l} = true := {proof}

theorem route{i:03} : Route (input {l}) 1 (output {l}) :=
  Route.step {l} valid{i:03}
"""
        parts.append((i,i,f'route{i:03}'))
    links,r=comb(parts)
    (base/(name+'.lean')).write_text(code+links+'\nend H16Data\n')
    return name,r
def plan():
    groups=[];g=[];nt=0
    num={i:0 for i in m}
    for _,_,i,c,_,_ in jobs:num[i]+=c
    for i in sorted(m):
        if g and ((nt+num[i])>3200 or len(g)>=20): 
            groups.append(g);g=[];nt=0
        nt+=num[i];g.append(i)
    groups.append(g)
    assert sum(groups,[])==list(range(2,927))
    pieces=[write_group(a) for a in groups]
    code=''.join('import '+p+'\n' for p,r in pieces)
    code+='\nopen HarshadSweep\nnamespace H16Data\n'
    links,(first,last,big)=comb([x for _,x in pieces])
    assert (first,last)==(2,926)
    code+=links+f"""
theorem complete : ∃ b : List Nat, Route [6,11] 925 b ∧ b.length ≤ 1 := by
  have h : input level002 = [6,11] := by decide +kernel
  refine ⟨output level926, ?_, by decide +kernel⟩
  rw [← h]
  exact {big}

end H16Data
"""
    (base/'H16Complete.lean').write_text(code)
    return {p:g for (p,_),g in zip(pieces,groups)}
def compile_one(name,lean):
    out=base/(name+'.log')
    cmd=['/usr/bin/time','-f','%U %S %e %M',lean,'-j1','-o',name+'.olean',name+'.lean']
    with out.open('w')as f:
        done=sp.run(cmd,env={**os.environ,'LEAN_PATH':str(base)},cwd=base,stdout=f,stderr=sp.STDOUT)
    print(name,done.returncode,out.read_text().strip().splitlines()[-1][:110],flush=True)
    if done.returncode:raise RuntimeError(name)
def main():
    tasks=plan()
    print(len(tasks),'groups',flush=True)
    if sys.argv[1]=='plan':return
    lean=sys.argv[2]
    if sys.argv[1]=='test':
        key=next(iter(tasks));subset=[j for j in jobs if j[2]in tasks[key]]
        with ThreadPoolExecutor(max_workers=2)as ex:
            for res in ex.map(lambda j:leanfile(j,lean),subset):assert res[1] in (0,'checked'),res
        compile_one(key,lean)
        return
    if sys.argv[1]=='groups':
        for j in jobs:
            assert (base/(j[0]+'.ok')).exists(),j[0]
        with ThreadPoolExecutor(max_workers=int(sys.argv[3])) as ex:
            for _ in ex.map(lambda z:compile_one(z,lean),tasks):pass
    if sys.argv[1]in ('groups','final'):compile_one('H16Complete',lean)
if __name__=='__main__':main()

