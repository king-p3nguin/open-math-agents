"""Build the closed Lean data certificates separately. Every output .olean is checked from source."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import sys,time,subprocess as sp,os,shutil,json,hashlib
from build import levels,header,block,root
base=root/'certified'
def batches(rows):
    batch=[];size=0
    for r in rows:
        if batch and (size+r[1] > (126<<20) or len(batch)>=256):
            yield batch
            batch=[];size=0
        batch.append(r);size+=r[1]
    if batch: yield batch
def generate():
    jobs=[];manifest={}
    for i,rows in levels():
        ab=[]
        for idx,batch in enumerate(batches(rows)):
            name=f'H16Batch{i:03}_{idx:02}'
            entry=f'rows{i:03}_{idx:02}'
            code=header()+block(entry,batch)+'\nend H16Data\n'
            f=base/(name+'.lean')
            if f.exists():assert f.read_text()==code
            else:f.write_text(code)
            jobs.append([name,entry,i,len(batch),sum(r[1] for r in batch),hashlib.sha256(code.encode()).hexdigest()])
            ab.append([name,entry])
        manifest[i]=ab
    (root/'jobs.json').write_text(json.dumps(jobs))
    (root/'layers.json').write_text(json.dumps(manifest))
    print(len(jobs),'batches',sum(x[3] for x in jobs),'parents',sum(x[4] for x in jobs),'bytes',flush=True)
def leanfile(job,lean):
    name,entry,depth,count,size,sha=job
    f=base/(name+'.lean');o=base/(name+'.olean')
    assert hashlib.sha256(f.read_bytes()).hexdigest()==sha
    log=base/(name+'.log')
    stamp=base/(name+'.ok')
    fingerprint=hashlib.sha256((base/'HarshadSweep.lean').read_bytes()+f.read_bytes()).hexdigest()
    if stamp.exists():
        assert stamp.read_text()==fingerprint and o.exists()
        return (name,'checked',0,0,'')
    t=time.monotonic()
    with log.open('w') as out:
        cmd=['/usr/bin/time','-f','%U %S %e %M',lean,'-j1','-o',o.name,f.name]
        p=sp.run(cmd,stdout=out,stderr=sp.STDOUT,env={**os.environ,'LEAN_PATH':str(base)},cwd=base)
    el=time.monotonic()-t
    if p.returncode==0 and o.exists():stamp.write_text(fingerprint)
    return name,p.returncode,count,round(el,3),log.read_text().strip().splitlines()[-1][:88]
def main():
    if sys.argv[1]=='generate':return generate()
    jobs=json.loads((root/'jobs.json').read_text())
    lean=str(Path(sys.argv[2]).resolve())
    assert (base/'HarshadSweep.olean').exists()
    if sys.argv[1]=='test':
        jobs=[j for j in jobs if j[0] in ('H16Batch002_00','H16Batch150_00','H16Batch500_00','H16Batch850_00','H16Batch926_00')]
    assert sys.argv[1] in ('test','run')
    threads=int(sys.argv[3])
    assert 1<=threads<=10
    start=time.monotonic()
    # Start long batches early to balance load at the end.
    jobs.sort(key=lambda x:-x[4])
    print(len(jobs),'scheduled',flush=True)
    success=0;failed=0
    with ThreadPoolExecutor(max_workers=threads) as ex:
        tasks=[ex.submit(leanfile,j,lean) for j in jobs]
        for i,t in enumerate(as_completed(tasks)):
            if t.cancelled():continue
            result=t.result()
            if result[1] not in (0,'checked'):failed+=1
            else:success+=1
            print(round(time.monotonic()-start,1),success,failed,*result,flush=True)
            if failed>=3:
                for u in tasks:u.cancel()
    if failed:sys.exit(1)
if __name__=='__main__':main()

