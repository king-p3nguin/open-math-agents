from pathlib import Path
import sys,math,itertools,statistics
root=Path(__file__).absolute().parent
def levels():
    xs=[1]
    def read():
        with (root/'edges.tsv').open() as f:
            for line in f:yield tuple(map(int,line.split()))
    for i,it in itertools.groupby(read(),lambda p:p[0]):
        edges={x:[] for x in xs}
        orig=sorted(xs)
        for h,j,k,e in it:
            assert h==i
            if i==1:continue
            x=orig[j]
            assert k%15==6 and (x*k)%(16**e)==0
            edges[x].append((k//15,e))
        if i==1:
            xs=[6,11]
            continue
        rows=[];nxt=[]
        for x in xs:
            L=(x.bit_length()+3)//4
            count=(L+6+127)//128
            d=(count*128-1).bit_length()
            assert d>=7 and d<=12 and x%15 in (6,11)
            cr=[]
            for j,e in edges[x]:
                y=x*(15*j+6)>>(4*e)
                assert y%16!=0
                nxt.append(y)
                cr.append(f'({j},{e})')
            rows.append((f'⟨0x{x:x},{d},{count},[{",".join(cr)}]⟩',count*(64<<d),d))
        assert len(nxt)==len(set(nxt))
        yield i,rows
        xs=nxt
    assert len(xs)==1 and xs[0]==int((root/'endpoints.txt').read_text(),16)
def header():return 'import HarshadSweep\n\nopen HarshadSweep\nnamespace H16Data\n'
def block(name,rows,cap=75000000):
    data=',\n  '.join(r[0] for r in rows)
    return (f'\ndef {name} : List Row := [\n  {data}]\n\nset_option maxRecDepth 12000 in\n'
         f'set_option maxHeartbeats {cap} in\ntheorem {name}_ok : verify {name} = true := by decide +kernel\n')
def probe():
    total=0
    for i,rows in levels():
        total+=sum(r[1] for r in rows)
        if i in (2,75,150,300,500,550,850,925):
            size=0;n=0
            for row in rows:
                if size+row[1]>(10<<20):break
                n+=1;size+=row[1]
            print(i,n,size,rows[0][-1])
            code=header()+block(f'probe{i}',rows[:n])+'\nend H16Data\n'
            (root/f'certified/Test{i}.lean').write_text(code)
    print('Total product GiB',total/2**30)
if __name__=='__main__':probe()

