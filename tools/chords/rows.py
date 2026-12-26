"""Print the first 21 rows of the certified CSV table as LaTeX."""
from pathlib import Path
from csv import reader
def render():
    with Path(__file__).with_name('chords.csv').open() as f:
        rows = list(reader(f))[1:]
    for d,r,n,l,b in rows:
        d = int(d)
        if d>62:
            break
        if d in (20,25,40):
            yield r'\midrule'
        yield '&'.join([str(d),r]+[format(int(x),',') for x in (n,l,b)])+r'\\'
if __name__=='__main__':
    print('\n'.join(render()))


def applications():
    base = Path(__file__).resolve().parent.parent
    with (base/'multiple'/'layers.csv').open() as f:
        counts = {(int(d), int(s)): int(b) for d,s,_,_,_,b in list(reader(f))[1:]}
    with (base/'illumination'/'illumination.csv').open() as f:
        for d,_,_,_,ill,lim in list(reader(f))[1:]:
            values = [counts[int(d),s] for s in (2,3,10,100)]+[int(ill)]
            ratio = f'{int(lim)//1000}.{int(lim)%1000:03d}'
            yield '&'.join([d]+[format(x,',') for x in values]+[ratio])+r'\\'
