"""Run the exact arithmetic and compare the printed LaTeX tables."""
from pathlib import Path
from csv import reader
from subprocess import run
import sys

sys.dont_write_bytecode = True
base = Path(__file__).resolve().parent
sys.path.insert(0,str(base/'chords'))
from rows import applications, render


def records(relative_path):
    with (base/relative_path).open() as f:
        return [tuple(map(int,line)) for line in list(reader(f))[1:]]


def main():
    if not __debug__:
        raise SystemExit('Run without -O.')
    for script in ('chords/certify.py','multiple/verify.py','illumination/verify.py',
                   'small/check_cap.py'):
        run([sys.executable, '-B', script], cwd=base, check=True)
    tex = (base.parent/'paper'/'borsuk.tex').read_text()
    for label, generate in [('bounds',render),('apps',applications)]:
        table = tex.split(r'\label{tab:' + label + '}', 1)[1].split(r'\end{tabular}', 1)[0]
        actual = table.split(r'\midrule', 1)[1].split(r'\bottomrule', 1)[0].strip()
        assert list(generate()) == actual.splitlines(), label
    # Pullagurla, section 7 of the PDF at Zenodo 24734223.
    # Separate checks for multiple covers and the limiting coefficient
    # against that paper's Table 1 appear in the corresponding verifiers.
    comparison = dict(enumerate([4063,5666,7819,10623,14485,19499,26117,
                                  34991,46514,61206,80257],14))
    ordinary = {d:n for d,_,_,_,n in records('chords/chords.csv')}
    illumination = {d:n for d,_,_,_,n,_ in records('illumination/illumination.csv')}
    assert set(illumination) == set(comparison)
    assert all(max(ordinary[d],illumination[d])<n for d,n in comparison.items())
    print('Both LaTeX tables match. All 77 comparisons in dimensions 14–24 passed.')


if __name__ == '__main__':
    main()
