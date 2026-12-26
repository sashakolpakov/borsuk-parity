"""Run the exact arithmetic and compare the printed LaTeX tables."""
from pathlib import Path
from csv import reader
from subprocess import run
import sys
import re

sys.dont_write_bytecode = True
base = Path(__file__).resolve().parent
sys.path.insert(0,str(base/'chords'))
from rows import applications, render, parameters


# Pullagurla, Explicit upper bounds for Borsuk numbers in dimension 6 and in
# dimensions 11 to 24, Table 1. The four s-columns in that order.
MULTIPLICITIES = (2, 3, 10, 100)
PREVIOUS = dict(enumerate([
    (4451, 4758, 6434, 20165),
    (6163, 6555, 8713, 26216),
    (8451, 8954, 11746, 34154),
    (11458, 12112, 15726, 44958),
    (15536, 16368, 20953, 57905),
    (20824, 21865, 27677, 74229),
    (27789, 29117, 36481, 95385),
    (37105, 38770, 48102, 122622),
    (49173, 51297, 63100, 157186),
    (64569, 67254, 82183, 201133),
    (84487, 87868, 106704, 256503),
], 14))
# Pullagurla, Theorem 1 with the refinements from Section 4.6, and Table 1.
PRIOR = (4063, 5667, 7825, 10650, 14492, 19528, 26146, 35020, 46542, 61234, 80285)
PRIOR_LIMIT = (70165, 88508, 111457, 140144, 175976, 220701,
               276487, 346027, 432660, 540529, 674768)


def main():
    if not __debug__:
        raise SystemExit('Run without -O.')
    for script in ('chords/certify.py', 'chords/latitude.py', 'small/check_cap.py'):
        run([sys.executable, '-B', script], cwd=base, check=True)
    tex = (base.parent/'paper'/'borsuk.tex').read_text()
    for label, generate in [('bounds',render),('apps',applications)]:
        table = tex.split(r'\label{tab:' + label + '}', 1)[1].split(r'\end{tabular}', 1)[0]
        actual = table.split(r'\midrule', 1)[1].split(r'\bottomrule', 1)[0].strip()
        assert list(generate()) == actual.splitlines(), label
    inputs = tex.split(r'\label{sec:inputs}', 1)[1].split(r'\section*', 1)[0]
    printed = [line for line in inputs.splitlines() if re.match(r'^\d+&', line)]
    assert printed == list(parameters()), "Appendix certificate inputs"
    assert not re.search(r'\\(?:cite|ref)\{v2\}|merged manuscript|companion paper', tex)
    for command, definition in [('ref|eqref', 'label'), ('cite', 'bibitem')]:
        defined = re.findall(r'\\'+definition+r'\{([^}]+)\}', tex)
        assert len(defined) == len(set(defined)), definition
        used = re.findall(r'\\(?:'+command+r')(?:\[[^]]*\])?\{([^}]+)\}', tex)
        missing = {key.strip() for group in used for key in group.split(',')} - set(defined)
        assert not missing, missing
    print('Cross-references and certificate inputs match.')
    # Pullagurla, section 7 of the PDF at Zenodo 24734223.
    comparison = dict(enumerate([4063,5666,7819,10623,14485,19499,26117,
                                  34991,46514,61206,80257],14))
    with (base/'chords/chords.csv').open() as f:
        counts = {(int(d),kind): int(b) for d,kind,*_,b in list(reader(f))[1:]}
    for d, bound in comparison.items():
        assert counts[d,'1'] < bound and counts[d,'light'] < PRIOR[d-14]
        assert counts[d,'limit'] < PRIOR_LIMIT[d-14]
        for s, previous in zip(MULTIPLICITIES, PREVIOUS[d], strict=True):
            assert counts[d,str(s)] < previous
    print('Both LaTeX tables match. All 77 comparisons in dimensions 14–24 passed.')


if __name__ == '__main__':
    main()
