"""Render the two manuscript tables from the same certificate inputs."""
from csv import DictReader
from pathlib import Path


def records():
    with Path(__file__).with_name('chords.csv').open() as f:
        yield from DictReader(f)


def render():
    for row in records():
        d = int(row['dimension'])
        if row['kind'] != '1' or d > 62:
            continue
        if d in (20, 25, 40):
            yield r'\midrule'
        n, bound = int(row['trials']), int(row['bound'])
        values = [str(d), row['radius_times_1e8'], f'{n:,}', f'{bound-n-1:,}', f'{bound:,}']
        yield '&'.join(values) + r'\\'


def applications():
    counts = {(int(row['dimension']), row['kind']): int(row['bound']) for row in records()}
    for d in range(14, 25):
        values = [f'{counts[d,k]:,}' for k in ('2','3','10','100','light')]
        lim = counts[d,'limit']
        yield '&'.join([str(d), *values, f'{lim//1000}.{lim%1000:03d}']) + r'\\'


def parameters():
    """Certificate inputs not already printed in the two main tables."""
    data = {(int(r['dimension']), r['kind']): r for r in records()}
    for d in range(14, 32):
        r = data[d, '1']
        tail = ['','']
        if d <= 24:
            z = data[d, 'limit']
            tail = [z['alpha_units'], z['R_units']]
        yield '&'.join([str(d), r['alpha_units'], r['R_units'], *tail]) + r'\\'
    for k in ('2', '3', '10', '100', 'light'):
        for d in range(14, 25):
            r = data[d, k]
            values = [r[x] for x in ('radius_times_1e8', 'alpha_units', 'R_units', 'trials')]
            yield '&'.join([str(d), *values]) + r'\\'


if __name__ == '__main__':
    print(*render(), '', *applications(), '', *parameters(), sep='\n')
