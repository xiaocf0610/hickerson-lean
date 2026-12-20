"""Inspect the 4.34.1 build logs and check the correspondence to bands.jsonl.

This is a reporting aid. The mathematical proofs use only Lean.
"""
from __future__ import annotations

import argparse
from pathlib import Path

from generate import FORMAL, bands, bridge, endpoints, module, powers, slices


def require(test, what):
    if not test:
        raise ValueError(what)


def compiled(build: Path, name: str):
    for suffix in ['.olean', '.stamp', '.log']:
        path = build / (name+suffix)
        require(path.is_file(), f'File missing: {path}')
    return (build / (name+'.log')).read_text(encoding='utf8').splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--available', action='store_true',
                        help='Inspect completed slices during an ongoing build.')
    partial = parser.parse_args().available
    records = list(bands())
    build = FORMAL / '.build34/Hickerson'
    sources = FORMAL / 'Hickerson'
    require(len(records) == 2549, 'Unexpected number of bands')
    require([i for sl in slices().values() for i in sl] == list(range(2549)), 'Slice coverage')
    counts = [0, 0, 0]
    for start, group in slices().items():
        name = module(start)
        if partial and not (build / (name + '.stamp')).exists():
            continue
        source = (sources / (name + '.lean')).read_text(encoding='utf8')
        lines = compiled(build, name)
        expected = [f"'Hickerson.Residue.pass_{i}' does not depend on any axioms" for i in group]
        require(lines == expected, f'{name} axiom listing')
        jobs_seen = halves_seen = 0
        for i in group:
            _, d, L, H, M, jobs = records[i]
            lists = ',\n    '.join(map(powers, jobs))
            lo, hi = endpoints(L,H)
            decl = f'def jobs_{i} : List (List (Nat × Nat)) := [\n    {lists}]'
            require(decl in source, f'Job list {i}')
            ts = [f'Pass {d} {lo} {hi} {M} jobs_{i}', f'Split {d} {M} jobs_{i} {lo} {hi}']
            require(any(f'theorem pass_{i} : {t} := by' in source for t in ts), f'Band {i}')
            jobs_seen += len(jobs)
            halves_seen += sum(d**(len(j)//2)+d**((len(j)+1)//2) for j in jobs)
        print(f'{name:16} {len(group):4} bands  {jobs_seen:4} jobs  {halves_seen:8} half sums')
        counts[0] += len(group)
        counts[1] += jobs_seen
        counts[2] += halves_seen
    print(f'Checked {counts[0]} bands, {counts[1]} jobs, {counts[2]} half sums')
    if not partial:
        require(counts == [2549,17819,11627502], 'Total counts')
        require((sources/'ResidueAll.lean').read_text(encoding='utf8') == ''.join(bridge(slices())),
                'Unexpected bridge contents')
        for name in ['ResidueCore', 'Residue', 'ResidueSplitCore', 'ResidueSplit', 'ResidueAll']:
            require(not compiled(build,name), f'Unexpected diagnostics in {name}')
        print('All arithmetic checks are axiom-free. All 2549 BandReject conclusions compiled.')


if __name__ == '__main__':
    main()
