"""Choose rectangles using the submitted plane tables.

This search can be changed freely. Only Lean's plane inequalities and
rectangle proofs are used by the resulting BandCover theorems.
"""
import sys
from bisect import bisect_right
from json import loads
from pathlib import Path

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[2]
verification = root / "output/submission/verification"
sys.path.insert(0, str(verification))
import large


def cover(data, d, L, H, jobs):
    primes, floors, val, c2, c3, planes = data

    def extend(z):
        return primes[bisect_right(primes, z)] - 1

    f = {p: val[p][d - 1] for p in val}
    mass = 1024 * d * ((L - d + 1).bit_length() - 1)
    h = H.bit_length()
    cap = bisect_right(floors, d * h) - 1
    M = extend(cap)
    X, Y = h - 1 + f[2], large.lg3(H) + f[3]
    rows = []
    cuts = {1, X + 1}
    restrictions = {}
    for idx, job in enumerate(jobs):
        pp = dict(job)
        a, b = pp[2] + f[2], pp[3] + f[3]
        if 1 < a <= X:
            cuts.add(a)
        tests = []
        for p, e in job:
            if p <= 3:
                continue
            if (p, e) not in restrictions:
                t = e + f[p] - 1
                k = bisect_right(val[p], t, hi=cap + 1) - 1
                R = extend(k)
                restrictions[p, e] = [
                    (A, B, mass - 1 - C[R] * t, C[R], R, p, e, j)
                    for j, (A, B, C) in enumerate(planes[p])
                ]
            tests.append(restrictions[p, e])
        rows.append((a, b, tests, idx))

    out = []
    left = 1
    for cut in sorted(cuts)[1:]:
        x = cut - 1
        low = max(0, large.ceildiv(mass - 1024 * x, c3[M]))
        high = min(x, Y)
        chosen = []
        if c2[M] * x >= mass and low <= high:
            intervals = []
            for a, b, tests, idx in rows:
                if a > x or b > high:
                    continue
                top = high
                for options in tests:
                    end = -1
                    for A, B, rhs, *_ in options:
                        free = rhs - A * x
                        if free >= 0:
                            end = max(end, free // B if B else high)
                    top = min(top, end)
                    if top < b:
                        break
                if top >= b:
                    intervals.append((b, top, idx))

            # Only retain a chain of jobs whose rectangles cover the slice.
            first = low
            while first <= high:
                y, idx = max((r, i) for l, r, i in intervals if l <= first)
                assert first <= y
                a, b, tests, _ = rows[idx]
                assert a <= left and b <= first
                cert = []
                for opts in tests:
                    selected = next(o for o in opts if o[0] * x + o[1] * y <= o[2])
                    A, B, _, C, R, p, e, j = selected
                    cert.append((p, e, j, A, B, C, R))
                chosen.append((idx, y, cert))
                first = y + 1
        out.append((x, low, chosen))
        left = cut
    return h, Y - f[3], M, c2[M], c3[M], out


def bands(data):
    L = 97528
    records = (verification / "bands.jsonl").read_text(encoding="ascii").splitlines()
    for i, line in enumerate(records):
        d, k, jobs = loads(line)
        H = (1 << k) - 1 if k else large.LAST
        yield i, d, L, H, jobs, cover(data, d, L, H, jobs)
        L = 97528 if not k else H + 1
