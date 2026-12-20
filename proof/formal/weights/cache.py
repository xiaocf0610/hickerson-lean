"""Regenerate only the products in WeightsData.lean.

Every entry is separately verified by the Lean kernel. The generator can
be run with --check to confirm that the stored products are reproducible.
"""
import argparse
import math
from pathlib import Path

TARGET = Path(__file__).resolve().parents[1] / "Hickerson" / "WeightsData.lean"


def table(lo=1, hi=200, indent="  "):
    """Balanced tree for a logarithmic number of comparisons in the kernel."""
    if lo == hi:
        values = range(200 * (lo - 1) + 1, 200 * lo + 1)
        product = math.prod(x for x in values if math.gcd(x, math.factorial(min(200, x - 1))) == 1)
        return indent + str(product)
    mid = (lo + hi) // 2
    left = table(lo, mid, indent + "  ").lstrip()
    right = table(mid + 1, hi, indent + "  ").lstrip()
    return f"{indent}cond (i.ble {mid})\n{indent}  ({left})\n{indent}  ({right})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = TARGET.read_text(encoding="utf-8")
    header = "private def cache (i : Nat) : Nat :=\n"
    start = source.index(header) + len(header)
    end = source.index("\n\nprivate def verify", start)
    result = source[:start] + table() + source[end:]
    if source == result:
        print("All 200 cached products match")
    elif args.check:
        raise SystemExit("The cached products differ")
    else:
        TARGET.write_text(result, encoding="utf-8")


if __name__ == "__main__":
    main()
