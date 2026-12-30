"""Compare all 19 hypergeometric evaluations with an optional checkout of Pi Atlas."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

from read_certificates import setup, weights

# C in the manuscript normalization C/pi^2, in the order (+, -) when paired.
CONSTANTS = {
    'A': (256,),
    'E': (-3092376453120, 3092376453120),
    'G': (3242591731706757120, 3242591731706757120),
    'J': (-56998682783907840, 18999560927969280),
    'K_minus': (13212057600,),
    'M': (-612018696179906019695001600, 4284130873259342137865011200),
    'N': (4085665581950513971200, -12256996745851541913600),
    'O': (2**70 * 3**6 * 5**2 * 7,),
    'T24a': (2**57 * 3**3 * 5**2,),
}


def csv(items):
    return ','.join(map(str, items))


def kernel(A, U):
    a, b = sorted(map(Q, A)), sorted(Q(v)+1 for v in U)
    assert len(a) == len(b)+5
    return dict(A=csv(a), B=csv(b), order=len(a), degree=len(a)-3)


def evaluations():
    import linear_pair
    import mn_wz
    import mn2_wz

    for label, constants in CONSTANTS.items():
        A, U, (r, s), _ = setup(label)
        x, y = weights(label)
        for j, c in enumerate(constants):
            sign = (-1)**j
            # K- and O- are tabulated directly, using the displayed sqrt(2).
            key = {'K_minus': 'K-', 'O': 'O-'}.get(label, label)
            if len(constants) == 2:
                key += '+-'[j]
            yield dict(id=key, **kernel(A, U), P=csv(x), P1=csv(sign*t for t in y),
                       radicand=2, qParts=[str(r), str(sign*s)], constant=[str(c), 1])

    for key, module, b, d in [('W1', linear_pair, 1, 2), ('W2', linear_pair, 2, 2),
                              ('T0', linear_pair, 3, 2), ('MN1', mn_wz, 5, 1),
                              ('MN2', mn2_wz, 4, 1)]:
        v = module.generate(1, b, True)
        yield dict(id=key, **kernel(v['A'], v['U']), P=csv(v['P']), q=v['q'],
                   constant=[v['C'], d], step=[1, b])


def read(path, name):
    key, body = path.read_text(encoding='utf8').strip().split('=', 1)
    assert key.strip() == 'window.'+name and body.endswith(';')
    rows = json.loads(body[:-1])
    assert len({r['id'] for r in rows}) == len(rows)
    return {r['id']: r for r in rows}


def compare(atlas):
    main = read(atlas/'pi2-data.js', 'PI_SQUARED')
    other = read(atlas/'pi2-more.js', 'PI_MORE')
    assert set(other) == {'W1', 'W2', 'T0', 'T24a', 'MN1', 'MN2'}
    assert main.keys().isdisjoint(other)
    checked = set()
    for item in evaluations():
        key = item['id']
        row = other[key] if key in other else main[key]
        assert row['proved'] and key not in checked
        for field, expected in item.items():
            assert row[field] == expected, (key, field, row[field], expected)
        checked.add(key)
    assert other.keys() <= checked and len(checked) == 19
    print('Exact match for 13 original entries and 6 additional evaluations.')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('Run python check_atlas.py PATH_TO_ATLAS with assertions enabled.')
    compare(Path(sys.argv[1]))
