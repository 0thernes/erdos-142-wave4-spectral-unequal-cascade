"""Check the release source bundle and the specific Lean reports used by this study."""
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / 'lean'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check_reports(output, expected):
    names = []
    for line in re.sub(r",\s*\n\s*", ", ", output.strip()).splitlines():
        report = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",
            line.strip())
        if report is None:
            raise ValueError(f'Unexpected Lean output {line!r}')
        name, axioms = report.groups()
        if axioms and not {a.strip() for a in axioms.split(',')} <= ALLOWED:
            raise ValueError(f'Unexpected dependency of {name} in {axioms}')
        names.append(name)
    if not names or len(names) != len(set(names)) or names != expected:
        raise ValueError('Missing, duplicate or reordered Lean reports')


def check_bundle():
    paper = ROOT / 'paper'
    expected = {'main.tex', 'references.bib'}
    expected.update(f'figures/{p.name}' for p in (paper / 'figures').glob('*.png'))
    if len(expected) != 5:
        raise ValueError('Check the three figure inputs')
    with tarfile.open(ROOT / 'dist/arxiv_submission.tar.gz', 'r:gz') as archive:
        members = archive.getmembers()
        if len(members) != len(expected) or {m.name for m in members} != expected:
            raise ValueError('Source archive membership mismatch')
        for m in members:
            src = (paper / m.name).read_bytes()
            if not m.isfile() or m.size != len(src) or archive.extractfile(m).read() != src:
                raise ValueError(f'Archive does not match {m.name}')
    if (paper / 'main.pdf').read_bytes() != (
            ROOT / 'dist/Donahue_2026_wave4_spectral_unequal_cascade.pdf').read_bytes():
        raise ValueError('The two paper files differ')
    print('All five paper inputs match the archive. Both PDF copies agree.')


def main():
    check_bundle()
    audit = (LEAN / 'VerifyAxioms.lean').read_text('utf8')
    expected = re.findall(r'^#print axioms ([\w.]+)$', audit, re.M)
    if len(expected) != 35 or len(set(expected)) != 35:
        raise ValueError('Review the 35-declaration inventory')
    subprocess.run(['lake', 'build'], cwd=LEAN, check=True)
    res = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', 'VerifyAxioms.lean'],
                         cwd=LEAN, encoding='utf8', capture_output=True)
    print(res.stdout, end='')
    if res.stderr.strip():
        raise RuntimeError(res.stderr)
    res.check_returncode()
    check_reports(res.stdout, expected)
    print('Verified the dependencies of all 35 listed declarations.')
    extra = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', 'Comparison.lean'],
                           cwd=LEAN, encoding='utf8', capture_output=True)
    print(extra.stdout, end='')
    if extra.stderr.strip():
        raise RuntimeError(extra.stderr)
    extra.check_returncode()
    check_reports(extra.stdout, ['Wave4Spectral.Comparison.mixed_k32_rational_tests'])
    print('Verified the separate numerical comparison report.')


if __name__ == '__main__':
    main()
