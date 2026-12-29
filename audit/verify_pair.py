"""Compare submitted Lean, manifest and config bytes with locally checked inputs.
Run from an audit folder alongside inputs.json and verification.json. Takes
an extracted project root as its single argument. No extension code runs.
This checks the correspondence of source file hashes only. A signed or
trusted record, independent rebuild and hosted review are separate steps.
"""
from pathlib import Path
import json,sys,hashlib
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def require(ok,why):
    if not ok:raise ValueError(why)
folder=Path(__file__).resolve().parent
if len(sys.argv)!=2:
    raise SystemExit('usage: python3 verify_pair.py EXTRACTED_PROJECT')
root=Path(sys.argv[1])
v=json.loads((folder/'verification.json').read_text())
require(digest(folder/'inputs.json')==v['inputs_sha256'],'input record digest differs')
i=json.loads((folder/'inputs.json').read_text())
expected={n for n in i if n.endswith('.lean')}
actual={f.relative_to(root).as_posix() for f in root.rglob('*.lean') if not (set(f.relative_to(root).parts)&{'.git','.lake'})}
require(expected==actual,'Lean file inventory differs')
for n in sorted(expected|{'comparator.json','lakefile.toml','lean-toolchain','lake-manifest.json'}):
    require(i[n]==digest(root/n),f'file differs: {n}')
check=v['comparator']
require(check['judgement']=='accepted','local verification did not pass')
summary=check['report']
for k in ('check_axioms','compare_statements'):
    require(summary[k]['judgement']=='success',k)
require(set(summary['kernel_reports'])=={'Lean default','nanoda','con-ron'},'expected three kernel reports')
for k,row in summary['kernel_reports'].items():require(row['judgement']=='success',k)
c=json.loads((root/'comparator.json').read_text())
require(c==v['config'],'wrong comparator config')
for k,value in c.items():require(value==summary['config'][k],f'checker did not use {k}')
print('PASS:',len(actual),'Lean files and 4 configuration files match trusted local source hashes.')
print('Local native comparison reports success on',c['theorem_names'])
print('The external kernel configuration was separate. Build, sandbox and hosted review are not assessed here.')
