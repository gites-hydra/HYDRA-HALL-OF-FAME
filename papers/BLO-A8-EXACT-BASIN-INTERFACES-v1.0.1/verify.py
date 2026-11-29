"""Reproduce fixed-cohort certificates; never execute with python -O."""
import argparse, hashlib, json, os, pathlib, platform, subprocess, sys, time
if not __debug__: raise RuntimeError('Assertions must remain enabled')
root=pathlib.Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',required=True,help='New output directory outside package')
parser.add_argument('--integrity-only',action='store_true')
args=parser.parse_args()
out=pathlib.Path(args.output).resolve()
if root==out or root in out.parents:raise SystemExit('Output must be outside the package')
manifest=json.loads((root/'MANIFEST.json').read_text('utf8'))
def verify():
    entries=manifest['entries']
    assert len({e['path'] for e in entries})==len(entries)
    for e in entries:
        f=(root/e['path']).resolve()
        assert root in f.parents and f.is_file()
        assert f.stat().st_size==e['bytes'] and hashlib.sha256(f.read_bytes()).hexdigest()==e['sha256'], e['path']
    actual={f.relative_to(root).as_posix() for f in root.rglob('*') if f.is_file()}
    assert actual=={e['path'] for e in entries}|{'MANIFEST.json'}, ('unexpected or missing package files',actual)
    return len(entries)
n=verify()
out.mkdir(parents=True,exist_ok=False)
env=dict(os.environ);env['PYTHONDONTWRITEBYTECODE']='1'
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS'):env[k]='1'
start=time.monotonic()
status={'manifest_entries':n,'python':sys.version,'platform':platform.platform(),'mode':'integrity' if args.integrity_only else 'fixed-cohort replay'}
if not args.integrity_only:
    import numpy as np
    if np.__version__!='2.3.5':raise RuntimeError('Use numpy==2.3.5; numerical replay is environment-sensitive')
    status['numpy']=np.__version__
    rows=json.loads((root/'data/models/TEST-INDEX-MAPPING.json').read_text('utf8'))['rows']
    keys={(v['seed'],v['test_index']) for v in rows}
    cohort=json.loads((root/'data/p0/cohort.json').read_text('utf8'))['records']
    assert len(rows)==len(keys)==12 and keys=={(int(v['seed']),int(v['test_index'])) for v in cohort}
    seen=set()
    for bank in sorted((root/'data/models').glob('S*/BANKS.npz')):
        seed=int(bank.parent.name[1:]); rr=[v for v in rows if v['seed']==seed]
        with np.load(bank,allow_pickle=False) as z:
            x=z['test_x']; assert z.files==['test_x'] and x.shape==(len(rr),32) and x.dtype==np.int8
            assert {v['stored_row'] for v in rr}==set(range(len(rr)))
            for v in rr:
                assert hashlib.sha256(x[v['stored_row']].tobytes()).hexdigest()==v['raw_sha256']
                seen.add((seed,v['test_index']))
    assert seen==keys
    status['test_rows']=len(rows)

    for script in ('audit_replay.py','audit_geometry.py'):
        r=subprocess.run([sys.executable,'-B','-X','utf8',str(root/'code'/script),str(out)],cwd=out,env=env,capture_output=True,text=True,encoding='utf8')
        (out/(script+'.log')).write_text(r.stdout+'\nSTDERR\n'+r.stderr,encoding='utf8')
        if r.returncode:raise RuntimeError(script+' failed; see output log')
    for name in ('04-A7-P0-INDEPENDENT-RESULTS.json','05-A7-P1-INDEPENDENT-RESULTS.json','06-RGEO-INDEPENDENT-RESULTS.json'):
        assert json.loads((out/name).read_text('utf8'))==json.loads((root/'expected'/name).read_text('utf8')),name
    status['expected_json_match']=3
assert verify()==n
status.update(status='PASS',elapsed_seconds=time.monotonic()-start)
(out/'verification.json').write_text(json.dumps(status,indent=2)+'\n',encoding='utf8')
print(json.dumps(status,indent=2))
