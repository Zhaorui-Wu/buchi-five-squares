from pathlib import Path
import hashlib, sys, subprocess
if not __debug__:
 raise SystemExit("Run without -O: the controls use assertions.")
root=Path(__file__).resolve().parents[1]
rows=[r.split('  ',1) for r in (root/'SHA256SUMS').read_text().splitlines() if r]
for h,k in rows:
 p=root/k
 assert root in p.resolve().parents and hashlib.sha256(p.read_bytes()).hexdigest()==h,k
print('PASS: all',len(rows),'manifest members match.')
if '--replay' in sys.argv:
 for e in sorted(Path(__file__).parent.glob('*.expected.txt')):
  s=e.with_name(e.name[:-13]+'.py')
  run=subprocess.run([sys.executable,'-X','utf8','-B',str(s)],capture_output=True,check=True)
  assert run.stdout.strip().splitlines()==e.read_bytes().strip().splitlines(),e.name
  print('PASS:',s.name)
