#!/usr/bin/env python3
"""Compiles every file of a folder in a fresh copy, in dependency order, and repeats each proof with leanchecker.
usage: check_lean.py PROJECT SOURCE OUTPUT [jobs]      PROJECT: a Lean 4.29.1 project with Mathlib 5e932f97dd25 already built"""
import concurrent.futures as cf,glob,os,re,shutil,subprocess,sys,time
r,o,d=map(os.path.abspath,sys.argv[1:4]);J=int(sys.argv[4]) if len(sys.argv)>4 else 2
shutil.copytree(o,d);os.chdir(d);TC=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.29.1')
env=dict(os.environ,LEAN_PATH=':'.join([d]+glob.glob(r+'/.lake/packages/*/.lake/build/lib/lean')+[r+'/.lake/build/lib/lean']),LEAN_SYSROOT=TC,PATH=TC+'/bin:'+os.environ['PATH'])
M={f[:-5].replace('/','.'):f for f in glob.glob('**/*.lean',recursive=True)}
D={m:[x for x in re.findall(r'(?m)^(?:public )?import (\S+)',open(f).read()) if x in M] for m,f in M.items()}
hecho,mal={},[]
def uno(m):
    f=M[m];t=time.time();q=subprocess.run([TC+'/bin/lean','-j2','-M6000','-o',f[:-5]+'.olean',f],env=env,capture_output=True,text=True);s=q.stdout+q.stderr;a=time.time()-t;t=time.time()
    k=subprocess.run([TC+'/bin/leanchecker',m],env=env,capture_output=True,text=True) if q.returncode==0 else None
    ax=set(re.findall(r'depends on axioms: \[([^\]]*)\]',s.replace('\n',' ')));ok=q.returncode==0 and k.returncode==0 and 'error' not in s and 'sorry' not in s and all(set(re.split(r',\s*',x))<={'propext','Classical.choice','Quot.sound'} for x in ax)
    open(f[:-5]+'.log','w').write(s+(k.stdout+k.stderr if k else ''));return m,ok,a,time.time()-t,s[-300:] if not ok else ''
with cf.ThreadPoolExecutor(J) as ex:
    ab,esp={},set(M)
    while esp or ab:
        for m in sorted(esp):
            if all(hecho.get(x) for x in D[m]):ab[ex.submit(uno,m)]=m;esp.discard(m)
        if not ab:print('not compiled, broken dependency:',sorted(esp));break
        for q in cf.wait(ab,return_when=cf.FIRST_COMPLETED)[0]:
            ab.pop(q);m,ok,a,b,s=q.result();hecho[m]=ok;print(f'{m}: {"ok" if ok else "FAILED"} · {a:.0f} s + {b:.0f} s {s}',flush=True)
print(sum(hecho.values()),'of',len(M),'modules valid (compiler and leanchecker, only the three usual axioms)');sys.exit(sum(hecho.values())!=len(M))
