"""Verifica una extensión universal desde 1664 mediante cinco certificados retargeteados."""
from pathlib import Path
from argparse import ArgumentParser
from contextlib import nullcontext
from fractions import Fraction as F
from hashlib import sha256
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import json, os, re, shutil, subprocess, sys, zipfile

def extract(p,d):
    d.mkdir(exist_ok=True)
    with zipfile.ZipFile(p) as z:
        for x in z.infolist():
            q=(d/x.filename).resolve()
            assert q.is_relative_to(d.resolve()) and (x.external_attr>>28)!=10
            z.extract(x,d)

def main(z,N,work_directory=None):
    H=1663
    assert 1600<=N<=H
    assert __debug__
    assert sha256(z.read_bytes()).hexdigest()=='9eba475741855e4a2f908f8d7844b966e9fc62b35adac70501c3444fc96e7364'
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    env.pop('PYTHONPATH',None); env.pop('PYTHONOPTIMIZE',None)
    def run(*args):
        return subprocess.check_output([sys.executable,'-B',*map(str,args)],env=env,text=True)
    if work_directory is not None:
        work_directory.mkdir()
    with (TemporaryDirectory() if work_directory is None else nullcontext(work_directory)) as d:
        w=Path(d)
        def stage(n,p):
            h=w/str(n);extract(p,h);return h
        a4=stage(1664,z)
        assert all(sha256((a4/p).read_bytes()).hexdigest()==h for h,p in (l.split('  ',1) for l in (a4/'SHA256SUMS').read_text().splitlines()))
        a3=stage(1728,a4/'Tuza_split_1728_autonomo.zip')
        a2=stage(1792,a3/'Tuza_split_1792_autonomo.zip')
        a1=stage(1920,a2/'Tuza_split_1920_autonomo.zip')
        pa=stage(2000,a1/'Tuza_split_2000_autonomo.zip')
        kit=stage('kit',pa/'suplemento.zip')
        p48=stage(2048,pa/'Tuza_split_2048_autonomo.zip')
        p76=stage(2176,p48/'Tuza_split_2176_autonomo.zip')
        base=stage(2304,p76/'Tuza_split_2304_autonomo.zip')
        live=w/'nueva';live.mkdir();tables=live/'tablas';tables.mkdir()
        for fol in ['primario9','auditoria9','precio','datos']:
            for src in [base,kit,a1,a2,a3,a4]:
                if (src/fol).exists():shutil.copytree(src/fol,live/fol,dirs_exist_ok=True)
        nd=live/'datos'; cat=base/'referencia/filas/empaquetamientos.json'
        a=kit/'aritmetica';mu=stage('mu',a/'muestreo.zip');g=stage('diseno',a/'diseno.zip')
        g0=stage('designbase',g/'Tuza_split_lema_diseno_9839.zip')
        shutil.copy2(a1/'tablas_diseno.py',g/'tablas_diseno.py')
        S=w/'S.npy'; matrix=w/'matriz.npy';cycles=w/'ciclos.npz'
        coef=tables/f'coef_{N}_{H}.npy'; second=w/'segundo.npy'
        for cmd in [(g/'tablas_diseno.py',g0,S,N,H),(mu/'columnas.py',base,matrix),(mu/'lector_ciclos.py',nd,cat,cycles),
                    (mu/'cotejar.py',cycles,matrix),(a/'coeficientes.py',matrix,S,N,H,coef),
                    (a/'orden_ind.py',cycles,S,N,H,second)]:
            print(run(*cmd),end='',flush=True)
        assert coef.read_bytes()==second.read_bytes()
        frontera=run(a4/'frontera.py',N,H).split()
        assert frontera[:3]==['FRONTERA',str(N),str(H)]
        roof=F(frontera[3])
        objetivos=json.loads((a4/'indice.json').read_text())['objetivos']
        assert all(any(lo<=n<=hi and F(y)>=F(17,250) for lo,hi,y in objetivos) for n in range(N,H+1))
        def check(src,key):
            j=json.loads((src/'datos'/f'{key}.json').read_text())
            j['N']=N;j['Nmax']=j['hasta_orden']=H;j['region'][3]='1'
            if key=='paso04':j['region'][1]=str(roof)
            assert j['retorno_un_paso'] and 'franja_x' not in j
            for _,t in j['terms']:
                if t[0]=='entero9rango':t[1]=H
            out=w/key;out.mkdir()
            for f in nd.iterdir():
                if f.is_file():
                    try:os.link(f,out/f.name)
                    except PermissionError:shutil.copyfile(f,out/f.name)
            for f in (src/'perfiles'/key).glob('*.json'):
                (out/f.name).unlink(missing_ok=True);shutil.copyfile(f,out/f.name)
            p=out/'test.json';p.write_text(json.dumps(j,separators=(',',':')))
            p1=run(live/'primario9/primario9.py',live/'precio',base/'referencia',out,p)
            p2=run(live/'auditoria9/leer.py',live/'precio',cat,p,'--cola','--peso-catalogo')
            m=F(re.search(r'^MARGEN (\S+)',p1,re.M)[1])
            assert m>0 and m==F(re.search(r'^COTA (\S+)',p2,re.M)[1])
            assert '1098672 comparaciones' in p1
            return (*map(F,j['region'][:2]),m)
        floor=F(17,250)
        with ThreadPoolExecutor(2) as pool:
            jobs=[pool.submit(check,src,key) for src,key in [(a3,'pieza04'),(a4,'paso01'),(a4,'paso02'),(a4,'paso03'),(a4,'paso04')]]
            for j in jobs:
                lo,hi,m=j.result()
                assert lo==floor and hi>lo; floor=hi
                print('DOBLE PASS',lo,hi,m,flush=True)
        assert floor==roof
        print(f'PASS universal desde {N}',flush=True)

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('order',type=int)
    parser.add_argument('--work-directory',type=Path,help='Directorio nuevo donde conservar las tablas y entradas reconstruidas.')
    args=parser.parse_args()
    main(args.archive.resolve(),args.order,None if args.work_directory is None else args.work_directory.resolve())
