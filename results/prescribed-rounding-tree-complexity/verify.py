from pathlib import Path
import contextlib,io,json,runpy
root=Path(__file__).resolve().parent
result={}
for name in ('pure','pure_balanced','normalized','normalized_tree','positive'):
    out=io.StringIO()
    with contextlib.redirect_stdout(out):
        runpy.run_path(str(root/('check_'+name+'.py')),run_name='__main__')
    result[name]=json.loads(out.getvalue())
print(json.dumps(result,sort_keys=True,indent=2))
