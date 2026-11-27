# prints Zaitsev modules in dependency (topological) order
import re,os,sys
root=os.path.dirname(os.path.abspath(__file__))+'/..'
mods={}
for dp,_,fs in os.walk(root+'/Zaitsev'):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(dp,f); m=os.path.relpath(p,root)[:-5].replace('/','.')
            mods[m]=[l.split()[1] for l in open(p) if l.startswith('import Zaitsev')]
out=[];seen=set()
def go(m):
    if m in seen: return
    seen.add(m)
    for d in mods.get(m,[]): go(d)
    out.append(m)
for m in sorted(mods): go(m)
print('\n'.join(out))
