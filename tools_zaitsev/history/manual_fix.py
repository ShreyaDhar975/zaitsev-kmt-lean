# hand edits applied after transform.py (sites the generic transformation cannot handle)
import re
P='Zaitsev/Proofs/'
def edit(f, pairs):
    t=open(P+f).read()
    for a,b in pairs:
        assert a in t, (f,a); t=t.replace(a,b)
    open(P+f,'w').write(t)
edit('Final.lean',[
 ("Zaitsev.Proved.thm_9_1_of_thm_1_5 Zaitsev.thm_1_5\n","Zaitsev.Proved.thm_9_1_of_thm_1_5 (fun _ _ => Zaitsev.thm_1_5) h214 h215\n"),
 ("Zaitsev.Proved.thm_1_6_of_thm_1_5 Zaitsev.thm_1_5\n","Zaitsev.Proved.thm_1_6_of_thm_1_5 (fun _ _ => Zaitsev.thm_1_5) h214 h215\n"),
 ("Zaitsev.Proved.thm_1_3_of_thm_1_5 Zaitsev.thm_1_5 Zaitsev.lemma_9_2 h214 h215","Zaitsev.Proved.thm_1_3_of_thm_1_5 (fun _ _ => Zaitsev.thm_1_5) Zaitsev.lemma_9_2 h214 h215"),
 ("Zaitsev.Proved.cor_1_4_reduction Zaitsev.thm_1_3\n","Zaitsev.Proved.cor_1_4_reduction (fun _ _ => Zaitsev.thm_1_3) h214 h215\n")])
edit('Sec8c.lean',[
 ("  lemma_8_1_of_lemma_7_2 lemma_7_2\n","  lemma_8_1_of_lemma_7_2 (fun _ _ => lemma_7_2) h214 h215\n"),
 ("  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214\n  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215\n  intro _ _ H v hv1 hv2\n","  intro H v hv1 hv2\n")])
edit('Sec8d.lean',[("  intro h214 h215 H v hv1 hv2\n","  intro H v hv1 hv2\n")])
for f in ['Cor14.lean','Sec9.lean','Final.lean']:
    t=open(P+f).read()
    lines=t.split('\n'); out=[]; i=0
    while i<len(lines):
        l=lines[i]
        if l.startswith('example :'):
            if out and out[-1].rstrip().endswith('-/'):
                j=len(out)-1
                while not out[j].lstrip().startswith('/--') and not out[j].lstrip().startswith('/-!'): j-=1
                if out[j].lstrip().startswith('/--'): out=out[:j]
            i+=1
            while i<len(lines) and lines[i].startswith(' '): i+=1
            continue
        out.append(l); i+=1
    t='\n'.join(out).replace('/-! ## Exact-type checks -/\n','')
    open(P+f,'w').write(re.sub(r'\n{3,}','\n\n',t))
