"""One-shot restructuring of the Zaitsev library (run once, from the project root).

* the 49 theorems `Zaitsev.Proved.X` become `theorem _root_.Zaitsev.X` with the docstring and the
  hypothesis-free type of `Zaitsev.Main.X` (Proofs/Unconditional.lean); hypotheses
  `h214`/`h215` are instantiated inside the proof by `Zaitsev.Z96.lemma214/215`;
* unused helper declarations (tools_zaitsev/unused.txt) are deleted;
* the counterexamples to the original (uncorrected) statements are moved to Counterexamples.lean;
* `type_of% @Zaitsev.X` (the deleted skeleton) is replaced by the literal skeleton type;
* Statements.lean, Basic.lean, Unconditional.lean are deleted.
"""
import re, os, collections
ROOT = os.getcwd() + '/'
Z = ROOT + 'Zaitsev/'
names = [l.split()[0] for l in open(ROOT + 'tools_zaitsev/theorem_names.txt') if l.strip()]
NS = set(names)

def modfile(m): return ROOT + m.replace('.', '/') + '.lean'
texts = {}
def T(m):
    if m not in texts: texts[m] = open(modfile(m)).read()
    return texts[m]
OFF = {}
def pos(m, l, c):
    if m not in OFF:
        o = [0]
        for ln in T(m).split('\n'): o.append(o[-1] + len(ln) + 1)
        OFF[m] = o
    return OFF[m][l - 1] + c

# ---- parse Main (Unconditional) and Statements
def parse_thms(text, end_re):
    out = {}
    for mm in re.finditer(r'(/--(?:(?!-/).)*?-/)\ntheorem (\w+)((?: \(h21[45] : Imported\.Lemma21[45]\))*) :', text, re.S):
        doc, n, hyps = mm.group(1), mm.group(2), mm.group(3)
        e = re.compile(end_re).search(text, mm.end())
        out[n] = (doc, hyps, text[mm.end():e.start()])
    return out
main = parse_thms(T('Zaitsev.Proofs.Unconditional'), r'\n    :=\n')
stmt = parse_thms(T('Zaitsev.Statements'), r' := by\n  sorry')
assert set(main) == NS and set(stmt) == NS, (NS - set(main), NS - set(stmt))
for n in names: assert main[n][1] == '', n

def hyps_of(n): return re.findall(r'h21[45]', stmt[n][1])
def stmt_type(n):
    hs = hyps_of(n)
    pre = ''.join(f'Imported.Lemma{h[1:]} → ' for h in hs)
    return '(' + pre + stmt[n][2].strip() + ')'

# ---- ranges
rows = [l.rstrip('\n').split('\t') for l in open(ROOT + 'tools_zaitsev/usage.tsv')]
rng = {r[1]: (r[0], int(r[2]), int(r[3]), int(r[4]), int(r[5]), int(r[6]), int(r[7])) for r in rows}
edits = collections.defaultdict(list)   # module -> (start, end, replacement)
PREFIX_RE = re.compile(r'^(open|set_option|attribute|omit|include|variable)\b.*\bin\s*$')
def span(m, name):
    _, l0, c0, l1, c1, _, _ = rng[name]
    t = T(m); s = pos(m, l0, c0); e = pos(m, l1, c1)
    ls = t.rfind('\n', 0, s) + 1
    if t[ls:s].strip() == '': s = ls
    le = t.find('\n', e)
    if le == -1: le = len(t)
    if t[e:le].strip() == '': e = le + 1
    while s > 0:
        pl = t.rfind('\n', 0, s - 1) + 1
        if PREFIX_RE.match(t[pl:s - 1].strip()): s = pl
        else: break
    return s, e

# ---- counterexamples
CE = ['ClassA_remark_2_9_false', 'ClassA_ce', 'ClassA_ce_prob', 'ClassA_ce_integral',
      'ClassA_ce_cLaplace', 'ClassA_ce_zero', 'ClassA_ce_isGaussian',
      'ClassA_gaussian_mem_classA_false', 'ClassA_classA_zero_iff_false']
ce_text = []
for c in CE:
    n = 'Zaitsev.Proved.' + c
    m = rng[n][0]; s, e = span(m, n)
    ce_text.append(T(m)[s:e])
    edits[m].append((s, e, ''))

# ---- unused helpers
KEEP = {'ZQ_half_val', 'ZL_g_apply', 'ZC_e_symm', 'Z6e_pad_natAdd', 'Z6e_pad_castAdd'}
unused = [l.split()[1] for l in open(ROOT + 'tools_zaitsev/unused.txt')]
deleted = []
for n in unused:
    m = rng[n][0] if n in rng else None
    if m is None or m in ('Zaitsev.Statements',): continue
    if n.split('.')[-1] in CE: continue
    if n.split('.')[-1] in KEEP: continue   # used only by name in `simp`/`dsimp` (rfl-lemmas)
    s, e = span(m, n)
    edits[m].append((s, e, ''))
    deleted.append(n)

# ---- the 49 theorems
manual = []
for n in names:
    pn = 'Zaitsev.Proved.' + n
    m, l0, c0, l1, c1, sl, sc = rng[pn]
    t = T(m); s = pos(m, l0, c0); se = pos(m, sl, sc)
    # signature end: first ':=' at bracket depth 0 followed by ' by' or newline
    depth = 0; i = se; sig_end = None
    while i < len(t):
        ch = t[i]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif t.startswith(':=', i) and depth == 0:
            rest = t[i + 2:i + 40]
            if re.match(r'[ \t]*(by\b|\n)', rest):
                sig_end = i; break
        i += 1
    assert sig_end is not None, n
    rest_start = sig_end + 2
    head = t[s:rest_start]
    # keep a `set_option ... in` that precedes the theorem (outside range) untouched
    doc, _, mtype = main[n]
    new = doc + '\ntheorem _root_.Zaitsev.' + n + ' :' + mtype.rstrip() + ' :='
    hs = hyps_of(n)
    if hs:
        rest = t[rest_start:rest_start + 200]
        mb = re.match(r'[ \t]*by[ \t]*\n((?:[ \t]*\n)*)([ \t]*)', rest)
        haves = lambda ind: ''.join(f'{ind}have {h} : Imported.Lemma{h[1:]} := Zaitsev.Z96.lemma{h[1:]}\n' for h in hs)
        if mb:
            ind = mb.group(2)
            k = rest_start + mb.start(2)
            edits[m].append((s, rest_start, new))
            edits[m].append((k, k, haves(ind)))
        elif re.match(r'\n', rest):
            edits[m].append((s, rest_start, new + '\n' + haves('  ').rstrip('\n')))
        else:
            manual.append(n); edits[m].append((s, rest_start, new))
    else:
        edits[m].append((s, rest_start, new))
    if 'type_of%' in head: manual.append(n + ' (type_of% signature)')

# ---- apply range edits
for m, es in edits.items():
    t = T(m)
    es.sort(key=lambda x: (x[0], x[1]), reverse=True)
    last = None
    for s, e, r in es:
        if last is not None and e > last:
            raise SystemExit(f'overlap in {m} at {s}-{e}')
        t = t[:s] + r + t[e:]
        last = s
    texts[m] = t

# ---- regex passes over all proof files
alt = '|'.join(sorted(names, key=len, reverse=True))
ID = r"[\w'!?₀-₉]"
pat_prov = re.compile(r'(?<![\w.\'])(?:Zaitsev\.)?Proved\.(' + alt + r')(?!' + ID + ')')
pat_ex = re.compile(r'(?m)^example : type_of% @Zaitsev\.Proved\.(\w+) = type_of% @Zaitsev\.\1 :=(?:\n)?\s*rfl\n')
pat_tof = re.compile(r'type_of% @Zaitsev\.(' + alt + r')(?!' + ID + ')')
hypn = [n for n in names if hyps_of(n)]
halt = '|'.join(sorted(hypn, key=len, reverse=True))
pat_app = re.compile(r'(?<![\w.\'])((?:Zaitsev\.)?(?:' + halt + r'))((?: (?:h214|h215))+)(?!' + ID + ')')
files = [ROOT + p for p in os.popen("cd '" + ROOT + "' && find Zaitsev/Proofs -name '*.lean'").read().split()]
for f in files:
    if f.endswith('Unconditional.lean'): continue
    m = f[len(ROOT):-5].replace('/', '.')
    t = texts.get(m) or open(f).read()
    t = pat_ex.sub('', t)
    t = pat_prov.sub(lambda mm: 'Zaitsev.' + mm.group(1), t)
    t = pat_tof.sub(lambda mm: stmt_type(mm.group(1)), t)
    t = pat_app.sub(lambda mm: mm.group(1), t)
    t = t.replace('import Zaitsev.Statements\n', 'import Zaitsev.Imported\n')
    t = re.sub(r'\n{3,}', '\n\n', t)
    texts[m] = t
# Z96 chain must come before Sec3/Sec4 (which instantiate Lemmas 2.14/2.15)
for m in ['Zaitsev.Proofs.Sec3', 'Zaitsev.Proofs.Sec4']:
    texts[m] = texts[m].replace('import Zaitsev.Imported\n', 'import Zaitsev.Imported\nimport Zaitsev.Proofs.Z96.Lemma71b\n', 1)

for m, t in texts.items():
    if m in ('Zaitsev.Statements', 'Zaitsev.Proofs.Unconditional'): continue
    open(modfile(m), 'w').write(t)

ce = '''import Zaitsev.Defs

/-!
# Counterexamples to the original (uncorrected) formal statements

These three theorems show that the first formalizations of Remark 2.9, of fact (c) of §2
(`gaussian_mem_classA`) and of `classA_zero_iff` were false as literally stated; the final
statements (`Zaitsev.remark_2_9`, `Zaitsev.gaussian_mem_classA`, `Zaitsev.classA_zero_iff`)
carry the corrections (`0 ≤ τ ∨ 0 < m`; positive semi-definite quadratic `Q` in the Gaussian
law). See `Zaitsev/README.md`, section "Corrections".
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Zaitsev.Counterexample

''' + '\n'.join(x.rstrip('\n') + '\n' for x in ce_text) + '''
end Zaitsev.Counterexample
'''
open(Z + 'Counterexamples.lean', 'w').write(ce)
for f in ['Statements.lean', 'Basic.lean', 'Proofs/Unconditional.lean']:
    if os.path.exists(Z + f): os.remove(Z + f)
open(ROOT + 'tools_zaitsev/deleted_decls.txt', 'w').write('\n'.join(deleted) + '\n')
print('deleted', len(deleted), 'unused helpers; manual:', manual)
