"""Generate a Lean proof of a consecutive range of weighted leaves.
With --compact the output contains only the declarations used by the kernel tests.
The copied declaration spans refer to the accompanying SidonEntropy.lean.
"""
import argparse
from pathlib import Path
import price_codes as p

BLOCK_PROOF="""
namespace PriceBounds
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000

def runBlock (f : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, c::cs => f j c && runBlock f (j+1) cs

def Covers (f : ℕ → ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ j, a≤j → j<b → ∃ code, f j code = true

lemma block_sound {f : ℕ → ℕ → Bool} {a : ℕ} {cs : List ℕ}
    (ok : runBlock f a cs = true) : Covers f a (a+cs.length) := by
  induction cs generalizing a with
  | nil => intro j hj h; simp at h; omega
  | cons c cs ih =>
    rw [runBlock,Bool.and_eq_true] at ok
    intro j hj h
    rw [List.length_cons] at h
    by_cases eq : j=a
    · exact ⟨c,eq.symm ▸ ok.1⟩
    exact ih ok.2 j (by omega) (by omega)

lemma join {f : ℕ → ℕ → Bool} {a b c : ℕ}
    (l : Covers f a b) (r : Covers f b c) : Covers f a c := by
  intro j lo hi
  rcases lt_or_ge j b with h|h
  · exact l j lo h
  exact r j h hi

lemma ofBlocks (l : Covers lowerAt 0 36112) (w : Covers windowAt 0 1228) :
    Remaining :=
  ⟨fun j h _ => l j (Nat.zero_le j) h,fun j h _ => w j (Nat.zero_le j) h⟩
#print axioms block_sound
#print axioms join
#print axioms ofBlocks
"""

def compact(src):
    x=src.splitlines()
    def rows(i,j):return '\n'.join(x[i-1:j])+'\n'
    header=rows(1,16)+'\nnoncomputable section\nnamespace FourFive\n'+rows(4253,4259)+rows(4303,4305)+'end FourFive\nnamespace Cell\n'+rows(4768,4768)+'end Cell\n'+rows(10054,11977)+'end Replay\nnamespace PriceBounds\nopen FourFive Cell Replay Finset\n'
    for i,j in [(13025,13029),(13090,13092),(13193,13194),(13201,13203),(13231,13234),(13268,13272),(13319,13320),(13359,13359),(13370,13374),(13407,13426),(13497,13505)]:
        header+=rows(i,j)
    return header+'end PriceBounds\nend\n'

def prove(name,start,stop,codes,out):
    label=f"{name}Range{start+1}To{stop}"
    if stop-start<=8:
        out.append(f"def {label}Codes : List ℕ := {codes[start:stop]}")
        out.append(f"theorem {label}Check : runBlock {name}At {start} {label}Codes = true := by decide +kernel")
        out.append(f"theorem {label} : Covers {name}At {start} {stop} := block_sound {label}Check")
    else:
        mid=(start+stop)//2
        a=prove(name,start,mid,codes,out)
        b=prove(name,mid,stop,codes,out)
        out.append(f"theorem {label} : Covers {name}At {start} {stop} := join {a} {b}")
    return label

def generate(src,book,mode,first,last,short):
    p.require(1<=first<=last,"bounds")
    out=[compact(src) if short else src,BLOCK_PROOF]
    for name in (("window","lower") if mode=="both" else (mode,)):
        p.require(last<=len(book[name]),"range outside tree")
        label=prove(name,first-1,last,book[name],out)
        out.append(f"#print axioms {label}")
    if mode=="both" and first==1:
        out.append(f"""
theorem reducePrefix
    (l : ∀ j, {last}≤j → j<36112 → j≠34424 → ∃ c, lowerAt j c = true)
    (w : ∀ j, {last}≤j → j<1228 → j≠782 → ∃ c, windowAt j c = true) : Remaining := by
  constructor
  · intro j hj ne
    rcases lt_or_ge j {last} with h|h
    · exact lowerRange1To{last} j (Nat.zero_le j) h
    exact l j h hj ne
  intro j hj ne
  rcases lt_or_ge j {last} with h|h
  · exact windowRange1To{last} j (Nat.zero_le j) h
  exact w j h hj ne
#print axioms reducePrefix
""")
    out.append('end PriceBounds\n')
    return '\n'.join(out)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree",choices=("window","lower","both"))
    parser.add_argument("first",type=int)
    parser.add_argument("last",type=int)
    parser.add_argument("output",type=Path)
    parser.add_argument("--compact",action="store_true")
    args=parser.parse_args()
    result=generate(p.SOURCE.read_text(encoding="utf8"),p.load(),args.tree,args.first,args.last,args.compact)
    with args.output.open("x",encoding="utf8",newline="\n") as f:
        f.write(result)
