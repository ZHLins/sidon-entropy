import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option linter.unusedSectionVars false
open Lean Grind Std
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Sidon
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- The standard natural logarithm laws used below. No value at zero is required. -/
structure LogLaws (L : R → R) : Prop where
  one : L 1 = 0
  mul : ∀ {x y : R}, 0 < x → 0 < y → L (x*y) = L x + L y
  tangent : ∀ {x y : R}, 0 ≤ x → 0 < y → x-y ≤ x*(L x-L y)

variable {L : R → R}
open Lean.Grind.OrderedRing

theorem logTwo (h : LogLaws L) : 0 < L 2 ∧ 4*L 2 < 3 := by
  have a := h.tangent (x:=2) (y:=1) (by grind) (by grind)
  have b := h.tangent (x:=1) (y:=6/5) (by grind) (by grind)
  have c := h.tangent (x:=6/5) (y:=7/5) (by grind) (by grind)
  have d := h.tangent (x:=7/5) (y:=8/5) (by grind) (by grind)
  have e := h.tangent (x:=8/5) (y:=9/5) (by grind) (by grind)
  have f := h.tangent (x:=9/5) (y:=2) (by grind) (by grind)
  have g := h.one
  grind

theorem step (h : LogLaws L) {x a b : R} (hx : 0 ≤ x)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b)
    (hs : 0 ≤ (x-a)*(a-b)) :
    a-b+(x-a)*(a-b) ≤ x*(L a-L b) := by
  have r := mul_le_mul_of_nonneg_left (h.tangent (x:=a) (y:=b) (by grind) hb) hx
  have s := mul_le_mul_of_nonneg_right ha' hs
  by_cases hc : a-b+(x-a)*(a-b) ≤ x*(L a-L b)
  · exact hc
  have m := mul_pos ha (show 0 < a-b+(x-a)*(a-b)-x*(L a-L b) by grind)
  grind

theorem curvature (h : LogLaws L) {x u : R} (hx : 0 ≤ x)
    (hx' : x ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) :
    8*(x-u)+3*(x-u)^2 ≤ 8*x*(L x-L u) := by
  let a := (3*x+u)/4
  let b := (x+u)/2
  let c := (x+3*u)/4
  have z := sq_nonneg (a:=x-u)
  have p := h.tangent hx (show 0 < a by grind)
  have q := step h (x:=x) (a:=a) (b:=b) hx (by grind) (by grind) (by grind) (by grind)
  have r := step h (x:=x) (a:=b) (b:=c) hx (by grind) (by grind) (by grind) (by grind)
  have s := step h (x:=x) (a:=c) (b:=u) hx (by grind) (by grind) hu (by grind)
  grind

def mid (p q : R) := (p+q)/2
def potential (L : R → R) (p q : R) :=
  4*(p*q)*L 2 - 8*mid p q*L (mid p q)
def plane (L : R → R) (u x : R) :=
  4*u*L 2*u - 8*L u*u + (8*u*L 2-8*L u-8)*(x-u)

theorem localBound (h : LogLaws L) {p q u : R} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p ≤ 1) (hq' : q ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) :
    potential L p q ≤ plane L u (mid p q) ∧
    (potential L p q = plane L u (mid p q) → p = u ∧ q = u) := by
  have k := logTwo h
  have z := curvature h (x:=mid p q) (by unfold mid; grind) (by unfold mid; grind) hu hu'
  have a := mul_nonneg (sq_nonneg (a:=p-q)) (show 0 ≤ L 2 by grind)
  have b := mul_nonneg (sq_nonneg (a:=mid p q-u)) (show 0 ≤ 3-4*L 2 by grind)
  have eq : potential L p q + (p-q)^2*L 2 + (mid p q-u)^2*(3-4*L 2)
      ≤ plane L u (mid p q) := by
    unfold plane potential mid at *
    grind
  constructor
  · grind
  intro he
  have sqstrict : ∀ x : R, x ≠ 0 → 0 < x^2 := by
    intro x hx
    by_cases hh : 0 < x
    · have := mul_pos hh hh
      grind
    have hn : 0 < -x := by grind
    have := mul_pos hn hn
    grind
  have one : p-q = 0 := by
    by_cases hn : p-q = 0
    · exact hn
    have := mul_pos (sqstrict _ hn) k.1
    grind
  have two : mid p q-u = 0 := by
    by_cases hn : mid p q-u = 0
    · exact hn
    have := mul_pos (sqstrict _ hn) (show 0 < 3-4*L 2 by grind)
    grind
  unfold mid at two
  grind

theorem gibbs (h : LogLaws L) {p q a b : R}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let c := p*b+q*a
    let x := mid p q
    let y := mid a b
    c - (2*x)*y + (L 2*c + (L x*c + L y*c)) ≤ c*L c := by
  dsimp only
  have hx : 0 ≤ mid p q := by unfold mid; grind
  have hy : 0 ≤ mid a b := by unfold mid; grind
  by_cases iz : mid p q = 0
  · have ep : p = 0 := by unfold mid at iz; grind
    have eq : q = 0 := by unfold mid at iz; grind
    rw [iz, ep, eq]
    grind
  by_cases jz : mid a b = 0
  · have ea : a = 0 := by unfold mid at jz; grind
    have eb : b = 0 := by unfold mid at jz; grind
    rw [jz, ea, eb]
    grind
  have hc : 0 ≤ p*b+q*a := by
    have := mul_nonneg hp hb
    have := mul_nonneg hq ha
    grind
  have h2 : (0:R) < 2 := by grind
  have xp : 0 < mid p q := by grind
  have yp : 0 < mid a b := by grind
  have := h.tangent hc (mul_pos (mul_pos h2 xp) yp)
  rw [h.mul (mul_pos h2 xp) yp, h.mul h2 xp] at this
  grind

variable {I : Type}
def tot : List I → (I → R) → R
  | [], _ => 0
  | i :: s, f => f i + tot s f

theorem addT (s : List I) (f g : I → R) :
    tot s (fun i => f i + g i) = tot s f + tot s g := by
  induction s with
  | nil => simp only [tot]; grind
  | cons i s ih => simp only [tot, ih]; grind

theorem subT (s : List I) (f g : I → R) :
    tot s (fun i => f i - g i) = tot s f - tot s g := by
  induction s with
  | nil => simp only [tot]; grind
  | cons i s ih => simp only [tot, ih]; grind

theorem scaleT (s : List I) (a : R) (f : I → R) :
    tot s (fun i => a * f i) = a * tot s f := by
  induction s with
  | nil => simp only [tot]; grind
  | cons i s ih => simp only [tot, ih]; grind

theorem monoT (s : List I) {f g : I → R} (h : ∀ i ∈ s, f i ≤ g i) :
    tot s f ≤ tot s g ∧ (tot s f = tot s g → ∀ i ∈ s, f i = g i) := by
  induction s with
  | nil => simp [tot]
  | cons i s ih =>
    have z := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have a := h i (by simp)
    simp only [tot, List.mem_cons]
    grind

theorem swapT (s t : List I) (f : I → I → R) :
    tot s (fun i => tot t (f i)) = tot t (fun j => tot s (fun i => f i j)) := by
  induction s with
  | nil =>
    simp only [tot]
    induction t with
    | nil => rfl
    | cons j t ih => simp only [tot] at *; grind
  | cons i s ih =>
    simp only [tot]
    rw [addT t (f i) (fun j => tot s (fun k => f k j)), ih]

theorem extT (s : List I) {f g : I → R} (h : ∀ i ∈ s, f i = g i) :
    tot s f = tot s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [tot, h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

structure Law (s : List I) (p : I → R) : Prop where
  lo : ∀ i ∈ s, 0 ≤ p i
  hi : ∀ i ∈ s, p i ≤ 1
  norm : tot s p = 1

variable {s : List I} {p q : I → R} {u : R}
def mix (p q : I → R) (i : I) := mid (p i) (q i)
def cell (p q : I → R) (i j : I) := p i*q j + q i*p j
def cost (L : R → R) (p q : I → R) (i j : I) :=
  cell p q i j * L (cell p q i j)
def score (s : List I) (L : R → R) (p q : I → R) :=
  4 * L 2 * tot s (fun i => p i*q i) -
  2 * tot s (fun i => tot s (cost L p q i))

theorem totalMix (hp : Law s p) (hq : Law s q) : tot s (mix p q) = 1 := by
  have e : tot s (fun i => 2 * mix p q i) = tot s (fun i => p i + q i) := by
    apply extT
    intro i hi
    unfold mix mid
    grind
  rw [scaleT, addT, hp.norm, hq.norm] at e
  grind

theorem row (hp : Law s p) (hq : Law s q) (i : I) :
    tot s (cell p q i) = 2 * mix p q i := by
  unfold cell mix mid
  rw [addT, scaleT, scaleT, hp.norm, hq.norm]
  grind

theorem col (hp : Law s p) (hq : Law s q) (j : I) :
    tot s (fun i => cell p q i j) = 2 * mix p q j := by
  rw [← row hp hq j]
  apply extT
  intro i hi
  unfold cell
  grind

def weight (s : List I) (L : R → R) (p q : I → R) :=
  tot s (fun i => L (mix p q i) * (2 * mix p q i))

theorem lower (h : LogLaws L) (hp : Law s p) (hq : Law s q) :
    2*L 2 + 2*weight s L p q ≤ tot s (fun i => tot s (cost L p q i)) := by
  let f := fun i j => L (mix p q j)*cell p q i j
  have sf : tot s (fun i => tot s (f i)) = weight s L p q := by
    rw [swapT s s f]
    unfold weight
    apply extT
    intro j hj
    unfold f
    rw [scaleT, col hp hq]
  have per : ∀ i ∈ s,
      L 2*(2*mix p q i) + (L (mix p q i)*(2*mix p q i) + tot s (f i))
          ≤ tot s (cost L p q i) := by
    intro i hi
    have e := (monoT s (g:=cost L p q i)
      (f:=fun j => cell p q i j - (2*mix p q i)*mix p q j +
        (L 2*cell p q i j + (L (mix p q i)*cell p q i j + f i j)))
      (fun j hj => gibbs h (hp.lo i hi) (hq.lo i hi) (hp.lo j hj) (hq.lo j hj))).1
    rw [addT, subT, scaleT, addT, scaleT, addT, scaleT, row hp hq, totalMix hp hq] at e
    grind
  have z := (monoT s per).1
  rw [addT, scaleT, scaleT, totalMix hp hq, addT, sf] at z
  unfold weight at *
  grind

theorem joint (h : LogLaws L) (hp : Law s p) (hq : Law s q) :
    score s L p q ≤ tot s (fun i => potential L (p i) (q i)) - 4*L 2 := by
  have e : tot s (fun i => potential L (p i) (q i)) =
      4*L 2*tot s (fun i => p i*q i) - 4*weight s L p q := by
    unfold weight
    rw [← scaleT, ← scaleT, ← subT]
    apply extT
    intro i hi
    unfold potential mix
    grind
  have := lower h hp hq
  rw [e]
  unfold score
  grind

def value (L : R → R) (u : R) := 4*u*L 2 - 8*L u - 4*L 2

theorem bound (h : LogLaws L) (hp : Law s p) (hq : Law s q)
    (hu : 0 < u) (hu' : u ≤ 1) (hs : tot s (fun _ => u) = 1) :
    score s L p q ≤ value L u ∧
    (score s L p q = value L u → ∀ i ∈ s, p i = u ∧ q i = u) := by
  have comp := monoT s (f:=fun i => potential L (p i) (q i))
    (g:=fun i => plane L u (mix p q i))
    (fun i hi => (localBound h (hp.lo i hi) (hq.lo i hi)
      (hp.hi i hi) (hq.hi i hi) hu hu').1)
  have sumPlane : tot s (fun i => plane L u (mix p q i)) = value L u + 4*L 2 := by
    unfold plane value
    rw [addT, subT, scaleT s (4*u*L 2) (fun _ => u),
        scaleT s (8*L u) (fun _ => u), scaleT, subT, totalMix hp hq, hs]
    grind
  have a := joint h hp hq
  have b := comp.1
  constructor
  · grind
  intro opt i hi
  exact (localBound h (hp.lo i hi) (hq.lo i hi) (hp.hi i hi) (hq.hi i hi)
    hu hu').2 (comp.2 (by grind) i hi)

theorem attain (h : LogLaws L) (hu : 0 < u) (hs : tot s (fun _ => u) = 1) :
    score s L (fun _ => u) (fun _ => u) = value L u := by
  have pos := mul_pos (show (0:R) < 2 by grind) hu
  have aux : L (u*u+u*u) = L 2 + L u + L u := by
    rw [show u*u+u*u = 2*u*u by grind, h.mul pos hu, h.mul (by grind) hu]
  have d : tot s (fun _ => u*u) = u := by
    rw [scaleT s u (fun _ => u), hs]
    grind
  have rowc : tot s (fun _ => (u*u+u*u)*L (u*u+u*u)) =
      2*L (u*u+u*u)*u := by
    have e := scaleT s (2*L (u*u+u*u)) (fun _ => u*u)
    rw [d] at e
    rw [← e]
    apply extT
    intro i hi
    grind
  unfold score cost cell value
  simp only [rowc, d]
  rw [scaleT s (2*L (u*u+u*u)) (fun _ => u), hs, aux]
  grind

variable {G : Type} [DecidableEq I] [DecidableEq G]
/-- An abstract observation identifying exactly unordered pairs, repetitions included. -/
def IsSidon (add : I → I → G) : Prop :=
  ∀ k l i j, add k l = add i j ↔ (k = i ∧ l = j) ∨ (k = j ∧ l = i)

def mass (s : List I) (add : I → I → G) (p q : I → R) (z : G) :=
  tot s (fun k => tot s (fun l => if add k l = z then p k * q l else 0))

/-- Shannon entropy in nats, as expected negative log mass of the observed sum. -/
def entropy (s : List I) (L : R → R) (add : I → I → G) (p q : I → R) :=
  -tot s (fun i => tot s (fun j => p i * q j * L (mass s add p q (add i j))))

theorem zeroT (s : List I) : tot s (fun _ => (0:R)) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [tot, ih]; grind

theorem deltaT (s : List I) (hn : s.Nodup) (i : I) (a : R) :
    tot s (fun k => if k = i then a else 0) = if i ∈ s then a else 0 := by
  induction s with
  | nil => simp [tot]
  | cons k s ih =>
    have hd := List.nodup_cons.mp hn
    rw [tot, ih hd.2]
    by_cases he : k = i
    · subst k
      simp only [ite_eq_right hd.1, ite_eq_left (List.mem_cons_self)]
      grind
    · simp only [List.mem_cons]
      grind

theorem pairT (s : List I) (hn : s.Nodup) (i j : I) (hi : i ∈ s) (hj : j ∈ s)
    (a : R) :
    tot s (fun k => tot s (fun l => if k = i ∧ l = j then a else 0)) = a := by
  have eq : ∀ k, tot s (fun l => if k = i ∧ l = j then a else 0) =
      if k = i then a else 0 := by
    intro k
    by_cases e : k = i
    · simp [e, deltaT s hn j a, hj]
    · simp only [e, false_and, ite_false, zeroT]
  simp only [eq, deltaT s hn i a, ite_eq_left hi]

theorem fiber {add : I → I → G} (ha : IsSidon add) (hn : s.Nodup)
    (p q : I → R) {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    mass s add p q (add i j) = if i = j then p i*q i else cell p q i j := by
  unfold mass
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl, ← pairT s hn i i hi hi (p i*q i)]
    apply extT
    intro k hk
    apply extT
    intro l hl
    simp only [ha k l i i]
    grind
  · rw [ite_eq_right e]
    have z : cell p q i j =
        tot s (fun k => tot s (fun l => if k=i ∧ l=j then p i*q j else 0)) +
        tot s (fun k => tot s (fun l => if k=j ∧ l=i then p j*q i else 0)) := by
      rw [pairT s hn i j hi hj, pairT s hn j i hj hi]
      unfold cell
      grind
    rw [z, ← addT]
    apply extT
    intro k hk
    rw [← addT]
    apply extT
    intro l hl
    simp only [ha k l i j]
    grind

theorem diag (h : LogLaws L) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*b+b*a)*L (a*b) = (a*b+b*a)*L (a*b+b*a) - 2*L 2*(a*b) := by
  have hz := mul_nonneg ha hb
  by_cases e : a*b = 0
  · have z : a*b+b*a = 0 := by grind
    rw [z, e]
    grind
  have he : L (a*b+b*a) = L 2 + L (a*b) := by
    rw [show a*b+b*a = 2*(a*b) by grind, h.mul (by grind) (by grind)]
  rw [he]
  grind

theorem entropyScore {add : I → I → G} (ha : IsSidon add) (hn : s.Nodup)
    (h : LogLaws L) (hp : Law s p) (hq : Law s q) :
    4*entropy s L add p q = score s L p q := by
  let f := fun i j => p i*q j*L (mass s add p q (add i j))
  have per : ∀ i ∈ s, tot s (f i) + tot s (fun j => f j i) =
      tot s (cost L p q i) - 2*L 2*(p i*q i) := by
    intro i hi
    have one := deltaT s hn i (2*L 2*(p i*q i))
    rw [ite_eq_left hi] at one
    rw [← one, ← subT, ← addT]
    apply extT
    intro j hj
    unfold f cost
    have he : add j i = add i j := (ha j i i j).2 (Or.inr ⟨rfl,rfl⟩)
    rw [he, fiber ha hn p q hi hj]
    unfold cell
    by_cases ij : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have := diag h (hp.lo i hi) (hq.lo i hi)
      grind
    · rw [ite_eq_right ij, ite_eq_right (show j ≠ i by grind)]
      grind
  have a := extT s per
  rw [addT, subT, scaleT, ← swapT s s f] at a
  unfold score
  change 4 * (-(tot s (fun i => tot s (f i)))) = _
  grind

/-- Gu (2018), Conjecture 5.8, together with uniqueness.
    The positive constant u is the mass of each symbol under the uniform law.
    Normalization means |s| * u = 1, and in particular excludes the empty alphabet. -/
theorem gu58 {add : I → I → G} (ha : IsSidon add) (hn : s.Nodup)
    (h : LogLaws L) (hp : Law s p) (hq : Law s q)
    (hu : 0 < u) (hu' : u ≤ 1) (hs : tot s (fun _ => u) = 1) :
    entropy s L add p q ≤ entropy s L add (fun _ => u) (fun _ => u) ∧
    (entropy s L add p q = entropy s L add (fun _ => u) (fun _ => u) →
      ∀ i ∈ s, p i = u ∧ q i = u) := by
  have uni : Law s (fun _ => u) :=
    ⟨fun _ _ => by grind, fun _ _ => hu', hs⟩
  have a := entropyScore ha hn h hp hq
  have b := entropyScore ha hn h uni uni
  have c := bound h hp hq hu hu' hs
  have d := attain h hu hs
  constructor
  · grind
  intro eq
  exact c.2 (by grind)


/-- Derive all local estimates from the ordinary multiplication law and
    the one-variable inequality log t ≤ t - 1 for t > 0. -/
theorem ofElementary (mult : ∀ a b : R, 0 < a → 0 < b → L (a*b) = L a + L b)
    (ub : ∀ t : R, 0 < t → L t ≤ t-1) : LogLaws L := by
  constructor
  · have e := mult 1 1 (by grind) (by grind)
    rw [show (1:R)*1 = 1 by grind] at e
    grind
  · exact fun {a b} ha hb => mult a b ha hb
  · intro x y hx hy
    by_cases hx0 : x = 0
    · rw [hx0]
      grind
    have xp : 0 < x := by grind
    have he : x*(y/x) = y := by grind
    have yp : 0 < y/x := by
      by_cases hz : 0 < y/x
      · exact hz
      have := mul_le_mul_of_nonneg_left (show y/x ≤ 0 by grind) hx
      grind
    have e := mult x (y/x) xp yp
    rw [he] at e
    have z := mul_le_mul_of_nonneg_left (ub _ yp) hx
    rw [e]
    grind

theorem gu58_standard {add : I → I → G} (ha : IsSidon add) (hn : s.Nodup)
    (mult : ∀ a b : R, 0 < a → 0 < b → L (a*b) = L a + L b)
    (ub : ∀ t : R, 0 < t → L t ≤ t-1)
    (hp : Law s p) (hq : Law s q)
    (hu : 0 < u) (hu' : u ≤ 1) (hs : tot s (fun _ => u) = 1) :
    entropy s L add p q ≤ entropy s L add (fun _ => u) (fun _ => u) ∧
    (entropy s L add p q = entropy s L add (fun _ => u) (fun _ => u) →
      ∀ i ∈ s, p i = u ∧ q i = u) ∧
    entropy s L add (fun _ => u) (fun _ => u) = -2 * L u - (1-u)*L 2 := by
  have h := ofElementary mult ub
  have m := gu58 ha hn h hp hq hu hu' hs
  refine ⟨m.1, m.2, ?_⟩
  have uni : Law s (fun _ => u) :=
    ⟨fun _ _ => by grind, fun _ _ => hu', hs⟩
  have a := entropyScore ha hn h uni uni
  rw [attain h hu hs] at a
  unfold value at a
  grind

end Sidon

namespace Sidon

theorem gu58_real {I G : Type} [DecidableEq I] [DecidableEq G]
    {s : List I} {p q : I → ℝ} {u : ℝ} {add : I → I → G}
    (ha : IsSidon add) (hn : s.Nodup) (hp : Law s p) (hq : Law s q)
    (hu : 0 < u) (hu' : u ≤ 1) (hs : tot s (fun _ => u) = 1) :
    entropy s Real.log add p q ≤ entropy s Real.log add (fun _ => u) (fun _ => u) ∧
    (entropy s Real.log add p q = entropy s Real.log add (fun _ => u) (fun _ => u) →
      ∀ i ∈ s, p i = u ∧ q i = u) ∧
    entropy s Real.log add (fun _ => u) (fun _ => u) = -2 * Real.log u - (1-u)*Real.log 2 :=
  gu58_standard (L := Real.log) ha hn
    (fun _ _ hx hy => Real.log_mul (ne_of_gt hx) (ne_of_gt hy))
    (fun _ ht => Real.log_le_sub_one_of_pos ht) hp hq hu hu' hs

end Sidon
#print axioms Sidon.gu58_real
