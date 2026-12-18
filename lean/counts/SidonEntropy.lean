import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent categorical inputs and count entropy

Standalone Lean + Mathlib. No other local module is imported.
The order of rows is their order in a list. Rows are allowed to have
zeros. The observation retains only the multiplicity of each symbol.

Main results in namespace Direct:
* minEntropy        : arbitrary independent laws cannot beat a common law
* renyiStrict       : strict improvement for unequal laws, 1 < alpha < infinity
* globalFormula     : sharp min-entropy via balanced integer numerators
* balancedBest      : necessary shape of every optimal common law

The first part proves a weak min-entropy comparison. Whether a
heterogeneous tuple can tie and the ceiling-localization assertion
are settled in the second part. A direct argument with contractions of positive
arrays replaces stable polynomials and the polynomial coefficient theorem.
-/

noncomputable section
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
namespace Direct
variable {I : Type} [Fintype I]

/- Section 1. Negative definiteness on a hyperplane. The map called
'solve' inverts the centered part of the averaging operator. -/
abbrev Vec (I : Type) := I → ℝ
abbrev Mat (I : Type) := I → I → ℝ
def Good (x : Vec I) := (∀ i, 0 ≤ x i) ∧ ∃ i, 0 < x i
def Sym (A : Mat I) := ∀ i j, A i j = A j i
def Pos (A : Mat I) := ∀ i j, 0 < A i j
def V (A : Mat I) (y : Vec I) (i : I) := ∑ j, A i j * y j
def B (A : Mat I) (x y : Vec I) := ∑ i, x i * V A y i
def Neg (A : Mat I) (x : Vec I) :=
  ∀ y, B A y x = 0 → y ≠ 0 → B A y y < 0
def Strict (A : Mat I) := ∀ x, Good x → Neg A x

variable {A : Mat I} {x y z : Vec I}
lemma symB (hs : Sym A) (x y : Vec I) : B A x y = B A y x := by
  unfold B V
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hs j i]
  ring

lemma Vadd (A : Mat I) (x y : Vec I) (i : I) : V A (x+y) i = V A x i + V A y i := by
  simp [V, mul_add, sum_add_distrib]
lemma Vsm (A : Mat I) (x : Vec I) (c : ℝ) (i : I) : V A (c • x) i = c * V A x i := by
  simp only [V,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
lemma subB (A : Mat I) (x y z : Vec I) : B A (x-y) z = B A x z - B A y z := by
  simp [B,sub_mul,sum_sub_distrib]
lemma smB (A : Mat I) (x y : Vec I) (c : ℝ) : B A (c • x) y = c * B A x y := by
  simp [B,mul_assoc,mul_sum]
lemma addB (A : Mat I) (x y z : Vec I) : B A (x+y) z = B A x z + B A y z := by
  simp [B,add_mul,sum_add_distrib]
lemma sqSub (hs : Sym A) (x y : Vec I) :
    B A (x-y) (x-y) = B A x x - 2*B A y x + B A y y := by
  rw [subB, symB hs x, symB hs y, subB, subB, symB hs x y]
  ring

lemma weighted {f g : I → ℝ} (hf : Good f) (hg : ∀ i, 0 < g i) :
    0 < ∑ i, f i * g i := by
  obtain ⟨i,hi⟩ := hf.2
  exact sum_pos' (fun j _ => mul_nonneg (hf.1 j) (hg j).le)
    ⟨i,mem_univ i,mul_pos hi (hg i)⟩
lemma Vpos (hp : Pos A) (hx : Good x) (i : I) : 0 < V A x i := by
  simp only [V, mul_comm (A i _)]
  exact weighted hx (hp i)
lemma Bpos (hp : Pos A) (hx : Good x) (hy : Good y) : 0 < B A x y :=
  weighted hx (Vpos hp hy)

lemma changeBase (hs : Sym A) (hp : Pos A)
    (f : Vec I → ℝ) (lin : ∀ u v c, f (u - c • v) = f u - c * f v)
    (pos : ∀ u, Good u → 0 < f u)
    (neg : ∀ u, f u = 0 → u ≠ 0 → B A u u < 0) : Strict A := by
  intro u hu v orth nz
  let c := f v / f u
  have pc := Bpos hp hu hu
  have e : f (v-c • u) = 0 := by
    rw [lin, div_mul_cancel₀ _ (pos u hu).ne',sub_self]
  have n : v - c • u ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he,smB] at orth
    have z := (mul_eq_zero.mp orth).resolve_right pc.ne'
    rw [z,zero_smul] at he
    exact nz he
  have a := neg _ e n
  rw [sqSub hs,smB,symB hs u v,orth,smB,symB hs u (c • u),smB] at a
  nlinarith [mul_nonneg (sq_nonneg c) pc.le]

lemma reverseCS (hs : Sym A) (hp : Pos A) (hx : Good x) (hn : Neg A x)
    (hy : ∀ c : ℝ, y ≠ c • x) :
    B A y y < (B A y x / B A x x)* B A y x := by
  let c := B A y x / B A x x
  have e : c * B A x x = B A y x := div_mul_cancel₀ _ (Bpos hp hx hx).ne'
  have a := hn (y-c • x) (by rw [subB,smB,e,sub_self])
    (fun h => hy _ (sub_eq_zero.mp h))
  rw [sqSub hs,smB,symB hs x y,smB,symB hs x (c • x),smB,e] at a
  change B A y y < c * B A y x
  linarith

def step (A : Mat I) (x w : Vec I) : Vec I := fun i => x i * (V A w i / V A x i)

lemma step_self (hp : Pos A) (hx : Good x) (c : ℝ) : step A x (c • x) = c • x := by
  funext i
  simp only [step, Vsm, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_cancel_right₀ _ (Vpos hp hx i).ne',mul_comm]

lemma step_mean (hs : Sym A) (hp : Pos A) (hx : Good x) (w : Vec I) :
    B A (step A x w) x = B A w x := by
  rw [symB hs w x]
  apply sum_congr rfl
  intro i _
  change x i * (V A w i / V A x i) * V A x i = _
  rw [mul_assoc,div_mul_cancel₀ _ (Vpos hp hx i).ne']

def solve (A : Mat I) (x : Vec I) : Vec I →ₗ[ℝ] Vec I where
  toFun w := w - step A x w + B A w x • x
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply,Pi.smul_apply, smul_eq_mul, step, Vadd, addB]
    ring
  map_smul' c w := by
    funext i
    simp only [RingHom.id_apply,Pi.add_apply, Pi.sub_apply,Pi.smul_apply, smul_eq_mul, step, Vsm, smB]
    ring

lemma energy (hs : Sym A) (hp : Pos A) (hx : Good x) (w : Vec I) :
    B A (step A x w) (step A x w) ≤ B A (step A x w) w := by
  let t := fun i => V A w i / V A x i
  let z := fun i => x i * (t i)^2
  have e : B A (step A x w) w = B A z x := by
    apply sum_congr rfl
    intro i _
    simp only [step,z,t]
    have p := Vpos hp hx i
    field_simp
  rw [e]
  suffices h : 2 * B A (step A x w) (step A x w) ≤ B A z x + B A x z by
    rw [symB hs x z] at h
    linarith
  unfold B V
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have a := mul_nonneg (mul_nonneg (mul_nonneg (hx.1 i) (hx.1 j)) (hp i j).le)
    (sq_nonneg (t i - t j))
  change 2 * (x i * t i * (A i j * (x j * t j))) ≤
    x i * t i ^ 2 * (A i j * x j) + x i * (A i j * (x j * t j ^ 2))
  linarith only [a]

lemma transfer (hs : Sym A) (hp : Pos A) (hx : Good x)
    (gap : ∀ w : Vec I, (∀ c : ℝ, w ≠ c • x) → B A w w < B A (step A x w) w) :
    Strict A := by
  have vpos := Bpos hp hx hx
  have elim : ∀ w, B A (solve A x w) x = 0 → solve A x w = w - step A x w := by
    intro w h
    change B A (w - step A x w + B A w x • x) x = 0 at h
    rw [addB,subB,step_mean hs hp hx,smB,sub_self,zero_add] at h
    have hz := (mul_eq_zero.mp h).resolve_right vpos.ne'
    change w - step A x w + B A w x • x = _
    rw [hz,zero_smul,add_zero]
  have inj : Function.Injective (solve A x) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have e : B A (solve A x w) x = 0 := by rw [hw]; simp [B]
    have w0 := elim w e
    rw [hw] at w0
    have eq := sub_eq_zero.mp w0.symm
    by_cases hy : ∀ c : ℝ, w ≠ c • x
    · have g := gap w hy
      rw [← eq] at g
      exact (lt_irrefl _ g).elim
    push Not at hy
    obtain ⟨c,rfl⟩ := hy
    change c • x - step A x (c • x) + B A (c • x) x • x = 0 at hw
    rw [step_self hp hx,sub_self,zero_add,smB] at hw
    obtain ⟨i,hi⟩ := hx.2
    have ee := congrFun hw i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ee
    have hc := (mul_eq_zero.mp ((mul_eq_zero.mp ee).resolve_right hi.ne')).resolve_right vpos.ne'
    rw [hc,zero_smul]
  apply changeBase hs hp (fun y => B A y x)
    (fun u v c => by rw [subB,smB]) (fun _ hu => Bpos hp hu hx)
  intro y hy yn
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj y
  have e := elim w (by rwa [hw])
  rw [hw] at e
  have g := gap w (by
    intro c hc
    apply yn
    rw [e,hc,step_self hp hx,sub_self])
  rw [e,sqSub hs]
  linarith only [g,energy hs hp hx w]

def mix (T : I → Mat I) (x : Vec I) : Mat I :=
  fun j k => ∑ i, x i * T i j k

lemma mixB (T : I → Mat I) (x w : Vec I) :
    B (mix T x) w w = ∑ i, x i * B (T i) w w := by
  unfold B V mix
  simp only [sum_mul,mul_sum]
  rw [sum_comm (f:=fun i j => ∑ k, x i * (w j * (T i j k * w k)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

/-- A positive contraction of a symmetric three-index array inherits
the strict quadratic inequality from all of its coordinate slices. -/
theorem mixStrict (T : I → Mat I) (x : Vec I) (hx : Good x)
    (s1 : ∀ i, Sym (T i)) (s2 : ∀ i j k, T i j k = T k i j)
    (p : ∀ i, Pos (T i)) (st : ∀ i, Strict (T i)) : Strict (mix T x) := by
  have sym : Sym (mix T x) := fun j k => sum_congr rfl fun i _ => by rw [s1 i j k]
  have pos : Pos (mix T x) := fun j k => weighted hx (fun i => p i j k)
  apply transfer sym pos hx
  intro w nw
  have id : ∀ i v, V (mix T x) v i = B (T i) v x := by
    intro i v
    unfold V mix B
    apply sum_congr rfl
    intro j _
    rw [mul_comm]
    congr 1
    unfold V
    apply sum_congr rfl
    intro k _
    rw [s2 k i j, s2 j k i, mul_comm]
  rw [mixB]
  have le : ∀ i, B (T i) w w < (V (mix T x) w i / V (mix T x) x i) * V (mix T x) w i := by
    intro i
    rw [id,id]
    exact reverseCS (s1 i) (p i) hx (st i x hx) nw
  unfold B step
  apply sum_lt_sum
  · intro i _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le i).le (hx.1 i)
  · obtain ⟨i,hi⟩ := hx.2
    refine ⟨i,mem_univ i,?_⟩
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (le i) hi

#print axioms mixStrict
variable {S : Type} [AddCommMonoid S] {e : I → S} {f : S → ℝ}

/- Section 2. Translation by a symbol and repeated contraction.
D is expectation over one additional independent draw. -/
def D (e : I → S) (x : Vec I) (f : S → ℝ) (z : S) :=
  ∑ i, x i * f (z + e i)
def H (e : I → S) (f : S → ℝ) (z : S) : Mat I :=
  fun i j => f (z + e i + e j)
def Regular (e : I → S) (f : S → ℝ) :=
  (∀ z, 0 < f z) ∧ ∀ z, Strict (H e f z)

omit [Fintype I] in
lemma Hsym (e : I → S) (f : S → ℝ) (z : S) : Sym (H e f z) := by
  intro i j
  unfold H
  rw [add_right_comm]
lemma Dpos (hf : ∀ z, 0 < f z) (hx : Good x) (z : S) : 0 < D e x f z :=
  weighted hx fun _ => hf _

lemma next (hf : Regular e f) (hx : Good x) : Regular e (D e x f) := by
  refine ⟨Dpos hf.1 hx, ?_⟩
  intro z
  let T := fun i => H e f (z + e i)
  have a : H e (D e x f) z = mix T x := by
    funext j k
    apply sum_congr rfl
    intro i _
    unfold T H
    rw [add_right_comm (z + e j), add_right_comm z]
  rw [a]
  apply mixStrict T x hx (fun _ => Hsym _ _ _) _ (fun _ _ _ => hf.1 _) (fun _ => hf.2 _)
  intro i j k
  unfold T H
  rw [add_right_comm (z + e i), add_right_comm z]

lemma commute (e : I → S) (f : S → ℝ) (x y : Vec I) :
    D e x (D e y f) = D e y (D e x f) := by
  funext z
  unfold D
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [add_right_comm z]; ring

lemma asB (e : I → S) (f : S → ℝ) (x y : Vec I) (z : S) :
    D e x (D e y f) z = B (H e f z) x y := by
  unfold D B V H
  apply sum_congr rfl
  intro i _
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

lemma swapBound (hf : Regular e f) (hx : Good x) (hy : Good y) (z : S) :
    D e x (D e x f) z * D e y (D e y f) z ≤ D e x (D e y f) z ^ 2 := by
  simp only [asB]
  let A := H e f z
  have hs := Hsym e f z
  have hp : Pos A := fun i j => hf.1 _
  by_cases h : ∀ c : ℝ, x ≠ c • y
  · have g := reverseCS hs hp hy (hf.2 z y hy) h
    rw [div_mul_eq_mul_div, ← sq] at g
    exact ((lt_div_iff₀ (Bpos hp hy hy)).mp g).le
  push Not at h
  obtain ⟨c,rfl⟩ := h
  rw [smB,smB,symB hs y (c • y),smB]
  exact le_of_eq (by ring)

def diag (e : I → S) (x : Vec I) (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | n+1 => D e x (diag e x f n)

lemma diagReg (hf : Regular e f) (hx : Good x) (n : ℕ) :
    Regular e (diag e x f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact next ih hx

lemma cross (e : I → S) (f : S → ℝ) (x y : Vec I) (n : ℕ) :
    diag e y (D e x f) n = D e x (diag e y f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [diag,ih,commute,← diag]

/-- A global bound on the diagonal from one mixed evaluation. -/
lemma tangent (hf : Regular e f) (hx : Good x) (hy : Good y)
    (n : ℕ) (z : S) {c : ℝ} (hc : 0 ≤ c)
    (bound : D e x (diag e y f n) z ≤ c * diag e y f (n+1) z) :
    diag e x f (n+1) z ≤ c^(n+1) * diag e y f (n+1) z := by
  induction n generalizing f with
  | zero => simpa [diag] using bound
  | succ n ih =>
    have h := diagReg hf hy n
    have a := swapBound h hx hy z
    have b : 0 < D e y (D e y (diag e y f n)) z := (next (next h hy) hy).1 z
    have d : 0 < D e x (D e y (diag e y f n)) z := (next (next h hy) hx).1 z
    have aux : D e x (diag e y (D e x f) n) z ≤ c * diag e y (D e x f) (n+1) z := by
      rw [cross,cross]
      change _ ≤ c * D e x (D e y (diag e y f n)) z
      apply le_of_mul_le_mul_right _ b
      apply a.trans
      rw [sq, mul_right_comm c]
      exact mul_le_mul_of_nonneg_right bound d.le
    have r := ih (next hf hx) aux
    rw [cross,cross] at r
    calc
      _ ≤ _ := r
      _ ≤ c^(n+1) * (c * diag e y f (n+2) z) := mul_le_mul_of_nonneg_left bound (pow_nonneg hc _)
      _ = _ := by rw [pow_succ c (n+1),mul_assoc]

#print axioms tangent
/- Section 3. Positive reweighting of a list records both the weighted
sum of its rows and the product of the scalar weights. -/
inductive Scaled : List (Vec I) → Vec I → ℝ → Prop
| nil : Scaled [] 0 1
| cons {xs : List (Vec I)} {y x : Vec I} {a b : ℝ} :
    0 < a → Scaled xs y b → Scaled (x :: xs) (a • x + y) (a*b)

def expectation (e : I → S) (f : S → ℝ) : List (Vec I) → S → ℝ
| [] => f
| x :: xs => expectation e (D e x f) xs

def capacity (e : I → S) (f : S → ℝ) (xs : List (Vec I)) (C : ℝ) (z : S) :=
  ∀ y b, Scaled xs y b →
    C * (xs.length:ℝ)^xs.length * b ≤ diag e y f xs.length z

omit [Fintype I] in
lemma scaleGood (hx : Good x) {a : ℝ} (ha : 0 < a) : Good (a • x) := by
  obtain ⟨i,hi⟩ := hx.2
  exact ⟨fun j => mul_nonneg ha.le (hx.1 j),i,mul_pos ha hi⟩

omit [Fintype I] in
lemma scaledAgain {xs : List (Vec I)} {b r : ℝ} (hy : Scaled xs y b) (hr : 0 < r) :
    Scaled xs (r • y) (r^xs.length * b) := by
  induction hy with
  | nil => simpa using (Scaled.nil (I:=I))
  | @cons xs y x a b ha _ ih =>
    rw [smul_add,smul_smul,List.length_cons,pow_succ,
        show r^xs.length * r * (a*b) = r*a*(r^xs.length*b) by ring]
    exact Scaled.cons (mul_pos hr ha) ih

omit [Fintype I] in
lemma scaledGood {xs : List (Vec I)} {b : ℝ} (hy : Scaled xs y b)
    (hg : ∀ v ∈ xs, Good v) (hn : xs ≠ []) : Good y := by
  induction hy with
  | nil => contradiction
  | @cons xs y x a b ha h ih =>
    have g := scaleGood (hg x (by simp)) ha
    by_cases hem : xs = []
    · subst xs
      cases h
      simpa using g
    obtain ⟨i,hi⟩ := g.2
    have t := ih (fun v hv => hg v (List.mem_cons_of_mem _ hv)) hem
    exact ⟨fun j => add_nonneg (g.1 j) (t.1 j), i, add_pos_of_pos_of_nonneg hi (t.1 i)⟩

lemma cancelCap {n : ℕ} {A B C b : ℝ} (pa : 0 < A) (pb : 0 < B)
    (h : C * ((n:ℝ)+1)^(n+1) * (B * (((n:ℝ)*A)^n * b)) ≤
     (((n:ℝ)+1)*A)^(n+1) * B) : C * (n:ℝ)^n * b ≤ A := by
  have d : 0 < ((n:ℝ)+1)^(n+1) * B * A^n := by positivity
  apply le_of_mul_le_mul_right _ d
  rw [mul_pow, mul_pow, pow_succ A n] at h
  convert h using 1 <;> ring

/-- Eliminate one draw in the lower bound for the diagonal. -/
lemma peel {xs : List (Vec I)} {C : ℝ} {z : S}
    (hf : Regular e f) (hx : Good x) (hg : ∀ v ∈ xs, Good v)
    (hc : capacity e f (x :: xs) C z) : capacity e (D e x f) xs C z := by
  intro y b hy
  by_cases hem : xs = []
  · subst xs
    cases hy
    have a := hc (1 • x + 0) (1*1) (Scaled.cons zero_lt_one Scaled.nil)
    simpa [diag] using a
  have gy := scaledGood hy hg hem
  let n := xs.length
  have pn : 0 < (n:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hem
  let a := D e x (diag e y f n) z
  let b0 := diag e y f (n+1) z
  have pa : 0 < a := (next (diagReg hf gy n) hx).1 _
  have pb : 0 < b0 := (diagReg hf gy (n+1)).1 _
  let r := (n:ℝ)*a
  have pr : 0 < r := mul_pos pn pa
  let v := b0 • x + r • y
  have gv : Good v := by
    have gx := scaleGood hx pb
    have g := scaleGood gy pr
    obtain ⟨i,hi⟩ := gx.2
    exact ⟨fun j => add_nonneg (gx.1 j) (g.1 j),i,add_pos_of_pos_of_nonneg hi (g.1 i)⟩
  have low := hc _ _ (Scaled.cons pb (scaledAgain hy pr))
  have id : D e v (diag e y f n) z = ((n:ℝ)+1)*a*b0 := by
    calc
      _ = b0*a+r*b0 := by
        change _ = b0 * D e x (diag e y f n) z + r * D e y (diag e y f n) z
        unfold D
        rw [mul_sum, mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by unfold r; ring
  have hi := tangent hf gv gy n z (c:=((n:ℝ)+1)*a) (by positivity) id.le
  rw [cross]
  apply cancelCap pa pb
  rw [List.length_cons,Nat.cast_add,Nat.cast_one] at low
  exact low.trans hi

theorem coefficient {xs : List (Vec I)} {C : ℝ} {z : S}
    (hf : Regular e f) (hg : ∀ v ∈ xs, Good v)
    (hc : capacity e f xs C z) : C ≤ expectation e f xs z := by
  induction xs generalizing f with
  | nil => simpa [expectation,diag] using hc _ _ Scaled.nil
  | cons x xs ih =>
    have hx := hg x (by simp)
    have hs : ∀ v ∈ xs, Good v := fun v hv => hg v (List.mem_cons_of_mem _ hv)
    exact ih (next hf hx) hs (peel hf hx hs hc)

#print axioms coefficient
/- Section 4. Fit a positive vector by an extremum on the simplex.
The tangent bound and strict AM-GM give the first order equations. -/
def geom (μ x : Vec I) := ∏ i, x i ^ μ i
def Full (x : Vec I) := ∀ i, 0 < x i

omit [Fintype I] in
lemma Full.good [Nonempty I] (hx : Full x) : Good x :=
  ⟨fun i => (hx i).le, ⟨Classical.arbitrary I, hx _⟩⟩
lemma geoPos {μ : Vec I} (hx : Full x) : 0 < geom μ x :=
  prod_pos (fun i _ => Real.rpow_pos_of_pos (hx i) _)
lemma geoLog {μ : Vec I} (hx : Full x) :
    Real.log (geom μ x) = ∑ i, μ i * Real.log (x i) := by
  unfold geom
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hx i) _).ne')]
  simp_rw [Real.log_rpow (hx _)]

lemma detScale (e : I → S) (f : S → ℝ) (a : ℝ) (x : Vec I) (n : ℕ) (z : S) :
    diag e (a • x) f n z = a^n * diag e x f n z := by
  induction n generalizing z with
  | zero => simp [diag]
  | succ n ih =>
    simp only [diag,D,Pi.smul_apply,smul_eq_mul,ih,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

lemma contDiag (e : I → S) (f : S → ℝ) (n : ℕ) (z : S) :
    Continuous (fun a => diag e a f n z) := by
  induction n generalizing z with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [diag,D]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (ih _)

lemma normalize [Nonempty I] {μ : Vec I} (hm : Full μ) (hf : Regular e f)
    {n : ℕ} (ht : ∑ i, μ i = (n:ℝ)) (z : S) :
    ∃ a : Vec I, Full a ∧ ∀ y : Vec I, Full y →
      geom μ y * diag e a f n z ≤ geom μ a * diag e y f n z := by
  classical
  let U : Set (Vec I) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have compact : IsCompact U := by
    apply (isCompact_Icc (a:=(0:Vec I)) (b:=1)).of_isClosed_subset
    · exact (isClosed_Ici (a:=(0:Vec I))).inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
    · intro x h
      exact ⟨h.1,fun i => (single_le_sum (f:=x) (fun j _ => h.1 j) (mem_univ i)).trans h.2.le⟩
  have gu : ∀ x ∈ U, Good x := by
    intro x hx
    refine ⟨hx.1,?_⟩
    by_contra! hn
    have h := sum_nonpos (s:=univ) (fun i _ => hn i)
    rw [hx.2] at h
    exact one_pos.not_ge h
  have norm : ∀ x : Vec I, Full x → ∃ c : ℝ, 0 < c ∧ c • x ∈ U := by
    intro x hx
    have p := sum_pos (s:=univ) (fun i _ => hx i) univ_nonempty
    refine ⟨_,inv_pos.mpr p, (scaleGood hx.good (inv_pos.mpr p)).1, ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,inv_mul_cancel₀ p.ne']
  obtain ⟨b,hb,bu⟩ := norm μ hm
  let G := fun a => geom μ a / diag e a f n z
  have cont : ContinuousOn G U := by
    apply ContinuousOn.div _ (contDiag e f n z).continuousOn
      (fun v hv => ((diagReg hf (gu v hv) n).1 z).ne')
    exact continuousOn_finsetProd _ (fun i _ =>
      (continuous_apply i).continuousOn.rpow_const (fun _ _ => Or.inr (hm i).le))
  obtain ⟨a,ha,maxa⟩ := compact.exists_isMaxOn ⟨_,bu⟩ cont
  have pa := (diagReg hf (gu a ha) n).1 z
  have gp : 0 < G (b • μ) :=
    div_pos (geoPos (fun i => mul_pos hb (hm i) : Full (b • μ)))
      ((diagReg hf (gu _ bu) n).1 z)
  have ga : Full a := by
    intro i
    by_contra! h
    have q : geom μ a = 0 := prod_eq_zero (mem_univ i)
      (by rw [h.antisymm (ha.1 i),Real.zero_rpow (hm i).ne'])
    have j := gp.trans_le (maxa bu)
    simp [G,q] at j
  refine ⟨a,ga,?_⟩
  intro y hy
  obtain ⟨c,hc,cy⟩ := norm y hy
  have ub := (div_le_div_iff₀ ((diagReg hf (gu _ cy) n).1 z) pa).mp (maxa cy)
  have sc : geom μ (c • y) = c^n * geom μ y := by
    unfold geom
    simp only [Pi.smul_apply,smul_eq_mul,Real.mul_rpow hc.le (hy _).le, prod_mul_distrib]
    rw [← Real.rpow_sum_of_pos hc,ht,Real.rpow_natCast] 
  rw [sc,detScale,mul_assoc,mul_left_comm (geom μ a)] at ub
  exact le_of_mul_le_mul_left ub (pow_pos hc _)

lemma geoUnique {μ : Vec I} (hm : Full μ) (hx : Full x) (hy : Full y)
    (ub : geom μ y ≤ geom μ x)
    (eq : ∑ i, μ i * (x i / y i) = ∑ i, μ i) : x = y := by
  have L := Real.log_le_log (geoPos hy) ub
  rw [geoLog hx,geoLog hy] at L
  by_contra ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have neg : (∑ i, μ i * Real.log (x i / y i)) <
      ∑ i, μ i * (x i / y i - 1) := by
    apply sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hx i) (hy i))) (hm i).le
    · refine ⟨j,mem_univ j,mul_lt_mul_of_pos_left ?_ (hm j)⟩
      exact Real.log_lt_sub_one_of_pos (div_pos (hx j) (hy j))
        (fun e => hj ((div_eq_one_iff_eq (hy j).ne').mp e))
  simp only [Real.log_div (hx _).ne' (hy _).ne',mul_sub,mul_one,sum_sub_distrib,eq] at neg
  linarith

lemma fitted [Nonempty I] {μ : Vec I} (hm : Full μ) (hf : Regular e f)
    {n : ℕ} (ht : ∑ i, μ i = (n:ℝ)+1) (z : S) :
    ∃ a : Vec I, Full a ∧
      (∀ y : Vec I, Full y → geom μ y * diag e a f (n+1) z ≤ geom μ a * diag e y f (n+1) z) ∧
      ∀ i, a i / μ i * diag e a f n (z + e i) = diag e a f (n+1) z / ((n:ℝ)+1) := by
  have ht' : ∑ i, μ i = ((n+1:ℕ):ℝ) := by simpa using ht
  obtain ⟨a,ha,maxa⟩ := normalize hm hf ht' z
  refine ⟨a,ha,maxa,?_⟩
  let g := fun i => diag e a f n (z + e i)
  have pg : Full g := fun i => (diagReg hf ha.good n).1 _
  let v := diag e a f (n+1) z
  have pv : 0 < v := (diagReg hf ha.good (n+1)).1 z
  let c := v / ((n:ℝ)+1)
  have pc : 0 < c := by unfold c; positivity
  let y := fun i => μ i * c / g i
  have py : Full y := fun i => div_pos (mul_pos (hm i) pc) (pg i)
  have eq : D e y (diag e a f n) z = v := by
    change (∑ i, μ i * c / g i * g i) = v
    simp only [div_mul_cancel₀ _ (pg _).ne',← sum_mul,ht]
    exact mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)
  have bd : diag e y f (n+1) z ≤ v := by
    simpa using tangent hf py.good ha.good n z (c:=1) zero_le_one (by rw [one_mul]; exact eq.le)
  have cmp := (maxa y py).trans (mul_le_mul_of_nonneg_left bd (geoPos (μ:=μ) ha).le)
  have ee : a = y := by
    apply geoUnique hm ha py
    · exact le_of_mul_le_mul_right cmp pv
    calc
      _ = (∑ i, a i * g i) / c := by
        rw [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro i _
        have h1 := hm i
        have h2 := pg i
        unfold y
        field_simp
      _ = _ := by
        change v / (v / ((n:ℝ)+1)) = _
        rw [ht]
        field_simp
  intro i
  change a i / μ i * g i = c
  rw [congrFun ee i]
  have h1 := hm i
  have h2 := pg i
  unfold y
  field_simp

#print axioms fitted
/- Section 5. Turn the fitted vector into a comparison valid at every
common law for the chosen tilted functional. -/
def Law (v : Vec I) := (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

lemma Law.good (hx : Law x) : Good x := by
  refine ⟨hx.1,?_⟩
  by_contra! hn
  have h := sum_nonpos (s:=univ) (fun i _ => hn i)
  rw [hx.2] at h
  exact one_pos.not_ge h

lemma rowBound {a : ℝ} (ha : 0 < a) (hx : Law x) (hc : Full y) :
    Real.log a ≤ ∑ i, (a*x i / y i - x i + x i * Real.log (y i)) := by
  calc
    _ = ∑ i, x i * Real.log a := by rw [← sum_mul,hx.2,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have l := Real.log_le_sub_one_of_pos (div_pos ha (hc i))
      rw [Real.log_div ha.ne' (hc i).ne'] at l
      have p := mul_le_mul_of_nonneg_left l (hx.1 i)
      rw [mul_comm a, mul_div_assoc]
      linarith

lemma scaledLog {xs : List (Vec I)} {b : ℝ} (sc : Scaled xs y b)
    (law : ∀ x ∈ xs, Law x) :
    0 < b ∧ (∀ i, 0 ≤ y i ∧ (y i = 0 → xs.sum i = 0)) ∧
    ∀ c : Vec I, Full c → Real.log b ≤
      ∑ i, (y i / c i - xs.sum i + xs.sum i * Real.log (c i)) := by
  induction sc with
  | nil => simp
  | @cons xs y x a b ha _ ih =>
    obtain ⟨pb,ny,lower⟩ := ih (fun v hv => law v (List.mem_cons_of_mem _ hv))
    have hx := law x (by simp)
    refine ⟨mul_pos ha pb, ?_, ?_⟩
    · intro i
      have u := mul_nonneg ha.le (hx.1 i)
      have v := (ny i).1
      simp only [List.sum_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      refine ⟨add_nonneg u v,?_⟩
      intro h
      have k : a*x i = 0 := by linarith
      rw [(mul_eq_zero.mp k).resolve_left ha.ne',(ny i).2 (by linarith),add_zero]
    intro c hc
    rw [Real.log_mul ha.ne' pb.ne']
    apply (add_le_add (rowBound ha hx hc) (lower c hc)).trans
    rw [← sum_add_distrib,List.sum_cons]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

omit [Fintype I] in
lemma unmap {xs : List (Vec I)} {t : Vec I} {b : ℝ}
    (sc : Scaled (xs.map fun v => t * v) y b) :
    ∃ u, Scaled xs u b ∧ y = t * u := by
  induction xs generalizing y b with
  | nil =>
    simp only [List.map_nil] at sc
    cases sc
    exact ⟨0,Scaled.nil,(mul_zero _).symm⟩
  | cons x xs ih =>
    rw [List.map_cons] at sc
    cases sc with
    | @cons _ v _ a b ha hs =>
      obtain ⟨u,hu,rfl⟩ := ih hs
      refine ⟨_,Scaled.cons ha hu,?_⟩
      funext i
      simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring

lemma geoScaled {xs : List (Vec I)} {a : Vec I} {b : ℝ}
    (sc : Scaled (xs.map fun v => (a / xs.sum) * v) y b)
    (law : ∀ x ∈ xs, Law x) (hs : Full xs.sum) (ha : Full a) :
    Full y ∧ b * geom xs.sum a ≤ geom xs.sum y := by
  obtain ⟨u,su,rfl⟩ := unmap sc
  obtain ⟨pb,nu,low⟩ := scaledLog su law
  have pu : Full u := fun i => lt_of_le_of_ne (nu i).1
    (fun he => (hs i).ne' ((nu i).2 he.symm))
  let c := u / xs.sum
  have pc : Full c := fun i => div_pos (pu i) (hs i)
  have py : Full (a/xs.sum*u) := fun i => mul_pos (div_pos (ha i) (hs i)) (pu i)
  refine ⟨py,(Real.log_le_log_iff (mul_pos pb (geoPos ha)) (geoPos py)).mp ?_⟩
  rw [Real.log_mul pb.ne' (geoPos ha).ne',geoLog ha,geoLog py]
  apply (add_le_add_left (low c pc) _).trans
  rw [← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  have eq : u i / c i = xs.sum i := by
    have p := pu i
    have m := hs i
    change u i / (u i / xs.sum i) = _
    field_simp
  have e : (a / xs.sum * u) i = a i * c i := by
    change a i / xs.sum i * u i = a i * (u i / xs.sum i)
    ring
  rw [eq,e,Real.log_mul (ha i).ne' (pc i).ne']
  ring

#print axioms geoScaled
lemma totalLaw {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x) :
    ∑ i, xs.sum i = (xs.length:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,Pi.add_apply,sum_add_distrib,(law x (by simp)).2,
      ih (fun v hv => law v (List.mem_cons_of_mem _ hv)),List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

omit [Fintype I] in
lemma goodMul {t : Vec I} (ht : Full t) (hx : Good x) : Good (t*x) := by
  obtain ⟨i,hi⟩ := hx.2
  exact ⟨fun j => mul_nonneg (ht j).le (hx.1 j),i,mul_pos (ht i) hi⟩

theorem separation [Nonempty I] {xs : List (Vec I)} (hf : Regular e f)
    (law : ∀ x ∈ xs, Law x) (hs : Full xs.sum) (z : S) :
    ∃ t : Vec I, Full t ∧ ∀ r : Vec I, Law r →
      diag e (t*r) f xs.length z ≤ expectation e f (xs.map fun v => t*v) z := by
  have tl := totalLaw law
  cases hn : xs.length with
  | zero =>
    rw [hn,Nat.cast_zero] at tl
    exact ((sum_pos (s:=univ) (fun i _ => hs i) univ_nonempty).ne' tl).elim
  | succ n =>
    rw [hn,Nat.cast_add,Nat.cast_one] at tl
    obtain ⟨a,ha,maxa,fit⟩ := fitted hs hf tl z
    let t := a / xs.sum
    have pt : Full t := fun i => div_pos (ha i) (hs i)
    refine ⟨t,pt,?_⟩
    intro r hr
    let d : ℝ := (n:ℝ)+1
    have pd : 0 < d := by unfold d; positivity
    let v := diag e a f (n+1) z
    have pv : 0 < v := (diagReg hf ha.good (n+1)).1 z
    have upper : diag e (t*r) f (n+1) z ≤ (1/d)^(n+1) * v := by
      apply tangent hf (goodMul pt hr.good) ha.good n z (by positivity)
      apply le_of_eq
      calc
        _ = ∑ i, r i * (v/d) := by
          apply sum_congr rfl
          intro i _
          change a i / xs.sum i * r i * diag e a f n (z+e i) = _
          rw [mul_comm _ (r i),mul_assoc,fit]
        _ = _ := by rw [← sum_mul,hr.2]; unfold d v; ring
    apply upper.trans
    apply coefficient hf
    · intro x hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      exact goodMul pt (law w hw).good
    intro y b sc
    obtain ⟨py,bnd⟩ := geoScaled sc law hs ha
    rw [List.length_map,hn,Nat.cast_add,Nat.cast_one]
    have m := (mul_le_mul_of_nonneg_right bnd pv.le).trans (maxa y py)
    rw [mul_comm b,mul_assoc] at m
    have j := le_of_mul_le_mul_left m (geoPos ha)
    have k : (1/d)^(n+1) * v * d^(n+1) * b = b*v := by
      rw [div_pow,one_pow]
      field_simp
    rw [k]
    exact j

#print axioms separation

/- Section 6. Counts, their factorials and the inverse factorial kernel. -/
abbrev Count (I : Type) := I → ℕ
variable [DecidableEq I]

def unitC (i : I) : Count I := fun j => if j = i then 1 else 0
def fac (z : Count I) : ℝ := ∏ i, ((z i).factorial:ℝ)
def mono (t : Vec I) (z : Count I) : ℝ := ∏ i, (t i)^(z i)
def ker (β : ℝ) (z : Count I) : ℝ := 1 / (fac z)^β

omit [DecidableEq I] in
lemma facPos (z : Count I) : 0 < fac z :=
  prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _

lemma facStep (z : Count I) (i : I) :
    fac (z + unitC i) = fac z * ((z i:ℝ)+1) := by
  have h : ∀ j, (((z + unitC i) j).factorial:ℝ) =
      ((z j).factorial:ℝ) * (if j = i then ((z i:ℝ)+1) else 1) := by
    intro j
    by_cases he : j = i
    · subst j
      simp [unitC,Nat.factorial_succ,mul_comm]
    simp [unitC,he]
  unfold fac
  simp_rw [h]
  rw [prod_mul_distrib]
  simp

lemma monoStep (t : Vec I) (z : Count I) (i : I) :
    mono t (z + unitC i) = mono t z * t i := by
  have h : ∀ j, t j ^ ((z + unitC i) j) =
      t j ^ (z j) * (if j = i then t i else 1) := by
    intro j
    by_cases he : j = i
    · subst j; simp [unitC,pow_succ]
    simp [unitC,he]
  unfold mono
  simp_rw [h]
  rw [prod_mul_distrib]
  simp

omit [DecidableEq I] in
lemma kerPos (β : ℝ) (z : Count I) : 0 < ker β z :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (facPos z) _)

def rate (β : ℝ) (m : ℕ) := 1 / ((m:ℝ)+1)^β

lemma kerStep (β : ℝ) (z : Count I) (i : I) :
    ker β (z + unitC i) = ker β z * rate β (z i) := by
  unfold ker rate
  rw [facStep,Real.mul_rpow (facPos _).le (by positivity),div_mul_div_comm,one_mul]

lemma ratePos (β : ℝ) (m : ℕ) : 0 < rate β m := by unfold rate; positivity

lemma rateLt {β : ℝ} (p : 0 < β) (m : ℕ) : rate β (m+1) < rate β m := by
  unfold rate
  apply one_div_lt_one_div_of_lt (by positivity)
  exact Real.rpow_lt_rpow (by positivity) (by push_cast; linarith) p

theorem kerRegular {β : ℝ} (p : 0 < β) : Regular (unitC (I:=I)) (ker β) := by
  refine ⟨kerPos β,?_⟩
  intro z
  let A := H unitC (ker β) z
  let t := fun i => rate β (z i)
  let l := fun v : Vec I => ∑ i, v i * t i
  have hp : Pos A := fun i j => kerPos _ _
  apply changeBase (Hsym _ _ _) hp l
  · intro u v c
    simp only [l,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  · intro u hu
    exact weighted hu (fun _ => ratePos _ _)
  intro v hv nz
  have q : ∀ i, V A v i = -(ker β z * t i * (t i - rate β (z i+1))) * v i := by
    intro i
    have row : ∀ j, A i j * v j = ker β z * t i * (v j * t j) -
        (if j = i then ker β z * t i * (t i-rate β (z i+1)) * v i else 0) := by
      intro j
      unfold A H t
      rw [kerStep,kerStep]
      by_cases e : j = i
      · subst j; simp [unitC]; ring
      simp [unitC,e]
      ring
    unfold V
    simp_rw [row]
    rw [sum_sub_distrib, ← mul_sum,show (∑ j, v j * t j) = 0 from hv]
    simp
  change (∑ i, v i * V A v i) < 0
  have eq : ∀ i, v i * V A v i =
      -(ker β z * t i * (t i-rate β (z i+1)) * (v i)^2) := by
    intro i
    rw [q]; ring
  simp_rw [eq]
  rw [sum_neg_distrib,neg_lt_zero]
  have pp : ∀ i, 0 < ker β z * t i * (t i - rate β (z i+1)) := fun i =>
    mul_pos (mul_pos (kerPos _ _) (ratePos _ _)) (sub_pos.mpr (rateLt p _))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact sum_pos' (fun j _ => mul_nonneg (pp j).le (sq_nonneg _))
    ⟨i,mem_univ i,mul_pos (pp i) (sq_pos_of_ne_zero hi)⟩

#print axioms kerRegular
/- Section 7. Masses of individual observations and the multinomial formula. -/
def hit (z v : Count I) : ℝ := if v = z then 1 else 0
def total (z : Count I) := ∑ i, z i
def outcomes (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  (Fintype.piFinset fun _ : I => range (n+1)).filter (fun z => total z = n)

lemma memOut (z : Count I) (n : ℕ) : z ∈ outcomes I n ↔ total z = n := by
  unfold outcomes
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range,← h]
  exact Nat.lt_succ_of_le (single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) (mem_univ i))

lemma increment (z : Count I) (i : I) : total (z + unitC i) = total z + 1 := by
  simp [total,unitC,sum_add_distrib]

lemma impossible (r : Vec I) (z a : Count I) (i : I) (h : z i < a i) (n : ℕ) :
    diag unitC r (hit z) n a = 0 := by
  induction n generalizing a with
  | zero =>
    have ne : a ≠ z := fun he => h.ne (congrFun he.symm i)
    simp [diag,hit,ne]
  | succ n ih =>
    apply sum_eq_zero
    intro j _
    rw [ih _ (lt_of_lt_of_le h (Nat.le_add_right _ _)),mul_zero]

lemma iidFormula (r : Vec I) (z a : Count I) (n : ℕ) (h : total z = n) :
    diag unitC r (hit (a+z)) n a = (n.factorial:ℝ) * mono r z / fac z := by
  induction n generalizing a z with
  | zero =>
    have ze : z = 0 := by
      funext i
      have hi : z i ≤ total z := single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact Nat.eq_zero_of_le_zero (hi.trans h.le)
    simp [ze,diag,hit,mono,fac]
  | succ n ih =>
    have one : ∀ i, r i * diag unitC r (hit (a+z)) n (a+unitC i) =
        z i * ((n.factorial:ℝ) * mono r z / fac z) := by
      intro i
      by_cases hz : z i = 0
      · have lt : (a+z) i < (a + unitC i) i := by simp [unitC,hz]
        rw [impossible r _ _ i lt n,hz]; simp
      obtain ⟨u,hu⟩ : ∃ u, z = u + unitC i := by
        refine ⟨z - unitC i,?_⟩
        symm
        funext j
        change z j - unitC i j + unitC i j = z j
        apply Nat.sub_add_cancel
        by_cases he : j = i
        · subst j; simp [unitC]; omega
        simp [unitC,he]
      subst z
      rw [increment] at h
      rw [← add_assoc,add_right_comm a,ih _ _ (Nat.succ.inj h),monoStep,facStep]
      simp only [Pi.add_apply,unitC,ite_true,Nat.cast_add,Nat.cast_one]
      have pu := facPos u
      field_simp
    change (∑ i, r i * diag unitC r (hit (a+z)) n (a+unitC i)) = _
    simp_rw [one]
    rw [← sum_mul,← Nat.cast_sum,show ∑ i, z i = n+1 from h,Nat.factorial_succ,Nat.cast_mul]
    ring

def mass (xs : List (Vec I)) (z : Count I) := expectation unitC (hit z) xs 0

lemma iidEval (r : Vec I) (n : ℕ) (g : Count I → ℝ) (a : Count I) :
    expectation unitC g (List.replicate n r) a = diag unitC r g n a := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,expectation,ih,cross,diag]

lemma iidMass (r : Vec I) (n : ℕ) (z : Count I) (h : total z = n) :
    mass (List.replicate n r) z = (n.factorial:ℝ)*mono r z / fac z := by
  unfold mass
  rw [iidEval]
  simpa only [zero_add] using iidFormula r z 0 n h

#print axioms iidMass
lemma pull (xs : List (Vec I)) (r : Vec I) (g : Count I → ℝ) :
    expectation unitC (D unitC r g) xs = D unitC r (expectation unitC g xs) := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => rw [expectation,commute,ih,expectation]

lemma nonnegMass {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x) (z : Count I) :
    0 ≤ mass xs z := by
  suffices h : ∀ v, 0 ≤ expectation unitC (hit z) xs v from h _
  induction xs with
  | nil =>
    intro v
    simp only [expectation,hit]
    split <;> norm_num
  | cons x xs ih =>
    intro v
    rw [expectation,pull]
    exact sum_nonneg fun i _ => mul_nonneg ((law x (by simp)).1 i)
      (ih (fun w hw => law w (List.mem_cons_of_mem _ hw)) _)

lemma collect (xs : List (Vec I)) (t : Vec I) (g : Count I → ℝ) (a : Count I) (n : ℕ)
    (sz : total a + xs.length = n) :
    mono t a * expectation unitC g (xs.map fun v => t*v) a =
    ∑ z ∈ outcomes I n, (mono t z * g z * expectation unitC (hit z) xs a) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.length_nil,add_zero] at sz
    simp only [List.map_nil,expectation,hit,mul_ite,mul_one,mul_zero,
      sum_ite_eq, (memOut a n).mpr sz,ite_true]
  | cons x xs ih =>
    rw [List.map_cons,expectation,pull]
    simp only [expectation,pull,D,mul_sum]
    rw [sum_comm (s:=outcomes I n)]
    apply sum_congr rfl
    intro i _
    have h : total (a+unitC i)+xs.length = n := by
      rw [increment]; rw [List.length_cons] at sz; omega
    have b := congrArg (fun c : ℝ => x i * c) (ih _ h)
    simp only [monoStep,mul_sum] at b
    calc
      _ = x i * (mono t a * t i * expectation unitC g (List.map (fun v => t*v) xs) (a+unitC i)) := by
        simp only [Pi.mul_apply]; ring
      _ = _ := b.trans (sum_congr rfl (fun j _ => by ring))

lemma atoms (xs : List (Vec I)) (t : Vec I) (g : Count I → ℝ) :
    expectation unitC g (xs.map fun v => t*v) 0 =
    ∑ z ∈ outcomes I xs.length, (mono t z * g z * mass xs z) := by
  have a := collect xs t g 0 xs.length (by simp [total])
  rw [show mono t 0 = 1 by simp [mono], one_mul] at a
  exact a

lemma compareAtoms [Nonempty I] {xs : List (Vec I)} {β : ℝ}
    (hβ : 0 < β) (law : ∀ x ∈ xs, Law x) (hs : Full xs.sum) :
    ∃ t : Vec I, Full t ∧ ∀ r : Vec I, Law r →
    (∑ z ∈ outcomes I xs.length, mono t z * ker β z * mass (List.replicate xs.length r) z) ≤
    ∑ z ∈ outcomes I xs.length, mono t z * ker β z * mass xs z := by
  obtain ⟨t,pt,sep⟩ := separation (kerRegular hβ) law hs 0
  refine ⟨t,pt,?_⟩
  intro r hr
  have eq := atoms (List.replicate xs.length r) t (ker β)
  rw [List.length_replicate,List.map_replicate,iidEval] at eq
  rw [← atoms,← eq]
  exact sep r hr

#print axioms compareAtoms
/- Section 8. Strict convexity at a positive comparison mass. -/
theorem pow_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 1 < a) (hne : x ≠ 1) :
    1 + a * (x - 1) < x ^ a := by
  have ap : 0 < a := by linarith
  rcases hx.eq_or_lt with he|hp
  · subst x
    rw [Real.zero_rpow ap.ne']
    linarith
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero.mpr ⟨hp.ne',hne,by linarith⟩
  have hz : 0 ≠ Real.log x * a := (mul_ne_zero hlog ap.ne').symm
  have hs := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Real.log x * a))
    hz (show 0 < (a-1)/a from div_pos (by linarith) ap)
    (show 0 < 1/a from by positivity) (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hs
  rw [show (1:ℝ)/a * (Real.log x * a) = Real.log x by field_simp,
      Real.exp_log hp, ← Real.rpow_def_of_pos hp] at hs
  field_simp at hs
  linarith

theorem strict_tangent {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ha : 1 < a) (hne : x ≠ y) :
    y ^ a + a * (y ^ (a-1) * (x-y)) < x ^ a := by
  have h := pow_tangent (div_nonneg hx hy.le) ha
    (show x/y ≠ 1 from fun e => hne ((div_eq_one_iff_eq hy.ne').mp e))
  rw [Real.div_rpow hx hy.le] at h
  have b := (lt_div_iff₀ (Real.rpow_pos_of_pos hy a)).mp h
  rw [Real.rpow_sub_one hy.ne']
  convert b using 1
  field_simp

omit [DecidableEq I] in
lemma monoPos {r : Vec I} (pr : Full r) (z : Count I) : 0 < mono r z :=
  prod_pos fun i _ => pow_pos (pr i) _

lemma iidPos {r : Vec I} (pr : Full r) (n : ℕ) (z : Count I)
    (hz : z ∈ outcomes I n) : 0 < mass (List.replicate n r) z := by
  rw [iidMass r n z ((memOut _ _).mp hz)]
  exact div_pos (mul_pos (by exact_mod_cast Nat.factorial_pos n) (monoPos pr z)) (facPos _)

omit [DecidableEq I] in
lemma matchMono {u : Vec I} {β : ℝ} (pu : Full u) (pβ : 0 < β)
    (s : ℝ) (ps : 0 < s) (z : Count I) :
    (mono (fun i => u i ^ β⁻¹ / s) z)^β = mono u z / (s ^ total z)^β := by
  unfold mono total
  rw [show (∏ i, (u i ^ β⁻¹ / s) ^ z i) =
      (∏ i, (u i ^ β⁻¹) ^ z i) / s ^ ∑ i, z i by
        simp only [div_pow,prod_div_distrib,prod_pow_eq_pow_sum]]
  rw [Real.div_rpow (prod_nonneg (fun i _ => pow_nonneg
        (Real.rpow_pos_of_pos (pu i) _).le _)) (pow_nonneg ps.le _)]
  congr 1
  rw [← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg
    (Real.rpow_pos_of_pos (pu i) _).le _)]
  apply prod_congr rfl
  intro i _
  rw [← Real.rpow_natCast_mul (Real.rpow_pos_of_pos (pu i) _).le, mul_comm,
    Real.rpow_mul_natCast (Real.rpow_pos_of_pos (pu i) _).le,
    ← Real.rpow_mul (pu i).le, inv_mul_cancel₀ pβ.ne', Real.rpow_one]

lemma normalizedWeights [Nonempty I] {u : Vec I} {β : ℝ} (pu : Full u)
    (pβ : 0 < β) (n : ℕ) :
    ∃ r : Vec I, Law r ∧ Full r ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ outcomes I n,
      mass (List.replicate n r) z ^ β = c * (mono u z * ker β z) := by
  let s := ∑ i, u i ^ β⁻¹
  have ps : 0 < s := sum_pos (fun i _ => Real.rpow_pos_of_pos (pu i) _) univ_nonempty
  let r := fun i => u i ^ β⁻¹ / s
  have pr : Full r := fun i => div_pos (Real.rpow_pos_of_pos (pu i) _) ps
  have pn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨r,⟨pr.good.1,?_⟩,pr, (n.factorial:ℝ)^β/(s^n)^β, by positivity,?_⟩
  · unfold r
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ ps.ne'
  intro z hz
  have h := (memOut _ _).mp hz
  rw [iidMass r n z h,Real.div_rpow (mul_pos pn (monoPos pr z)).le (facPos z).le,
    Real.mul_rpow pn.le (monoPos pr z).le,matchMono pu pβ s ps,h]
  unfold ker
  ring

def powerSum (α : ℝ) (xs : List (Vec I)) :=
  ∑ z ∈ outcomes I xs.length, (mass xs z)^α

theorem finiteOrders [Nonempty I] {xs : List (Vec I)} {α : ℝ}
    (ha : 1 < α) (law : ∀ x ∈ xs, Law x) (hs : Full xs.sum) :
    ∃ r : Vec I, Law r ∧ Full r ∧
      powerSum α (List.replicate xs.length r) ≤ powerSum α xs ∧
      (powerSum α (List.replicate xs.length r) = powerSum α xs →
       ∀ z ∈ outcomes I xs.length, mass (List.replicate xs.length r) z = mass xs z) := by
  have pβ := sub_pos.mpr ha
  obtain ⟨t,pt,sep⟩ := compareAtoms pβ law hs
  obtain ⟨r,lr,pr,c,pc,h⟩ := normalizedWeights pt pβ xs.length
  let M := mass (List.replicate xs.length r)
  let T := outcomes I xs.length
  have supp : 0 ≤ ∑ z ∈ T, M z ^ (α-1) * (mass xs z - M z) := by
    have eq : ∀ z ∈ T, M z ^ (α-1) * (mass xs z - M z) =
        c * (mono t z * ker (α-1) z * mass xs z - mono t z * ker (α-1) z * M z) := by
      intro z hz
      unfold M
      rw [h z hz]; ring
    rw [sum_congr rfl eq,← mul_sum,sum_sub_distrib]
    exact mul_nonneg pc.le (sub_nonneg.mpr (sep r lr))
  refine ⟨r,lr,pr,?_⟩
  unfold powerSum
  rw [List.length_replicate]
  by_cases same : ∀ z ∈ T, M z = mass xs z
  · exact ⟨(sum_congr rfl (fun z hz => congrArg (fun a : ℝ => a^α) (same z hz))).le,
      fun _ => same⟩
  have strict : (∑ z ∈ T, (M z ^ α + α * (M z ^ (α-1) * (mass xs z-M z)))) <
      ∑ z ∈ T, (mass xs z)^α := by
    apply sum_lt_sum
    · intro z hz
      by_cases e : mass xs z = M z
      · simp [e]
      exact (strict_tangent (nonnegMass law z) (iidPos pr _ z hz) ha e).le
    · push Not at same
      obtain ⟨z,hz,ne⟩ := same
      exact ⟨z,hz,strict_tangent (nonnegMass law z) (iidPos pr _ z hz) ha (Ne.symm ne)⟩
  rw [sum_add_distrib,← mul_sum] at strict
  have lt := lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans ha.le) supp)) strict
  exact ⟨lt.le,fun h => (lt.ne h).elim⟩

#print axioms finiteOrders

/- Section 9. Continuity at unused symbols and the order-infinity limit. -/
lemma contMass (n : ℕ) (z : Count I) :
    Continuous (fun r => mass (List.replicate n r) z) := by
  simp only [mass,iidEval]
  exact contDiag _ _ _ _

omit [DecidableEq I] in
lemma compactLaw : IsCompact {r : Vec I | Law r} := by
  apply (isCompact_Icc (a:=(0:Vec I)) (b:=1)).of_isClosed_subset
  · exact (isClosed_Ici (a:=(0:Vec I))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  · intro x h
    exact ⟨h.1,fun i => (single_le_sum (f:=x) (fun j _ => h.1 j) (mem_univ i)).trans h.2.le⟩

lemma nonemptyOut [Nonempty I] (n : ℕ) : (outcomes I n).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨fun j => if j = i then n else 0, (memOut _ _).mpr ?_⟩
  simp [total]

omit [DecidableEq I] in
lemma repLaw (n : ℕ) (hr : Law x) : ∀ v ∈ List.replicate n x, Law v := by
  intro v h
  have e := List.mem_replicate.mp h
  exact e.2.symm ▸ hr

def peak [Nonempty I] (xs : List (Vec I)) :=
  (outcomes I xs.length).sup' (nonemptyOut _) (mass xs)

lemma contPeak [Nonempty I] (n : ℕ) :
    Continuous (fun r : Vec I => peak (List.replicate n r)) := by
  simp only [peak,List.length_replicate]
  have c := Continuous.finset_sup' (f:=fun (z : Count I) (r : Vec I) =>
    mass (List.replicate n r) z) (nonemptyOut (I:=I) n) (fun z _ => contMass _ z)
  convert c using 1
  funext r
  rw [Finset.sup'_apply]

lemma peakPower [Nonempty I] {xs : List (Vec I)}
    (law : ∀ x ∈ xs, Law x) (k : ℕ) :
    0 ≤ peak xs ∧ peak xs ^ k ≤ powerSum (k:ℝ) xs ∧
      powerSum (k:ℝ) xs ≤ ((outcomes I xs.length).card:ℝ) * peak xs ^ k := by
  obtain ⟨z,hz,eq⟩ := exists_mem_eq_sup' (nonemptyOut (I:=I) xs.length) (mass xs)
  simp only [powerSum,Real.rpow_natCast]
  refine ⟨by unfold peak; rw [eq]; exact nonnegMass law z, ?_, ?_⟩
  · unfold peak
    rw [eq]
    exact single_le_sum (f:=fun w => (mass xs w)^k)
      (fun w _ => pow_nonneg (nonnegMass law w) k) hz
  · simpa only [nsmul_eq_mul] using sum_le_card_nsmul (outcomes I xs.length)
      (fun w => (mass xs w)^k) (peak xs ^ k)
      (fun w hw => pow_le_pow_left₀ (nonnegMass law w) (le_sup' (mass xs) hw) k)

lemma limitCompare {a b c : ℝ} (pa : 0 ≤ a) (pc : 0 < c)
    (h : ∀ k : ℕ, 1 < k → b^k ≤ c*a^k) : b ≤ a := by
  by_contra! hb
  have pb := pa.trans_lt hb
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr pc)
    ((div_lt_one pb).mpr hb)
  have u := (pow_le_pow_of_le_one (div_nonneg pa pb.le)
    ((div_lt_one pb).mpr hb).le (show m ≤ m+2 by omega)).trans_lt hm
  rw [div_pow,div_lt_div_iff₀ (pow_pos pb _) pc] at u
  linarith only [u,h (m+2) (by omega)]

omit [DecidableEq I] in
lemma uniformLaw [Nonempty I] : ∃ r : Vec I, Law r ∧ Full r := by
  have p : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => (Fintype.card I:ℝ)⁻¹, ⟨fun _ => (inv_pos.mpr p).le,by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ p.ne']⟩,fun _ => inv_pos.mpr p⟩

lemma contPower (n : ℕ) {α : ℝ} (ha : 1 < α) :
    Continuous (fun r : Vec I => powerSum α (List.replicate n r)) := by
  simp only [powerSum,List.length_replicate]
  exact continuous_finsetSum _ (fun z _ => (contMass n z).rpow_const
    (fun _ => Or.inr (zero_le_one.trans ha.le)))

open scoped Topology
theorem allFinite [Nonempty I] {xs : List (Vec I)} {α : ℝ}
    (ha : 1 < α) (law : ∀ x ∈ xs, Law x) :
    ∃ r : Vec I, Law r ∧ powerSum α (List.replicate xs.length r) ≤ powerSum α xs := by
  obtain ⟨q,lq,pq⟩ := uniformLaw (I:=I)
  cases xs with
  | nil => exact ⟨q,lq,le_rfl⟩
  | cons x xs =>
    obtain ⟨r,lr,mi⟩ := compactLaw.exists_isMinOn ⟨q,lq⟩
      (contPower (I:=I) (xs.length+1) ha).continuousOn
    refine ⟨r,lr,?_⟩
    let X := fun t : ℝ => (1-t) • x + t • q
    let g := fun t => powerSum α (X t :: xs)
    have co : Continuous g := by
      unfold g powerSum
      simp only [List.length_cons]
      apply continuous_finsetSum
      intro z _
      apply Continuous.rpow_const _ (fun _ => Or.inr (zero_le_one.trans ha.le))
      simp only [mass,expectation,pull,D,X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact continuous_finsetSum _ fun _ _ =>
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).mul continuous_const
    have x0 : X 0 = x := by simp [X]
    rw [← x0]
    apply ge_of_tendsto (co.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    apply Filter.eventually_of_mem (U:=Set.Ioo (0:ℝ) 1)
      (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1,zero_lt_one,Set.Subset.rfl⟩)
    intro t ht
    have lx := law x (by simp)
    have px : Full (X t) := fun i =>
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (lx.1 i)) (mul_pos ht.1 (pq i))
    have lt : Law (X t) := by
      refine ⟨px.good.1,?_⟩
      simp only [X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,lq.2,lx.2]
      ring
    have tail : ∀ v ∈ xs, Law v := fun v hv => law v (List.mem_cons_of_mem _ hv)
    have ne : 0 ≤ xs.sum := List.sum_nonneg (fun v hv => (tail v hv).1)
    have pos : Full (X t :: xs).sum := by
      rw [List.sum_cons]
      exact fun i => add_pos_of_pos_of_nonneg (px i) (ne i)
    obtain ⟨a,la,_,le,_⟩ := finiteOrders ha (List.forall_mem_cons.mpr ⟨lt,tail⟩) pos
    exact (mi la).trans le

theorem infinity [Nonempty I] {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x) :
    ∃ r : Vec I, Law r ∧ peak (List.replicate xs.length r) ≤ peak xs := by
  obtain ⟨q,lq,_⟩ := uniformLaw (I:=I)
  obtain ⟨r,lr,mi⟩ := compactLaw.exists_isMinOn ⟨q,lq⟩ (contPeak (I:=I) xs.length).continuousOn
  refine ⟨r,lr,?_⟩
  have pc : 0 < ((outcomes I xs.length).card:ℝ) := by
    exact_mod_cast card_pos.mpr (nonemptyOut (I:=I) xs.length)
  apply limitCompare (peakPower law 2).1 pc
  intro k hk
  obtain ⟨a,la,le⟩ := allFinite (α:=(k:ℝ)) (by exact_mod_cast hk) law
  exact (pow_le_pow_left₀ (peakPower (repLaw xs.length lr) k).1 (mi la) k).trans
    ((peakPower (repLaw xs.length la) k).2.1.trans (le.trans (peakPower law k).2.2))

#print axioms allFinite
#print axioms infinity


/- Section 10. Recover rows from equality with a multinomial by testing a
linear form that vanishes on a chosen row. -/
def linear (t x : Vec I) := ∑ i, t i * x i

lemma evalOnes (t : Vec I) (xs : List (Vec I)) (a : Count I) :
    expectation unitC (fun _ => 1) (xs.map fun v => t * v) a =
      (xs.map (linear t)).prod := by
  induction xs generalizing a with
  | nil => simp [expectation]
  | cons x xs ih =>
    rw [List.map_cons,expectation,pull,List.map_cons,List.prod_cons]
    simp only [D,ih,linear,Pi.mul_apply,sum_mul]

theorem identify {xs : List (Vec I)} {r : Vec I} (law : ∀ x ∈ xs, Law x)
    (lr : Law r)
    (same : ∀ z ∈ outcomes I xs.length, mass (List.replicate xs.length r) z = mass xs z) :
    ∀ x ∈ xs, x = r := by
  intro x hx
  have lx := law x hx
  funext i
  let t : Vec I := fun j => (if j = i then 1 else 0) - x i
  have val : ∀ v, Law v → linear t v = v i - x i := by
    intro v lv
    simp only [linear,t,sub_mul,sum_sub_distrib,← mul_sum,lv.2]
    simp
  have hz : (xs.map (linear t)).prod = 0 := by
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨x,hx,by rw [val x lx,sub_self]⟩
  have a := atoms xs t (fun _ => 1)
  rw [evalOnes,hz] at a
  have b := atoms (List.replicate xs.length r) t (fun _ => 1)
  rw [evalOnes,List.map_replicate,List.prod_replicate,List.length_replicate] at b
  have h : (linear t r)^xs.length = 0 := by
    rw [b,a]
    apply sum_congr rfl
    intro z h
    rw [same z h]
  rw [val r lr] at h
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)).symm

theorem strictFinite [Nonempty I] {xs : List (Vec I)} {α : ℝ}
    (ha : 1 < α) (law : ∀ x ∈ xs, Law x) (hs : Full xs.sum)
    (different : ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y) :
    ∃ r : Vec I, Law r ∧ powerSum α (List.replicate xs.length r) < powerSum α xs := by
  obtain ⟨r,lr,_,le,eq⟩ := finiteOrders ha law hs
  refine ⟨r,lr,le.lt_of_ne ?_⟩
  intro h
  have all := identify law lr (eq h)
  obtain ⟨x,hx,y,hy,ne⟩ := different
  exact ne ((all x hx).trans (all y hy).symm)

#print axioms identify
#print axioms strictFinite
/- Section 11. The supporting inequality extends across the boundary
by varying the first law and using compactness twice. -/
def supportValue (α : ℝ) (xs : List (Vec I)) (r : Vec I) :=
  let M := mass (List.replicate xs.length r)
  ∑ z ∈ outcomes I xs.length, M z ^ (α-1) * (mass xs z - M z)

lemma contSupport {α : ℝ} (ha : 1 < α) (xs : List (Vec I)) :
    Continuous (supportValue α xs) := by
  unfold supportValue
  exact continuous_finsetSum _ (fun z _ =>
    ((contMass xs.length z).rpow_const (fun _ => Or.inr (sub_nonneg.mpr ha.le))).mul
      (continuous_const.sub (contMass xs.length z)))

lemma fullSupport [Nonempty I] {xs : List (Vec I)} {α : ℝ} (ha : 1 < α)
    (law : ∀ x ∈ xs, Law x) (hs : Full xs.sum) :
    ∃ r : Vec I, Law r ∧ 0 ≤ supportValue α xs r := by
  have pβ := sub_pos.mpr ha
  obtain ⟨t,pt,sep⟩ := compareAtoms pβ law hs
  obtain ⟨r,lr,_,c,pc,h⟩ := normalizedWeights pt pβ xs.length
  let M := mass (List.replicate xs.length r)
  let T := outcomes I xs.length
  have supp : 0 ≤ ∑ z ∈ T, M z ^ (α-1) * (mass xs z - M z) := by
    have eq : ∀ z ∈ T, M z ^ (α-1) * (mass xs z - M z) =
        c * (mono t z * ker (α-1) z * mass xs z - mono t z * ker (α-1) z * M z) := by
      intro z hz
      unfold M
      rw [h z hz]; ring
    rw [sum_congr rfl eq,← mul_sum,sum_sub_distrib]
    exact mul_nonneg pc.le (sub_nonneg.mpr (sep r lr))
  exact ⟨r,lr,supp⟩

lemma supportMix (α : ℝ) (x q r : Vec I) (xs : List (Vec I)) (t : ℝ) :
    supportValue α (((1-t) • x + t • q) :: xs) r =
    (1-t)*supportValue α (x::xs) r + t*supportValue α (q::xs) r := by
  have m : ∀ z, mass (((1-t) • x + t • q)::xs) z =
      (1-t)*mass (x::xs) z + t*mass (q::xs) z := by
    intro z
    simp only [mass,expectation,pull,D,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  unfold supportValue
  simp only [List.length_cons,m,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem supportAll [Nonempty I] {xs : List (Vec I)} {α : ℝ}
    (ha : 1 < α) (law : ∀ x ∈ xs, Law x) :
    ∃ r : Vec I, Law r ∧ 0 ≤ supportValue α xs r := by
  obtain ⟨q,lq,pq⟩ := uniformLaw (I:=I)
  cases xs with
  | nil => exact ⟨q,lq,by simp [supportValue]⟩
  | cons x xs =>
    obtain ⟨r,lr,mi⟩ := compactLaw.exists_isMaxOn ⟨q,lq⟩ (contSupport ha (x::xs)).continuousOn
    obtain ⟨s,_,mx⟩ := compactLaw.exists_isMaxOn ⟨q,lq⟩ (contSupport ha (q::xs)).continuousOn
    let X := fun t : ℝ => (1-t) • x + t • q
    let g := fun t : ℝ => (1-t)*supportValue α (x::xs) r + t*supportValue α (q::xs) s
    have co : Continuous g :=
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    refine ⟨r,lr,?_⟩
    suffices u : 0 ≤ g 0 by simpa [g] using u
    apply ge_of_tendsto (co.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    apply Filter.eventually_of_mem (U:=Set.Ioo (0:ℝ) 1)
      (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1,zero_lt_one,Set.Subset.rfl⟩)
    intro t ht
    have lx := law x (by simp)
    have px : Full (X t) := fun i =>
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (lx.1 i)) (mul_pos ht.1 (pq i))
    have lt : Law (X t) := by
      refine ⟨px.good.1,?_⟩
      simp only [X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,lq.2,lx.2]
      ring
    have tail : ∀ v ∈ xs, Law v := fun v hv => law v (List.mem_cons_of_mem _ hv)
    have ne : 0 ≤ xs.sum := List.sum_nonneg (fun v hv => (tail v hv).1)
    have pos : Full (X t :: xs).sum := by
      rw [List.sum_cons]
      exact fun i => add_pos_of_pos_of_nonneg (px i) (ne i)
    obtain ⟨a,la,ok⟩ := fullSupport ha (List.forall_mem_cons.mpr ⟨lt,tail⟩) pos
    unfold X at ok
    rw [supportMix] at ok
    exact ok.trans (add_le_add (mul_le_mul_of_nonneg_left (mi la) (sub_nonneg.mpr ht.2.le))
      (mul_le_mul_of_nonneg_left (mx la) ht.1.le))

lemma tangent0 {a x y : ℝ} (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    y ^ a + a * (y ^ (a-1) * (x-y)) < x ^ a := by
  rcases hy.eq_or_lt with eq|pos
  · subst y
    rw [Real.zero_rpow (zero_lt_one.trans ha).ne',Real.zero_rpow (sub_pos.mpr ha).ne',
      zero_mul,mul_zero,add_zero]
    exact Real.rpow_pos_of_pos (hx.lt_of_ne (Ne.symm hne)) _
  exact strict_tangent hx pos ha hne

theorem strictAll [Nonempty I] {xs : List (Vec I)} {α : ℝ}
    (ha : 1 < α) (law : ∀ x ∈ xs, Law x)
    (different : ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y) :
    ∃ r : Vec I, Law r ∧ powerSum α (List.replicate xs.length r) < powerSum α xs := by
  obtain ⟨r,lr,supp⟩ := supportAll ha law
  let M := mass (List.replicate xs.length r)
  let T := outcomes I xs.length
  have same : ¬ ∀ z ∈ T, M z = mass xs z := by
    intro h
    have all := identify law lr h
    obtain ⟨x,hx,y,hy,ne⟩ := different
    exact ne ((all x hx).trans (all y hy).symm)
  refine ⟨r,lr,?_⟩
  unfold powerSum
  rw [List.length_replicate]
  have strict : (∑ z ∈ T, (M z ^ α + α * (M z ^ (α-1) * (mass xs z-M z)))) <
      ∑ z ∈ T, (mass xs z)^α := by
    apply sum_lt_sum
    · intro z hz
      by_cases e : mass xs z = M z
      · simp [e]
      exact (tangent0 ha (nonnegMass law z) (nonnegMass (repLaw xs.length lr) z) e).le
    · push Not at same
      obtain ⟨z,hz,ne⟩ := same
      exact ⟨z,hz,tangent0 ha (nonnegMass law z) (nonnegMass (repLaw xs.length lr) z) (Ne.symm ne)⟩
  rw [sum_add_distrib,← mul_sum] at strict
  exact lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans ha.le) supp)) strict

#print axioms supportAll
#print axioms strictAll
/- Section 12. Probability normalization and entropy in bits. -/
lemma unitMass {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x) :
    ∑ z ∈ outcomes I xs.length, mass xs z = 1 := by
  have eq := atoms xs (1 : Vec I) (fun _ => 1)
  rw [evalOnes] at eq
  have lp : (xs.map (linear (1:Vec I))).prod = 1 := by
    apply List.prod_eq_one
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    simp [linear,(law _ hv).2]
  rw [lp] at eq
  simpa [mono] using eq.symm

lemma atomPos {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x) :
    ∃ z ∈ outcomes I xs.length, 0 < mass xs z := by
  by_contra! hn
  have e := sum_nonpos hn
  rw [unitMass law] at e
  exact one_pos.not_ge e

lemma peakPos [Nonempty I] {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x) :
    0 < peak xs := by
  obtain ⟨z,hz,h⟩ := atomPos law
  exact h.trans_le (le_sup' (mass xs) hz)

lemma powerPos {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x) (α : ℝ) :
    0 < powerSum α xs := by
  obtain ⟨z,hz,h⟩ := atomPos law
  exact sum_pos' (fun j _ => Real.rpow_nonneg (nonnegMass law j) _)
    ⟨z,hz, Real.rpow_pos_of_pos h _⟩

def minBits [Nonempty I] (xs : List (Vec I)) := -Real.log (peak xs) / Real.log 2
def renyiBits (α : ℝ) (xs : List (Vec I)) :=
  -Real.log (powerSum α xs) / ((α-1)*Real.log 2)

theorem minEntropy [Nonempty I] (xs : List (Vec I)) (law : ∀ x ∈ xs, Law x) :
    ∃ r : Vec I, Law r ∧ minBits xs ≤ minBits (List.replicate xs.length r) := by
  obtain ⟨r,lr,cmp⟩ := infinity law
  exact ⟨r,lr,div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log (peakPos (repLaw xs.length lr)) cmp))
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le⟩

theorem renyiStrict [Nonempty I] (xs : List (Vec I)) (α : ℝ)
    (ha : 1 < α) (law : ∀ x ∈ xs, Law x)
    (different : ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y) :
    ∃ r : Vec I, Law r ∧ renyiBits α xs < renyiBits α (List.replicate xs.length r) := by
  obtain ⟨r,lr,cmp⟩ := strictAll ha law different
  exact ⟨r,lr,div_lt_div_of_pos_right
    (neg_lt_neg (Real.log_lt_log (powerPos (repLaw xs.length lr) α) cmp))
    (mul_pos (sub_pos.mpr ha) (Real.log_pos (by norm_num : (1:ℝ)<2)))⟩

#print axioms unitMass
#print axioms minEntropy
#print axioms renyiStrict
variable [Nonempty I]
/- Section 13. A best common law exists and has full support. -/
def best (n : ℕ) (r : Vec I) :=
  Law r ∧ ∀ s : Vec I, Law s → peak (List.replicate n r) ≤ peak (List.replicate n s)

lemma bestExists (n : ℕ) : ∃ r : Vec I, best n r := by
  obtain ⟨q,lq,_⟩ := uniformLaw (I:=I)
  obtain ⟨r,lr,mi⟩ := compactLaw.exists_isMinOn ⟨q,lq⟩ (contPeak (I:=I) n).continuousOn
  exact ⟨r,lr,fun _ h => mi h⟩

lemma bestGlobal {n : ℕ} {r : Vec I} (hr : best n r)
    (xs : List (Vec I)) (hc : xs.length = n) (law : ∀ x ∈ xs, Law x) :
    peak (List.replicate n r) ≤ peak xs := by
  obtain ⟨q,hq,lt⟩ := infinity law
  rw [hc] at lt
  exact (hr.2 q hq).trans lt

lemma repPeak (n : ℕ) (r : Vec I) :
    peak (List.replicate n r) =
      (outcomes I n).sup' (nonemptyOut _) (mass (List.replicate n r)) := by
  simp only [peak,List.length_replicate]

lemma bestFull {n : ℕ} (hn : 0 < n) {r : Vec I} (hr : best n r) : Full r := by
  intro i
  by_contra! neg
  have ri := neg.antisymm (hr.1.1 i)
  let s := fun (t : ℝ) (j : I) => (1-t)*r j + (if j = i then t else 0)
  let P := peak (List.replicate n r)
  have pp : 0 < P := peakPos (repLaw n hr.1)
  have one : ∀ z, ∀ᶠ t in 𝓝[>] (0:ℝ), z ∈ outcomes I n →
      mass (List.replicate n (s t)) z < P := by
    intro z
    by_cases h : z ∈ outcomes I n
    · have tz := (memOut _ _).mp h
      by_cases hi : z i = 0
      · apply Filter.eventually_of_mem (U:=Set.Ioo (0:ℝ) 1)
          (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1,by exact (zero_lt_one : (0:ℝ)<1),Set.Subset.rfl⟩)
        intro t ht _
        have eq : mono (s t) z = (1-t)^n * mono r z := by
          unfold mono
          have a : ∀ j, (s t j)^z j = (1-t)^z j * (r j)^z j := by
            intro j
            by_cases e : j = i
            · subst j; simp [hi]
            simp [s,e,mul_pow]
          simp_rw [a]
          rw [prod_mul_distrib,prod_pow_eq_pow_sum,show ∑ j, z j = n from tz]
        have old : mass (List.replicate n r) z ≤ P := by
          unfold P
          rw [repPeak]
          exact le_sup' _ h
        calc
          _ = (1-t)^n * mass (List.replicate n r) z := by
            rw [iidMass _ _ _ tz,iidMass _ _ _ tz,eq]; ring
          _ ≤ (1-t)^n * P := mul_le_mul_of_nonneg_left old (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
          _ < P := mul_lt_of_lt_one_left pp (pow_lt_one₀ (sub_nonneg.mpr ht.2.le)
            (sub_lt_self _ ht.1) hn.ne')
      · have c : Continuous s := by
          apply continuous_pi
          intro j
          by_cases e : j = i <;> simp [s,e] <;> fun_prop
        have at0 : mass (List.replicate n (s 0)) z < P := by
          have zero : s 0 = r := by funext j; simp [s]
          have m : mono r z = 0 := prod_eq_zero (mem_univ i) (by rw [ri,zero_pow hi])
          rw [zero,iidMass _ _ _ tz,m,mul_zero,zero_div]
          exact pp
        have ev := ((contMass n z).comp c).continuousAt.eventually (gt_mem_nhds at0)
        exact (ev.filter_mono nhdsWithin_le_nhds).mono (fun _ ht _ => ht)
    · exact Filter.Eventually.of_forall (fun _ he => (h he).elim)
  have ev := (Filter.eventually_all_finset (outcomes I n)).mpr (fun z _ => one z)
  have ub : Set.Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1,by exact (zero_lt_one : (0:ℝ)<1),Set.Subset.rfl⟩
  obtain ⟨t,ht,ht'⟩ := (ev.and (Filter.eventually_mem_set.mpr ub)).exists
  have ls : Law (s t) := by
    constructor
    · intro j
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.2.le) (hr.1.1 j))
        (by split <;> first | exact ht'.1.le | exact le_rfl)
    · simp [s,sum_add_distrib,← mul_sum,hr.1.2]
  have le := hr.2 _ ls
  rw [repPeak n (s t)] at le
  obtain ⟨z,hz,h⟩ := exists_mem_eq_sup' (nonemptyOut (I:=I) n) (mass (List.replicate n (s t)))
  rw [h] at le
  exact (ht z hz hz).not_ge le

#print axioms bestFull
end Direct
end

open Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

/- Section 14. Common-law rounding by greedy selection and log concavity.
Adapted from CommonLaw.lean so the proof remains a single file. -/
namespace Rounding

variable {I Ω : Type} [Fintype I] [Fintype Ω]

def b (l : ℕ) : ℝ := (l:ℝ)^l / (l.factorial:ℝ)

theorem bpos (l : ℕ) (hl : 0 < l) : 0 < b l := by
  unfold b
  have z := Nat.factorial_pos l
  positivity

theorem cancel_count (l z : ℕ) (hz : l = z ∨ l = z+1) :
    (l:ℝ)^z = b l * (z.factorial:ℝ) := by
  have f := Nat.factorial_pos z
  have fp : (0:ℝ) < z.factorial := by exact_mod_cast f
  rcases hz with h|h <;> subst l
  · unfold b
    exact (div_mul_cancel₀ _ fp.ne').symm
  · unfold b
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have ns : (0:ℝ) < (↑(z+1:ℕ) : ℝ) := by positivity
    field_simp

def score (l : I → ℕ) (s : ℝ) (h : ℕ) : ℝ :=
  ((h.factorial:ℝ) / s^h) * ∏ i, b (l i)

def term (l k : ℕ) : ℝ := (l:ℝ)^k / (k.factorial:ℝ)

theorem tstep (l k : ℕ) :
    term l (k+1) = term l k * (l / (k+1:ℝ)) := by
  unfold term
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [div_mul_div_comm, mul_comm (k.factorial:ℝ)]

theorem term_nonneg (l k : ℕ) : 0 ≤ term l k := by
  unfold term
  positivity

theorem modal (l k : ℕ) : term l k ≤ b l := by
  have lhs : ∀ r, k ≤ r → r ≤ l → term l k ≤ term l r := by
    intro r kr
    induction r, kr using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ r _ ih =>
      intro h
      refine le_trans (ih (by omega)) ?_
      rw [tstep]
      exact le_mul_of_one_le_right (term_nonneg _ _)
        ((one_le_div (by positivity : (0:ℝ)<r+1)).mpr (by exact_mod_cast h))
  rcases le_total k l with a|a
  · exact lhs l a le_rfl
  clear lhs
  induction k, a using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    rw [tstep]
    have e : (l:ℝ) ≤ r+1 := by exact_mod_cast (show l ≤ r+1 by omega)
    exact le_trans (mul_le_of_le_one_right (term_nonneg _ _)
      ((div_le_one (by positivity : (0:ℝ)<r+1)).mpr e)) ih

def multinomial (h : ℕ) (q : I → ℝ) (z : I → ℕ) : ℝ :=
  (h.factorial:ℝ) * ∏ i, (q i)^(z i) / ((z i).factorial:ℝ)

theorem exact_mode (h : ℕ) (l : I → ℕ) (s : ℝ) (z : I → ℕ)
    (hz : ∑ i, z i = h) (hs : 0 < s) :
    multinomial h (fun i => l i / s) z ≤ score l s h ∧
    ((∀ i, l i = z i ∨ l i = z i+1) →
      multinomial h (fun i => l i / s) z = score l s h) := by
  have id : multinomial h (fun i => l i / s) z =
      ((h.factorial:ℝ) / s^h) * ∏ i, term (l i) (z i) := by
    have e : ∀ i, ((l i:ℝ) / s)^z i / ((z i).factorial:ℝ) =
        term (l i) (z i) / s^z i := by
      intro i
      unfold term
      rw [div_pow,div_right_comm]
    unfold multinomial
    simp_rw [e]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, hz]
    ring
  rw [id]
  unfold score
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    classical
    have aux : ∀ A : Finset I, (∏ i ∈ A, term (l i) (z i)) ≤ ∏ i ∈ A, b (l i) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        rw [prod_insert hi,prod_insert hi]
        exact mul_le_mul (modal _ _) ih
          (prod_nonneg (fun _ _ => term_nonneg _ _)) (term_nonneg (l i) (l i))
    exact aux univ
  · intro e
    congr 1
    apply prod_congr rfl
    intro i _
    unfold term
    rw [cancel_count _ _ (e i), mul_div_cancel_right₀ _ (by exact_mod_cast
      (Nat.factorial_pos (z i)).ne')]


omit [Fintype I] in
theorem topSet (c : I → ℝ) (S : Finset I) (k : ℕ) (hk : k ≤ S.card) :
    ∃ A : Finset I, A ⊆ S ∧ A.card = k ∧
    ∀ i ∈ A, ∀ j ∈ S, j ∉ A → c j ≤ c i := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,hmax⟩ := exists_max_image S c (card_pos.mp (by omega))
    obtain ⟨A,sub,card,sort⟩ := ih (S.erase u) (by rw [card_erase_of_mem hu]; omega)
    have hn : u ∉ A := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert u A,insert_subset hu (Subset.trans sub (erase_subset _ _)),
      by rw [card_insert_of_notMem hn,card],?_⟩
    intro i hi j hj he
    rcases mem_insert.mp hi with eq|mem
    · subst i
      exact hmax _ hj
    · have jne : j ≠ u := fun h => he (mem_insert.mpr (Or.inl h))
      exact sort i mem j (mem_erase.mpr ⟨jne,hj⟩) (fun h => he (mem_insert.mpr (Or.inr h)))

theorem chooseTop (c d : I → ℝ) (k : ℕ) (lo : ∀ i, 0 ≤ d i) (hi : ∀ i, d i ≤ 1)
    (total : ∑ i, d i = k) :
    ∃ v : I → ℕ, (∀ i, v i = 0 ∨ v i = 1) ∧ ∑ i, v i = k ∧
      ∑ i, d i*c i ≤ ∑ i, (v i:ℝ)*c i := by
  classical
  have hk : k ≤ (univ : Finset I).card := by
    have h := sum_le_sum (s:=univ) (fun i _ => hi i)
    rw [total, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  obtain ⟨A,_,card,sorted⟩ := topSet c univ k hk
  let v : I → ℕ := fun i => if i ∈ A then 1 else 0
  have sv : ∑ i, v i = k := by simp [v,card]
  refine ⟨v,fun i => by unfold v; split <;> simp,sv,?_⟩
  have vs : ∑ i, (v i:ℝ) = (k:ℝ) := by exact_mod_cast sv
  rcases A.eq_empty_or_nonempty with em|ne
  · have dk : k = 0 := by rw [←card,em,card_empty]
    have dz : ∀ i, d i = 0 := by
      intro i
      apply le_antisymm _ (lo i)
      have b := single_le_sum (s:=univ) (f:=d) (fun j _ => lo j) (mem_univ i)
      simpa [total,dk] using b
    simp [dz,v,em]
  obtain ⟨i,hiA,small⟩ := exists_min_image A c ne
  have step : ∀ j ∈ univ, d j*(c j-c i) ≤ (v j:ℝ)*(c j-c i) := by
    intro j hj
    by_cases h : j ∈ A
    · have b := mul_le_mul_of_nonneg_right (hi j) (sub_nonneg.mpr (small _ h))
      simpa [v,h] using b
    · have b := mul_nonpos_of_nonneg_of_nonpos (lo j) (sub_nonpos.mpr (sorted i hiA j hj h))
      simpa [v,h] using b
  have u := sum_le_sum step
  simp only [mul_sub,sum_sub_distrib,← sum_mul,vs,total] at u
  linarith

theorem choose_count (h : ℕ) (p c : I → ℝ) (hp : ∀ i, 0 < p i)
    (hh : 0 < h) (sp : ∑ i, p i = 1) :
    let l := fun i => ⌈(h:ℝ)*p i⌉₊
    ∃ z : I → ℕ, ∑ i, z i = h ∧ (∀ i, l i = z i ∨ l i = z i+1) ∧
        (∑ i, (z i:ℝ)*c i) ≤ (h:ℝ) * ∑ i, p i*c i := by
  intro l
  have H : (0:ℝ)<h := by exact_mod_cast hh
  let d := fun i => (l i:ℝ) - (h:ℝ)*p i
  have lo : ∀ i, 0 ≤ d i := fun i => sub_nonneg.mpr (Nat.le_ceil _)
  have hi : ∀ i, d i ≤ 1 := by
    intro i
    unfold d l
    linarith [Nat.ceil_lt_add_one (mul_pos H (hp i)).le]
  have li : ∀ i, 0 < l i := fun i => Nat.ceil_pos.mpr (mul_pos H (hp i))
  have sd : ∑ i, d i = (↑(∑ i, l i):ℝ) - h := by
    unfold d
    rw [sum_sub_distrib, ← mul_sum, sp, mul_one,Nat.cast_sum]
  have hs : h ≤ ∑ i, l i := by
    have f : (0:ℝ) ≤ ∑ i, d i := sum_nonneg fun i _ => lo i
    rw [sd,sub_nonneg] at f
    exact_mod_cast f
  obtain ⟨v,hv,tv,le⟩ := chooseTop c d ((∑ i, l i)-h) lo hi (by rw [sd,Nat.cast_sub hs])
  let z := fun i => l i - v i
  have e : ∀ i, l i = z i + v i := by
    intro i
    unfold z
    have := li i
    have := hv i
    omega
  refine ⟨z, ?_, ?_, ?_⟩
  · have rel : ∑ i, l i = ∑ i, (z i + v i) := sum_congr rfl (fun i _ => e i)
    rw [sum_add_distrib,tv] at rel
    omega
  · intro i
    have := e i
    have := hv i
    omega
  · have dd : ∀ i, d i*c i = (z i:ℝ)*c i + (v i:ℝ)*c i - (h:ℝ)*(p i*c i) := by
      intro i
      unfold d
      rw [e i, Nat.cast_add]
      ring
    simp_rw [dd] at le
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at le
    linarith

theorem entropySlope (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    (∑ i, p i * (Real.log (q i) - Real.log (p i))) ≤ 0 ∧
    ((∑ i, p i * (Real.log (q i) - Real.log (p i))) = 0 → p = q) := by
  have comp : ∀ i ∈ univ, p i * (Real.log (q i) - Real.log (p i)) ≤ q i - p i := by
    intro i _
    rw [←Real.log_div (hq i).ne' (hp i).ne']
    have w := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
    rwa [mul_sub,mul_div_cancel₀ _ (hp i).ne',mul_one] at w
  have z : ∑ i, (q i-p i) = 0 := by rw [sum_sub_distrib,sq,sp,sub_self]
  refine ⟨(sum_le_sum comp).trans_eq z, ?_⟩
  intro eq
  funext i
  have each := (sum_eq_sum_iff_of_le comp).mp (eq.trans z.symm) i (mem_univ i)
  by_contra ne
  have other : q i / p i ≠ 1 := by
    intro u
    exact ne ((div_eq_one_iff_eq (hp i).ne').mp u).symm
  have t := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos (hq i) (hp i)) other) (hp i)
  rw [Real.log_div (hq i).ne' (hp i).ne',mul_sub (p i) (q i / p i) 1,
      mul_div_cancel₀ _ (hp i).ne',mul_one] at t
  exact t.ne each

theorem log_mass (h : ℕ) (q : I → ℝ) (z : I → ℕ) (pos : ∀ i, 0 < q i) :
    0 < multinomial h q z ∧ Real.log (multinomial h q z) =
      Real.log h.factorial + ∑ i, ((z i:ℝ)*Real.log (q i) - Real.log (z i).factorial) := by
  have H : (0:ℝ)<h.factorial := by exact_mod_cast Nat.factorial_pos h
  have f : ∀ i, (0:ℝ) < (z i).factorial := fun i => by exact_mod_cast Nat.factorial_pos (z i)
  have a : ∀ i ∈ univ, 0 < (q i)^z i / ((z i).factorial:ℝ) :=
    fun i _ => div_pos (pow_pos (pos i) _) (f i)
  unfold multinomial
  refine ⟨mul_pos H (prod_pos a), ?_⟩
  rw [Real.log_mul H.ne' (prod_pos a).ne',Real.log_prod (fun i hi => (a i hi).ne')]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Real.log_div (pow_pos (pos i) _).ne' (f i).ne',Real.log_pow]

/-- On a positive alphabet, rounding the expected counts up and
renormalizing never increases the largest atom.  The comparison is
strict unless the law was already fixed by this rounding. -/
theorem iid_round (h : ℕ) (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hh : 0 < h) (sp : ∑ i, p i = 1) :
    let l := fun i => ⌈(h:ℝ)*p i⌉₊
    let s := ∑ i, (l i:ℝ)
    let q := fun i => (l i:ℝ)/s
    (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧ (h:ℝ) ≤ s ∧ s ≤ h + (Fintype.card I:ℝ) ∧
    ∃ z : I → ℕ, (∑ i, z i = h) ∧ (∀ i, l i = z i ∨ l i = z i+1) ∧
      (∀ y : I → ℕ, ∑ i, y i = h → multinomial h q y ≤ score l s h) ∧
      multinomial h q z = score l s h ∧
      score l s h ≤ multinomial h p z ∧
      (score l s h = multinomial h p z → p = q) := by
  intro l s q
  have H : (0:ℝ)<h := by exact_mod_cast hh
  have lhs : (h:ℝ) ≤ s := by
    have a : ∑ i, (h:ℝ)*p i ≤ ∑ i, (l i:ℝ) := sum_le_sum fun _ _ => Nat.le_ceil _
    rwa [← mul_sum,sp,mul_one] at a
  have rhs : s ≤ h + (Fintype.card I:ℝ) := by
    have a : (∑ i, (l i:ℝ)) ≤ ∑ i, ((h:ℝ)*p i+1) :=
      sum_le_sum fun i _ => (Nat.ceil_lt_add_one (mul_pos H (hp i)).le).le
    simpa [sum_add_distrib,← mul_sum,sp,s] using a
  have hs := lt_of_lt_of_le H lhs
  have hq : ∀ i, 0 < q i := fun i =>
    div_pos (lt_of_lt_of_le (mul_pos H (hp i)) (Nat.le_ceil _)) hs
  have sq : ∑ i, q i = 1 := by
    unfold q
    rw [←sum_div]
    exact div_self hs.ne'
  let c := fun i => Real.log (q i) - Real.log (p i)
  obtain ⟨z,tz,near,le⟩ := choose_count h p c hp hh sp
  obtain ⟨_,eq⟩ := exact_mode h l s z tz hs
  have exactq : multinomial h q z = score l s h := eq near
  have lt : Real.log (multinomial h q z) - Real.log (multinomial h p z) ≤
         (h:ℝ) * ∑ i, p i * c i := by
    rw [(log_mass h q z hq).2,(log_mass h p z hp).2,add_sub_add_left_eq_sub,←sum_sub_distrib]
    apply le_trans _ le
    apply sum_le_sum
    intro i _
    unfold c
    exact le_of_eq (by ring)
  have v : (∑ i, p i * c i) ≤ 0 := (entropySlope p q hp hq sp sq).1
  refine ⟨hq,sq,lhs,rhs,z,tz,near,fun y hy => (exact_mode h l s y hy hs).1,exactq,?_,?_⟩
  · rw [←exactq]
    apply (Real.log_le_log_iff (log_mass h q z hq).1 (log_mass h p z hp).1).mp
    linarith [mul_nonpos_of_nonneg_of_nonpos H.le v]
  · intro e
    rw [exactq,e,sub_self] at lt
    apply (entropySlope p q hp hq sp sq).2
    exact v.antisymm (nonneg_of_mul_nonneg_right lt H)

#print axioms exact_mode
#print axioms iid_round
end Rounding
end


noncomputable section
namespace Direct
open Rounding
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
lemma repValue (n : ℕ) (r : Vec I) (z : Count I) (hz : total z = n) :
    mass (List.replicate n r) z = multinomial n r z := by
  rw [iidMass r n z hz]
  simp only [multinomial,mono,fac,prod_div_distrib,mul_div_assoc]

lemma peakBound {n : ℕ} (l : Count I) (s : ℝ) (hs : 0 < s) :
    peak (List.replicate n (fun i => l i / s)) ≤ score l s n := by
  rw [repPeak,sup'_le_iff]
  intro z hz
  have h := (memOut _ _).mp hz
  rw [repValue _ _ _ h]
  exact (exact_mode n l s z h hs).1

def costs (l : Count I) := ∑ i, (l i:ℝ)
def normInt (l : Count I) : Vec I := fun i => l i / costs l

/-- A best common law admits bounded integer numerators. -/
lemma integerOptimal {n : ℕ} (hn : 0 < n) {r : Vec I} (hr : best n r) :
    ∃ l : Count I, (∀ i, 0 < l i) ∧ (n:ℝ) ≤ costs l ∧ costs l ≤ n + (Fintype.card I:ℝ) ∧
      r = normInt l ∧ peak (List.replicate n r) = score l (costs l) n := by
  let l := fun i => ⌈(n:ℝ)*r i⌉₊
  have fr := bestFull hn hr
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pl : ∀ i, 0 < l i := fun i =>
    Nat.cast_pos (α:=ℝ) |>.mp ((mul_pos pn (fr i)).trans_le (Nat.le_ceil _))
  obtain ⟨pq,sq,lo,hi,z,tz,_,_,_,lb,rig⟩ := iid_round n r fr hn hr.1.2
  have ql : Law (normInt l) := ⟨fun i => (pq i).le,sq⟩
  have br := (hr.2 _ ql).trans (peakBound l (costs l) (pn.trans_le lo))
  have down : multinomial n r z ≤ peak (List.replicate n r) := by
    rw [repPeak,← repValue n r z tz]
    exact le_sup' _ ((memOut _ _).mpr tz)
  exact ⟨l,pl,lo,hi,rig (lb.antisymm (down.trans br)),br.antisymm (lb.trans down)⟩

#print axioms integerOptimal

lemma bStep (j : ℕ) (pj : 0 < j) :
    b (j+1) = b j * (((j:ℝ)+1) / j)^j := by
  have p : 0 < (j:ℝ) := by exact_mod_cast pj
  unfold b
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,div_pow]
  field_simp

lemma grow {j k : ℕ} (pj : 0 < j) (lt : j < k) :
    (((j:ℝ)+1)/j)^j < (((k:ℝ)+1)/k)^k := by
  have p : 0 < (j:ℝ) := by exact_mod_cast pj
  have h : (j:ℝ) < k := by exact_mod_cast lt
  have q := p.trans h
  let u := ((j:ℝ)+1)/j
  let v := ((k:ℝ)+1)/k
  have pu : 0 < u := by unfold u; positivity
  have pv : 0 < v := by unfold v; positivity
  have l : v < u := (div_lt_div_iff₀ q p).mpr (by linarith)
  have g := Real.log_lt_sub_one_of_pos (div_pos pu pv) ((one_lt_div pv).mpr l).ne'
  rw [Real.log_div pu.ne' pv.ne'] at g
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr pv)
  rw [Real.log_inv] at a
  have e : j * (u / v - 1) = ((k:ℝ)-j) * (1-v⁻¹) := by
    unfold u v
    field_simp
    ring
  apply (Real.log_lt_log_iff (pow_pos pu j) (pow_pos pv k)).mp
  rw [Real.log_pow,Real.log_pow]
  have b := mul_lt_mul_of_pos_left g p
  rw [e] at b
  linarith only [b,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.le)]

lemma exchange {j k : ℕ} (pj : 0 < j) (lt : j < k) :
    b (j+1)*b k < b j*b (k+1) := by
  rw [bStep j pj,bStep k (pj.trans lt),mul_right_comm (b j),← mul_assoc]
  exact mul_lt_mul_of_pos_left (grow pj lt) (mul_pos (bpos j pj) (bpos k (pj.trans lt)))

omit [Nonempty I] in
lemma improve (l : Count I) (p : ∀ i, 0 < l i) (i j : I) (h : l i + 1 < l j) :
    ∃ m : Count I, costs m = costs l ∧ (∏ k, b (m k)) < ∏ k, b (l k) := by
  have ne : i ≠ j := by intro he; subst j; omega
  let k := l j - 1
  have eq : l j = k+1 := by unfold k; omega
  let m := fun a => if a = i then l i + 1 else if a = j then k else l a
  let F := (univ : Finset I).erase i
  let G := F.erase j
  have hj : j ∈ F := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have same : ∀ a ∈ G, m a = l a := by
    intro a ha
    obtain ⟨aj,af⟩ := mem_erase.mp ha
    have ai := (mem_erase.mp af).1
    simp [m,aj,ai]
  have mi : m i = l i+1 := by simp [m]
  have mj : m j = k := by simp [m,ne.symm]
  refine ⟨m,?_,?_⟩
  · have e : ∑ a ∈ G, (m a:ℝ) = ∑ a ∈ G, (l a:ℝ) :=
      sum_congr rfl fun a ha => by rw [same a ha]
    unfold costs
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase F _ hj,
      ← add_sum_erase univ (fun a => (l a:ℝ)) (mem_univ i),← add_sum_erase F _ hj,
      mi,mj,eq,e]
    push_cast
    ring
  · have e : ∏ a ∈ G, b (m a) = ∏ a ∈ G, b (l a) :=
      prod_congr rfl fun a ha => by rw [same a ha]
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase F _ hj,
      ← mul_prod_erase univ (fun a => b (l a)) (mem_univ i),← mul_prod_erase F _ hj,
      mi,mj,eq,e,← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right (exchange (p i) (by omega)) (prod_pos fun a _ => bpos _ (p a))

omit [DecidableEq I] [Nonempty I] in
lemma normLaw (l : Count I) (pos : 0 < costs l) : Law (normInt l) := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) pos.le,?_⟩
  unfold normInt
  rw [←sum_div]
  exact div_self pos.ne'

theorem balancedBest {n : ℕ} (hn : 0 < n) {r : Vec I} (hr : best n r) :
    ∃ l : Count I, (∀ i, 0 < l i) ∧ (n:ℝ) ≤ costs l ∧ costs l ≤ n + (Fintype.card I:ℝ) ∧
      (∀ i j, l i ≤ l j + 1) ∧ r = normInt l ∧
      peak (List.replicate n r) = score l (costs l) n ∧
      ∀ m : Count I, 0 < costs m → score l (costs l) n ≤ score m (costs m) n := by
  obtain ⟨l,pl,lo,hi,eq,v⟩ := integerOptimal hn hr
  have low : ∀ m : Count I, 0 < costs m → score l (costs l) n ≤ score m (costs m) n := by
    intro m pm
    rw [← v]
    exact (hr.2 _ (normLaw m pm)).trans (peakBound m _ pm)
  refine ⟨l,pl,lo,hi,?_,eq,v,low⟩
  intro i j
  by_contra! bad
  obtain ⟨m,me,lt⟩ := improve l pl j i bad
  have pos := (show 0 < (n:ℝ) by exact_mod_cast hn).trans_le lo
  have h := low m (by rw [me];exact pos)
  rw [me] at h
  have pn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact (mul_lt_mul_of_pos_left lt (div_pos pn (pow_pos pos n))).not_ge h

theorem globalFormula (n : ℕ) (hn : 0 < n) :
    ∃ l : Count I, (∀ i, 0 < l i) ∧ (n:ℝ) ≤ costs l ∧ costs l ≤ n + (Fintype.card I:ℝ) ∧
      (∀ i j, l i ≤ l j + 1) ∧ Law (normInt l) ∧
      peak (List.replicate n (normInt l)) = score l (costs l) n ∧
      (∀ xs : List (Vec I), xs.length = n → (∀ x ∈ xs, Law x) →
         score l (costs l) n ≤ peak xs) ∧
      (∀ m : Count I, 0 < costs m → score l (costs l) n ≤ score m (costs m) n) := by
  obtain ⟨r,hr⟩ := bestExists (I:=I) n
  obtain ⟨l,p,lo,hi,b,rfl,v,low⟩ := balancedBest hn hr
  refine ⟨l,p,lo,hi,b,hr.1,v,?_,low⟩
  intro xs h law
  rw [← v]
  exact bestGlobal hr xs h law

#print axioms balancedBest
#print axioms globalFormula
end Direct
end

noncomputable section
namespace Direct
open Rounding
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Reduced denominators rule out a tie between adjacent candidates. -/
lemma noTie {j s n : ℕ} (pj : 0 < j) (lt : j < s) (le : j ≤ n) :
    (((j:ℝ)+1)/j)^j ≠ (((s:ℝ)+1)/s)^n := by
  intro h
  have ps := pj.trans lt
  have a : 0 < (j:ℝ) := by exact_mod_cast pj
  have b : 0 < (s:ℝ) := by exact_mod_cast ps
  rw [div_pow,div_pow,div_eq_div_iff (pow_pos a j).ne' (pow_pos b n).ne'] at h
  have e : (j+1)^j * s^n = (s+1)^n * j^j := by exact_mod_cast h
  have rel : Nat.Coprime (s^n) ((s+1)^n) := Nat.Coprime.pow n n (Nat.coprime_self_add_right.mpr (by simp))
  have dv : s^n ∣ j^j := rel.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left _ _)
  have big := (Nat.pow_lt_pow_left lt pj.ne').trans_le (Nat.pow_le_pow_right ps le)
  exact big.not_ge (Nat.le_of_dvd (pow_pos pj j) dv)

omit [Nonempty I] in
lemma costsStep (l : Count I) (i : I) : costs (l+unitC i) = costs l + 1 := by
  simp [costs,unitC,sum_add_distrib]

omit [DecidableEq I] [Nonempty I] in
lemma costsNat (l : Count I) : costs l = (total l:ℝ) := by
  simp [total,costs]

omit [DecidableEq I] [Nonempty I] in
lemma scorePos {n : ℕ} {l : Count I} (p : ∀ i, 0 < l i) (s : 0 < costs l) :
    0 < score l (costs l) n := by
  exact mul_pos (div_pos (by exact_mod_cast Nat.factorial_pos n) (pow_pos s _))
    (prod_pos fun i _ => bpos _ (p i))

omit [Nonempty I] in
lemma scoreStep (n : ℕ) (l : Count I) (i : I) (pi : 0 < l i) (s : 0 < costs l) :
    score (l+unitC i) (costs (l+unitC i)) n * (((costs l)+1) / costs l)^n =
    score l (costs l) n * (((l i:ℝ)+1)/l i)^(l i) := by
  have step : ∏ j, b ((l+unitC i) j) =
      (∏ j, b (l j)) * (((l i:ℝ)+1)/l i)^(l i) := by
    have e : ∀ j, b ((l+unitC i) j) =
        b (l j) * (if j = i then (((l i:ℝ)+1)/l i)^(l i) else 1) := by
      intro j
      by_cases ij : j = i
      · subst j; simpa [unitC] using bStep (l i) pi
      simp [unitC,ij]
    simp_rw [e]
    rw [prod_mul_distrib]
    simp
  unfold score
  rw [step,costsStep,div_pow (costs l + 1) (costs l) n]
  have pi' : 0 < (l i:ℝ) := by exact_mod_cast pi
  field_simp

omit [Nonempty I] in
lemma uniqueCostAux {n : ℕ} {l m : Count I} (cn : 1 < Fintype.card I)
    (pl : ∀ i, 0 < l i) (pm : ∀ i, 0 < m i)
    (hi : costs m ≤ n + (Fintype.card I:ℝ))
    (a : ∀ u : Count I, 0 < costs u → score l (costs l) n ≤ score u (costs u) n)
    (b : ∀ u : Count I, 0 < costs u → score m (costs m) n ≤ score u (costs u) n) :
    costs m ≤ costs l := by
  by_contra! h
  have sm : total l < total m := by rw [costsNat,costsNat] at h; exact_mod_cast h
  obtain ⟨i,_,lt⟩ := exists_lt_of_sum_lt (f:=l) (g:=m) sm
  have pos := pl i
  have p : Fintype.card I - 1 + l i ≤ total l := by
    have u := sum_le_sum (s:=univ.erase i) (fun j _ => show 1 ≤ l j from pl j)
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ] at u
    exact (Nat.add_le_add_right u _).trans (sum_erase_add _ l (mem_univ i)).le
  have lts : l i < total l := by omega
  have li : l i ≤ n := by
    rw [costsNat] at hi
    have up : total m ≤ n + Fintype.card I := by exact_mod_cast hi
    omega
  have sl : 0 < costs l := by rw [costsNat]; exact_mod_cast pos.trans lts
  obtain ⟨u,hu,ui⟩ : ∃ u : Count I, m = u + unitC i ∧ l i ≤ u i := by
    refine ⟨m - unitC i,?_,?_⟩
    · funext j
      change m j = m j - unitC i j + unitC i j
      by_cases ij : j = i
      · subst j; simp [unitC]; omega
      simp [unitC,ij]
    · change l i ≤ m i - unitC i i
      simp [unitC]; omega
  subst m
  have slu : costs l ≤ costs u := by
    rw [increment] at sm
    rw [costsNat,costsNat]
    exact_mod_cast Nat.le_of_lt_succ sm
  have su := sl.trans_le slu
  have pu : ∀ j, 0 < u j := by
    intro j
    by_cases e : j = i
    · subst j; exact pos.trans_le ui
    simpa [unitC,e] using pm j
  let R := fun x : ℝ => ((x+1)/x)^n
  let G := fun j : ℕ => (((j:ℝ)+1)/j)^j
  have lo : R (costs l) ≤ G (l i) := by
    apply le_of_mul_le_mul_left _ (scorePos (n:=n) pl sl)
    rw [show score l (costs l) n * G (l i) = _ from (scoreStep n l i pos sl).symm]
    exact mul_le_mul_of_nonneg_right (a _ (by rw [costsStep]; positivity)) (by unfold R; positivity)
  have up : G (u i) ≤ R (costs u) := by
    apply le_of_mul_le_mul_left _ (scorePos (n:=n) pu su)
    rw [show score u (costs u) n * G (u i) = _ from (scoreStep n u i (pu i) su).symm]
    exact mul_le_mul_of_nonneg_right (b u su) (by positivity)
  have gg : G (l i) ≤ G (u i) := by
    rcases ui.eq_or_lt with eq|ee
    · rw [eq]
    exact (grow pos ee).le
  have rr : R (costs u) ≤ R (costs l) := by
    unfold R
    apply pow_le_pow_left₀ (by positivity)
    exact (div_le_div_iff₀ su sl).mpr (by linarith)
  have eq := (gg.trans (up.trans rr)).antisymm lo
  rw [costsNat] at eq
  exact noTie pos lts li eq

theorem uniqueDenominator {n : ℕ} (hn : 0 < n) (cn : 1 < Fintype.card I)
    {p q : Vec I} (hp : best n p) (hq : best n q) :
    ∃ l m : Count I, p = normInt l ∧ q = normInt m ∧
      costs l = costs m ∧ (∀ i j, l i ≤ l j + 1) ∧ (∀ i j, m i ≤ m j + 1) := by
  obtain ⟨l,pl,_,hl,bl,el,_,a⟩ := balancedBest hn hp
  obtain ⟨m,pm,_,hm,bm,em,_,b⟩ := balancedBest hn hq
  exact ⟨l,m,el,em,(uniqueCostAux cn pm pl hl b a).antisymm
    (uniqueCostAux cn pl pm hm a b),bl,bm⟩

#print axioms uniqueDenominator
end Direct
end


noncomputable section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Direct
variable {I : Type} [Fintype I]
variable {A : Mat I} {x y z : Vec I}
variable {S : Type} [AddCommMonoid S] {e : I → S} {f : S → ℝ}
variable [DecidableEq I]
open Filter Topology
variable [Nonempty I]
abbrev Pay (I : Type) := Count I → ℝ
variable {μ : Vec I} {n : ℕ} {xs : List (Vec I)} {g : Pay I}

def tilt (t : Vec I) (c : ℝ) (f : Pay I) : Pay I := fun z => c * mono t z * f z

omit [Nonempty I] in
lemma tiltDiag (t x : Vec I) (c : ℝ) (f : Pay I) (k : ℕ) (z : Count I) :
    diag unitC x (tilt t c f) k z = c * mono t z * diag unitC (t*x) f k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [diag,D,ih,monoStep,Pi.mul_apply,mul_sum]
    exact sum_congr rfl fun i _ => by ring

omit [Nonempty I] in
lemma regTilt {t : Vec I} (pt : Full t) {c : ℝ} (pc : 0 < c)
    (hf : Regular unitC g) : Regular unitC (tilt t c g) := by
  refine ⟨fun z => mul_pos (mul_pos pc (monoPos pt _)) (hf.1 z),?_⟩
  intro z x hx y orth ny
  have b : ∀ u v, B (H unitC (tilt t c g) z) u v =
      c * mono t z * B (H unitC g z) (t*u) (t*v) := by
    intro u v
    simp only [B,V,H,tilt,monoStep,mul_sum,Pi.mul_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [b] at orth ⊢
  have p := mul_pos pc (monoPos pt z)
  apply mul_neg_of_pos_of_neg p
  apply hf.2 z _ (goodMul pt hx) _ ((mul_eq_zero.mp orth).resolve_left p.ne')
  intro h
  exact ny (funext fun i => (mul_eq_zero.mp (show t i*y i = 0 from congrFun h i)).resolve_left (pt i).ne')

structure Center (μ : Vec I) (n : ℕ) (g : Pay I) : Prop where
  reg : Regular unitC g
  grad : ∀ i, diag unitC μ g n (unitC i) = ((n:ℝ)+1)^n
  val : diag unitC μ g (n+1) 0 = ((n:ℝ)+1)^(n+1)
  low : ∀ xs : List (Vec I), xs.sum = μ → xs.length = n+1 →
    (∀ x ∈ xs, Law x) → capacity unitC g xs 1 0

theorem center (hm : Full μ) (sum : ∑ i, μ i = (n:ℝ)+1)
    (f : Pay I) (hf : Regular unitC f) :
    ∃ t : Vec I, Full t ∧ ∃ c : ℝ, 0 < c ∧ Center μ n (tilt t c f) := by
  obtain ⟨a,ha,bd,fit⟩ := fitted hm hf sum 0
  let t := a / μ
  have pt : Full t := fun i => div_pos (ha i) (hm i)
  have id : t*μ = a := funext fun i => div_mul_cancel₀ _ (hm i).ne'
  let v := diag unitC a f (n+1) 0
  have pv : 0 < v := (diagReg hf ha.good _).1 _
  let c := ((n:ℝ)+1)^(n+1) / v
  have pc : 0 < c := by unfold c; positivity
  have unit : mono t 0 = 1 := by simp [mono]
  have cv : c * diag unitC a f (n+1) 0 = ((n:ℝ)+1)^(n+1) := div_mul_cancel₀ _ pv.ne'
  refine ⟨t,pt,c,pc,regTilt pt pc hf,?_,?_,?_⟩
  · intro i
    have em : mono t (unitC i) = t i := by simpa [unit] using monoStep t 0 i
    rw [tiltDiag,id,em,mul_assoc]
    specialize fit i
    rw [zero_add] at fit
    change c * (a i / μ i * diag unitC a f n (unitC i)) = _
    rw [fit,← mul_div_assoc,cv,pow_succ,mul_div_cancel_right₀ _ (by positivity)]
  · rw [tiltDiag,id,unit,mul_one,cv]
  intro ys hy hl laws y b sc
  have mapped : Scaled (ys.map fun x => t*x) (t*y) b := by
    clear hy hl laws
    induction sc with
    | nil => simp only [List.map_nil,mul_zero]; exact Scaled.nil
    | @cons ys y x r s hr _ ih =>
      rw [List.map_cons,mul_add,show t*(r • x) = r • (t*x) by
        funext i; simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul];ring]
      exact Scaled.cons hr ih
  have help := geoScaled (a:=a) (xs:=ys) (y:=t*y) (b:=b)
    (by rw [hy]; exact mapped) laws (by rwa [hy]) ha
  rw [hy] at help
  have m := (mul_le_mul_of_nonneg_right help.2 pv.le).trans (bd _ help.1)
  rw [mul_comm b,mul_assoc] at m
  have j := le_of_mul_le_mul_left m (geoPos ha)
  rw [hl,tiltDiag,unit,mul_one,one_mul,Nat.cast_add,Nat.cast_one,← cv]
  rw [mul_assoc,mul_comm _ b]
  exact mul_le_mul_of_nonneg_left j pc.le

#print axioms center
def SeqOn (h : ℕ) (G : ℕ → Pay I) (L : Pay I) :=
  ∀ z, total z = h → Tendsto (fun k => G k z) atTop (𝓝 (L z))

variable {G : ℕ → Pay I} {L : Pay I} {h : ℕ}
omit [Nonempty I] in
lemma diagLim (s : SeqOn h G L) (x : Vec I) (j : ℕ) (z : Count I) (sz : total z+j=h) :
    Tendsto (fun k => diag unitC x (G k) j z) atTop (𝓝 (diag unitC x L j z)) := by
  induction j generalizing z with
  | zero => exact s z (by simpa using sz)
  | succ j ih =>
    simp only [diag,D]
    exact tendsto_finsetSum _ fun i _ => (ih (z+unitC i) (by rw [increment];omega)).const_mul _

omit [Nonempty I] [DecidableEq I] in
lemma ezero : total (0 : Count I) = 0 := by simp [total]

omit [Nonempty I] in
lemma totUnit (i : I) : total (unitC i) = 1 := by simp [total,unitC]

omit [Nonempty I] in
lemma expand (f : Pay I) (xs : List (Vec I)) :
    expectation unitC f xs 0 =
      ∑ z ∈ outcomes I xs.length, f z * mass xs z := by
  simpa [mono] using atoms xs (1 : Vec I) f

omit [Nonempty I] in
lemma expandD (f : Pay I) (x : Vec I) (n : ℕ) :
    diag unitC x f n 0 = ∑ z ∈ outcomes I n, f z * mass (List.replicate n x) z := by
  simpa only [List.length_replicate,iidEval] using expand f (List.replicate n x)

omit [Nonempty I] in
lemma massPos (hm : Full μ) {z : Count I} (hz : total z = h) :
    0 < mass (List.replicate h μ) z := by
  rw [iidMass _ _ _ hz]
  exact div_pos (mul_pos (by exact_mod_cast Nat.factorial_pos h) (monoPos hm z)) (facPos _)

omit [Nonempty I] in
lemma bounded (hm : Full μ) (c : Center μ n g) (z : Count I) (sz : total z = n+1) :
    g z ≤ ((n:ℝ)+1)^(n+1) / mass (List.replicate (n+1) μ) z := by
  apply (le_div_iff₀ (massPos hm sz)).mpr
  rw [← c.val,expandD]
  exact single_le_sum (f:=fun w => g w * mass (List.replicate (n+1) μ) w)
    (fun w hw => (mul_pos (c.reg.1 w) (massPos hm ((memOut _ _).mp hw))).le)
    ((memOut _ _).mpr sz)

omit [Nonempty I] in
lemma extract (hm : Full μ) (c : ∀ k, Center μ n (G k)) :
    ∃ L : Pay I, ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqOn (n+1) (G ∘ φ) L := by
  classical
  let u := fun z : Count I => if total z = n+1 then
    ((n:ℝ)+1)^(n+1) / mass (List.replicate (n+1) μ) z else 0
  let X := fun k z => if total z = n+1 then G k z else 0
  have b : ∀ k, X k ∈ Set.Icc 0 u := by
    intro k
    constructor
    · intro z
      simp only [X,Pi.zero_apply]
      split
      · exact ((c k).reg.1 _).le
      exact le_rfl
    intro z
    simp only [X,u]
    split
    · exact bounded hm (c k) z (by assumption)
    exact le_rfl
  obtain ⟨L,_,φ,mono,lim⟩ := isCompact_Icc.tendsto_subseq b
  refine ⟨L,φ,mono,fun z sz => ?_⟩
  simpa [Function.comp_def,X,sz] using tendsto_pi_nhds.mp lim z

#print axioms extract
structure Limit (μ : Vec I) (n : ℕ) (L : Pay I) : Prop where
  seq : ∃ G : ℕ → Pay I, SeqOn (n+1) G L ∧ (∀ k, Center μ n (G k)) ∧
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ k, ∃ t : Vec I, Full t ∧
      ∃ c : ℝ, 0 < c ∧ G k = tilt t c (ker (b k : ℝ))
  full : Full μ

theorem build (hm : Full μ) (sum : ∑ i, μ i = (n:ℝ)+1) :
    ∃ L : Pay I, Limit μ n L := by
  let β := fun k : ℕ => k+1
  choose t pt c pc fit using fun k => center hm sum (ker (β k : ℝ))
    (kerRegular (β:=(β k:ℝ)) (by unfold β; positivity))
  obtain ⟨L,φ,m,top⟩ := extract hm fit
  refine ⟨L,⟨⟨_,top,fun k => fit (φ k),β ∘ φ,?_,fun k => ⟨_,pt _,_,pc _,rfl⟩⟩,hm⟩⟩
  exact tendsto_atTop_mono (fun k => Nat.le_succ (φ k)) m.tendsto_atTop

omit [Nonempty I] in
lemma Limit.grad (a : Limit μ n L) (i : I) :
    diag unitC μ L n (unitC i) = ((n:ℝ)+1)^n := by
  obtain ⟨G,s,c,_⟩ := a.seq
  have h := diagLim s μ n (unitC i) (by rw [totUnit];omega)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Eventually.of_forall fun k => ((c k).grad i).symm))

omit [Nonempty I] in
lemma Limit.val (a : Limit μ n L) :
    diag unitC μ L (n+1) 0 = ((n:ℝ)+1)^(n+1) := by
  obtain ⟨G,s,c,_⟩ := a.seq
  have h := diagLim s μ (n+1) 0 (by rw [ezero];omega)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Eventually.of_forall fun k => (c k).val.symm))

omit [Nonempty I] in
lemma Limit.nn (a : Limit μ n L) {z : Count I} (hz : total z = n+1) :
    0 ≤ L z := by
  obtain ⟨G,s,c,_⟩ := a.seq
  exact ge_of_tendsto (s z hz) (Eventually.of_forall fun k => ((c k).reg.1 z).le)

omit [Nonempty I] in
lemma exchangeIdentity (u v : Count I) (i j : I)
    (t : Vec I) (c : ℝ) (k : ℕ) :
    let f := tilt t c (ker (k:ℝ))
    f (u+unitC i) * f (v+unitC j) =
      f (u+unitC j) * f (v+unitC i) *
      ((((u j:ℝ)+1)*((v i:ℝ)+1))/(((u i:ℝ)+1)*((v j:ℝ)+1)))^k := by
  simp only [tilt,monoStep,kerStep,rate,Real.rpow_natCast,div_pow,mul_pow]
  field_simp

omit [Nonempty I] in
lemma Limit.swap (a : Limit μ n L) (u v : Count I) (hu : total u=n) (hv : total v=n)
    (i j : I) (hi : v i ≤ u i) (hj : u j ≤ v j) :
    L (u+unitC i) * L (v+unitC j) =
      L (u+unitC j) * L (v+unitC i) * (if v i = u i ∧ u j = v j then 1 else 0) := by
  obtain ⟨G,s,_,b,tb,eq⟩ := a.seq
  let r := (((u j:ℝ)+1)*((v i:ℝ)+1))/(((u i:ℝ)+1)*((v j:ℝ)+1))
  have lim : Tendsto (fun k => r^(b k)) atTop (𝓝 (if v i = u i ∧ u j = v j then (1:ℝ) else 0)) := by
    split
    next e =>
      have er : r = 1 := by unfold r; rw [e.1,e.2,mul_comm,div_self (by positivity)]
      simp [er]
    next e =>
      have hl : r < 1 := by
        unfold r
        rw [div_lt_one (by positivity)]
        have p : (u j:ℝ) ≤ v j := by exact_mod_cast hj
        have q : (v i:ℝ) ≤ u i := by exact_mod_cast hi
        rw [mul_comm]
        rcases hi.eq_or_lt with h|h
        · have ss : (u j:ℝ) < v j := by exact_mod_cast hj.lt_of_ne (fun he => e ⟨h,he⟩)
          rw [h]
          exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
        have ss : (v i:ℝ) < u i := by exact_mod_cast h
        exact (mul_lt_mul_of_pos_right (show (v i:ℝ)+1 < u i+1 by linarith)
          (by positivity : (0:ℝ)<u j+1)).trans_le
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold r; positivity) hl).comp tb
  have U := fun i => s (u+unitC i) (by rw [increment,hu])
  have Vv := fun j => s (v+unitC j) (by rw [increment,hv])
  apply tendsto_nhds_unique ((U i).mul (Vv j))
  apply (((U j).mul (Vv i)).mul lim).congr'
  apply Eventually.of_forall
  intro k
  obtain ⟨t,_,c,_,e⟩ := eq k
  dsimp only
  rw [e]
  exact (exchangeIdentity u v i j t c (b k)).symm

omit [Nonempty I] [Fintype I] in
lemma peelUnit {z : Count I} {i : I} (p : 0 < z i) : ∃ u, z = u+unitC i := by
  refine ⟨z - unitC i,?_⟩
  funext j
  change z j = z j - unitC i j + unitC i j
  by_cases ij : j = i
  · subst j; simp [unitC]; omega
  simp [unitC,ij]

omit [Nonempty I] in
lemma Limit.width (a : Limit μ n L) {z w : Count I} (hz : total z=n+1) (hw : total w=n+1)
    (pz : 0 < L z) (pw : 0 < L w) (i : I) : z i ≤ w i+1 := by
  by_contra! ht
  have he : ∃ j, z j < w j := by
    by_contra! h
    have e := sum_lt_sum (s:=univ) (fun j _ => h j) ⟨i,mem_univ i,by omega⟩
    exact e.ne (hw.trans hz.symm)
  obtain ⟨j,hj⟩ := he
  have ne : i ≠ j := by intro e; subst j;omega
  obtain ⟨u,rfl⟩ := peelUnit (i:=i) (z:=z) (by omega)
  obtain ⟨v,rfl⟩ := peelUnit (i:=j) (z:=w) (by omega)
  rw [increment] at hz hw
  simp only [Pi.add_apply,unitC,ne,ne.symm,ite_true,ite_false,add_zero] at ht hj
  have eq := a.swap u v (by omega) (by omega) i j (by omega) (by omega)
  simp only [show v i ≠ u i by omega,false_and,ite_false,mul_zero] at eq
  exact (mul_pos pz pw).ne' eq

#print axioms Limit.width
omit [Nonempty I] in
lemma moment (μ : Vec I) (L : Pay I) (i : I) (k : ℕ) (a : Count I) :
    diag unitC μ (fun z => (z i:ℝ) * L z) (k+1) a =
    a i * diag unitC μ L (k+1) a +
      ((k:ℝ)+1)* μ i * diag unitC μ L k (a+unitC i) := by
  induction k generalizing a with
  | zero =>
    simp only [diag,D]
    have e : ∀ j, μ j * (((a+unitC j) i:ℝ) * L (a+unitC j)) =
        a i * (μ j * L (a+unitC j)) + (if j=i then μ i * L (a+unitC i) else 0) := by
      intro j
      by_cases h : j=i
      · subst j; simp [unitC];ring
      simp [unitC,h,Ne.symm h];ring
    simp_rw [e]
    rw [sum_add_distrib,← mul_sum]
    simp
  | succ k ih =>
    rw [diag]
    let g := diag unitC μ L (k+1)
    have e : ∀ j, μ j * diag unitC μ (fun z => (z i:ℝ)*L z) (k+1) (a+unitC j) =
        a i * (μ j * g (a+unitC j)) + (if j=i then μ i * g (a+unitC i) else 0)
        + ((k:ℝ)+1)*μ i * (μ j * diag unitC μ L k (a+unitC i+unitC j)) := by
      intro j
      rw [ih,add_right_comm a (unitC j) (unitC i)]
      unfold g
      by_cases h : j=i
      · subst j; simp only [Pi.add_apply,unitC,ite_true,Nat.cast_add,Nat.cast_one]; ring
      simp only [Pi.add_apply,unitC,h,Ne.symm h,ite_false,add_zero]; ring
    change (∑ j, μ j * diag unitC μ (fun z => (z i:ℝ)*L z) (k+1) (a+unitC j)) =
      a i * (∑ j, μ j * g (a+unitC j)) + _ * g (a+unitC i)
    simp_rw [e]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
      sum_ite_eq']
    simp only [mem_univ,ite_true]
    change _ + ((k:ℝ)+1)*μ i*g (a+unitC i) = _
    push_cast
    ring

omit [Nonempty I] in
lemma Limit.mean (a : Limit μ n L) (i : I) :
    ∑ z ∈ outcomes I (n+1), ((z i:ℝ) * (L z * mass (List.replicate (n+1) μ) z)) =
      μ i * ∑ z ∈ outcomes I (n+1), L z * mass (List.replicate (n+1) μ) z := by
  have eq := moment μ L i n 0
  rw [zero_add,a.grad,a.val,expandD] at eq
  simp only [Pi.zero_apply,Nat.cast_zero,zero_mul,zero_add,mul_assoc] at eq
  rw [eq,←expandD,a.val,pow_succ]
  ring

omit [Nonempty I] in
lemma Limit.near (a : Limit μ n L) {z : Count I} (hz : total z=n+1) (pz : 0 < L z)
    (i : I) : (z i:ℝ) < μ i + 1 ∧ μ i < z i + 1 := by
  let W := fun w => L w * mass (List.replicate (n+1) μ) w
  let T := outcomes I (n+1)
  have ne : z ∈ T := (memOut _ _).mpr hz
  have p : 0 < W z := mul_pos pz (massPos a.full hz)
  have l : ∀ w ∈ T, (z i:ℝ) * W w ≤ ((w i:ℝ)+1) * W w ∧
      (w i:ℝ) * W w ≤ ((z i:ℝ)+1) * W w := by
    intro w hw
    have tw := (memOut _ _).mp hw
    rcases (a.nn tw).eq_or_lt with e|e
    · simp [W,←e]
    have h := (mul_pos e (massPos a.full tw)).le
    exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast a.width hz tw pz e i) h,
           mul_le_mul_of_nonneg_right (by exact_mod_cast a.width tw hz e pz i) h⟩
  have st : (z i:ℝ) * W z < ((z i:ℝ)+1) * W z := by linarith
  have l1 := sum_lt_sum (s:=T) (fun w hw => (l w hw).1) ⟨z,ne,st⟩
  have l2 := sum_lt_sum (s:=T) (fun w hw => (l w hw).2) ⟨z,ne,st⟩
  have pos : 0 < ∑ w ∈ T, W w := sum_pos' (fun w hw =>
    mul_nonneg (a.nn ((memOut _ _).mp hw)) (massPos a.full ((memOut _ _).mp hw)).le) ⟨z,ne,p⟩
  have eq : (∑ w ∈ T, (w i:ℝ)*W w) = μ i * ∑ w ∈ T, W w := a.mean i
  simp only [add_mul,one_mul,sum_add_distrib,←mul_sum,eq] at l1 l2
  exact ⟨lt_of_mul_lt_mul_right (by linarith : (z i:ℝ)*(∑ w ∈ T,W w) <
    (μ i+1)*(∑ w ∈ T,W w)) pos.le,lt_of_mul_lt_mul_right (by linarith :
    μ i*(∑ w ∈ T,W w) < ((z i:ℝ)+1)*(∑ w ∈ T,W w)) pos.le⟩

#print axioms Limit.near
omit [Nonempty I] in
lemma expLim (s : SeqOn h G L) (xs : List (Vec I)) (sz : xs.length=h) :
    Tendsto (fun k => expectation unitC (G k) xs 0) atTop (𝓝 (expectation unitC L xs 0)) := by
  simp only [expand]
  exact tendsto_finsetSum _ fun z hz => (s z (((memOut _ _).mp hz).trans sz)).mul_const _

omit [Nonempty I] in
lemma Limit.lower (a : Limit μ n L) (sum : xs.sum=μ) (sz : xs.length=n+1)
    (law : ∀ x ∈ xs, Law x) : 1 ≤ expectation unitC L xs 0 := by
  obtain ⟨G,s,c,_⟩ := a.seq
  exact ge_of_tendsto (expLim s xs sz) (Eventually.of_forall fun k =>
    coefficient (c k).reg (fun x hx => (law x hx).good) ((c k).low xs sum sz law))

omit [Nonempty I] in
lemma Center.linear (a : Center μ n g) (x : Vec I) :
    D unitC x (diag unitC μ g n) 0 = (∑ i, x i) * ((n:ℝ)+1)^n := by
  simp only [D,zero_add,a.grad,sum_mul]

lemma Center.upper (a : Center μ n g) (hm : Full μ) (hx : Good x) :
    diag unitC x g (n+1) 0 ≤ (∑ i, x i)^(n+1) := by
  let c := (∑ i, x i)/((n:ℝ)+1)
  have pc : 0 ≤ c := div_nonneg (sum_nonneg (fun i _ => hx.1 i)) (by positivity)
  have eq : D unitC x (diag unitC μ g n) 0 = c * diag unitC μ g (n+1) 0 := by
    rw [a.linear,a.val,pow_succ]
    unfold c
    field_simp
  have u := tangent a.reg hx hm.good n 0 pc eq.le
  rw [a.val,←mul_pow,show c*((n:ℝ)+1) = _ from div_mul_cancel₀ (∑ i, x i) (by positivity)] at u
  exact u

lemma Limit.upper (a : Limit μ n L) (hx : Good x) :
    diag unitC x L (n+1) 0 ≤ (∑ i, x i)^(n+1) := by
  obtain ⟨G,s,c,_⟩ := a.seq
  exact le_of_tendsto (diagLim s x _ _ (by rw [ezero];omega))
    (Eventually.of_forall fun k => (c k).upper a.full hx)

#print axioms Limit.lower
#print axioms Limit.upper
omit [Nonempty I] [DecidableEq I] in
lemma allCS {A : Mat I} (hs : Sym A) (hp : Pos A) (hm : Good μ) (neg : Neg A μ)
    (v : Vec I) : B A v v * B A μ μ ≤ (B A v μ)^2 := by
  by_cases h : ∀ c : ℝ, v ≠ c • μ
  · have g := reverseCS hs hp hm neg h
    rw [div_mul_eq_mul_div,← sq] at g
    exact ((lt_div_iff₀ (Bpos hp hm hm)).mp g).le
  push Not at h
  obtain ⟨c,rfl⟩ := h
  rw [smB,smB,symB hs μ (c • μ),smB]
  exact le_of_eq (by ring)

def KernelOK (A : Mat I) (μ : Vec I) :=
  (∀ v, B A v μ = 0 → B A v v ≤ 0) ∧
  (∀ v, B A v μ = 0 → B A v v = 0 → ∀ y, B A y v = 0)

omit [Nonempty I] [DecidableEq I] in
lemma nullRule (hs : Sym A) (hp : ∀ i j, 0 ≤ A i j) (hm : Full μ)
    (cs : ∀ v, B A v v * B A μ μ ≤ (B A v μ)^2) : KernelOK A μ := by
  by_cases p : 0 < B A μ μ
  · have ne : ∀ v, B A v μ = 0 → B A v v ≤ 0 := by
      intro v eq
      have l := cs v
      rw [eq,zero_pow (by decide : 2 ≠ 0)] at l
      exact nonpos_of_mul_nonpos_left l p
    refine ⟨ne,?_⟩
    intro v e z y
    have lin : ∀ t : ℝ, (B A y y + 2*t*B A y v) * B A μ μ ≤ B A y μ ^ 2 := by
      intro t
      have h := cs (y+t • v)
      rw [addB,addB,smB A v μ,e,mul_zero,add_zero,symB hs y (y+t • v),addB,
        smB,smB,symB hs v (y+t • v),addB,smB,z,symB hs v y] at h
      linarith only [h]
    by_contra h
    let t := ((B A y μ)^2/B A μ μ + 1 - B A y y)/(2*B A y v)
    have u := lin t
    have tu : 2*t*B A y v = (B A y μ)^2/B A μ μ + 1 - B A y y := by
      rw [mul_comm 2 t,mul_assoc]
      exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h)
    rw [tu] at u
    have a := div_mul_cancel₀ ((B A y μ)^2) p.ne'
    linarith
  have eq : ∀ i j, A i j = 0 := by
    intro i j
    by_contra h
    apply p
    have hn : ∀ k, 0 ≤ V A μ k := fun k =>
      sum_nonneg fun l _ => mul_nonneg (hp k l) (hm l).le
    exact sum_pos' (fun k _ => mul_nonneg (hm k).le (hn k)) ⟨i,mem_univ i,
      mul_pos (hm i) (sum_pos' (fun k _ => mul_nonneg (hp i k) (hm k).le)
        ⟨j,mem_univ j,mul_pos ((hp i j).lt_of_ne (Ne.symm h)) (hm j)⟩)⟩
  simp [KernelOK,B,V,eq]

omit [Nonempty I] in
lemma bilLim (s : SeqOn h G L) (μ v w : Vec I) (k : ℕ) (z : Count I)
    (sz : total z + k + 2 = h) :
    Tendsto (fun j => B (H unitC (diag unitC μ (G j) k) z) v w) atTop
      (𝓝 (B (H unitC (diag unitC μ L k) z) v w)) := by
  unfold B V H
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  exact (diagLim s μ k _ (by rw [increment,increment];omega)).mul_const _

lemma Limit.ok (a : Limit μ n L) (k : ℕ) (z : Count I) (sz : total z+k+2=n+1) :
    KernelOK (H unitC (diag unitC μ L k) z) μ := by
  obtain ⟨G,s,c,_⟩ := a.seq
  have reg := fun j => diagReg (c j).reg a.full.good k
  apply nullRule (Hsym _ _ _) _ a.full
  · intro v
    have b := fun x y => bilLim s μ x y k z sz
    exact le_of_tendsto_of_tendsto ((b v v).mul (b μ μ)) ((b v μ).pow 2)
      (Eventually.of_forall fun j => allCS (Hsym _ _ _) (fun i l => (reg j).1 _)
        a.full.good ((reg j).2 z μ a.full.good) v)
  intro i j
  exact ge_of_tendsto (diagLim s μ k (z+unitC i+unitC j) (by rw [increment,increment];omega))
    (Eventually.of_forall fun j => ((reg j).1 _).le)

#print axioms Limit.ok
def NullDir (L : Pay I) (n : ℕ) (v : Vec I) :=
  ∀ z, total z = n → D unitC v L z = 0

omit [Nonempty I] in
lemma remove (z : Count I) (hz : 0 < total z) : ∃ u i, z = u+unitC i := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < z i := by
    by_contra! h
    have e : total z ≤ 0 := sum_nonpos fun i _ => h i
    exact hz.not_ge e
  obtain ⟨u,hu⟩ := peelUnit hi
  exact ⟨u,i,hu⟩

lemma propagate (a : Limit μ n L) (v : Vec I) (k : ℕ) (hk : k ≤ n)
    (lin : ∀ z, total z+k = n → D unitC v (diag unitC μ L k) z = 0)
    (quad : ∀ z j, k=j+1 → total z+k = n →
      D unitC v (D unitC v (diag unitC μ L j)) z = 0) :
    NullDir L n v := by
  induction k with
  | zero => exact fun z hz => lin z hz
  | succ k ih =>
    have child : ∀ z, total z + (k+1) = n → ∀ i,
        D unitC v (diag unitC μ L k) (z+unitC i) = 0 := by
      intro z hz i
      have l := lin z hz
      have q := quad z k rfl hz
      rw [diag,asB] at l
      rw [asB] at q
      let u : Vec I := fun j => if j=i then 1 else 0
      have e := (a.ok k z (by omega)).2 v l q u
      rw [← asB] at e
      simpa only [D,u,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] using e
    apply ih (by omega)
    · intro z hz
      obtain ⟨u,i,rfl⟩ := remove z (by omega)
      rw [increment] at hz
      exact child u (by omega) i
    intro z j e hz
    subst k
    obtain ⟨u,i,rfl⟩ := remove z (by omega)
    rw [increment] at hz
    let f := diag unitC μ L j
    have non : ∀ l, D unitC v (D unitC v f) (u+unitC l) ≤ 0 := by
      intro l
      have b := child u (by omega) l
      rw [diag,asB] at b
      rw [asB]
      exact (a.ok j _ (by rw [increment];omega)).1 _ b
    have tot := quad u (j+1) rfl (by omega)
    rw [diag,commute unitC _ v μ,commute unitC _ v μ] at tot
    have ev := (sum_eq_zero_iff_of_nonpos (s:=univ)
      (f:=fun l => μ l * D unitC v (D unitC v f) (u+unitC l))
      (fun l _ => mul_nonpos_of_nonneg_of_nonpos (a.full l).le (non l))).mp tot
    exact (mul_eq_zero.mp (ev i (mem_univ i))).resolve_left (a.full i).ne'

#print axioms propagate
omit [Nonempty I] in
lemma cascade (hf : Regular unitC g) (hx : Good x) (hm : Good μ) (j : ℕ)
    (b : D unitC x (diag unitC μ g (j+1)) 0 ≤ diag unitC μ g (j+2) 0) :
    D unitC x (diag unitC μ (D unitC x g) j) 0 ≤
      diag unitC μ (D unitC x g) (j+1) 0 := by
  rw [cross,cross]
  have h := diagReg hf hm j
  have a := swapBound h hx hm 0
  apply le_of_mul_le_mul_right _ ((next (next h hm) hm).1 0)
  apply a.trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left b ((next (next h hm) hx).1 0).le

omit [Nonempty I] in
lemma chainOne (hf : Regular unitC g) (hx : Good x) (hm : Good μ) (j : ℕ)
    (b : D unitC x (diag unitC μ g j) 0 ≤ diag unitC μ g (j+1) 0) :
    diag unitC x g (j+1) 0 ≤ D unitC x (diag unitC μ g j) 0 := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    have h := cascade hf hx hm j b
    have t := tangent (next hf hx) hx hm j 0 (c:=1) zero_le_one (by rw [one_mul];exact h)
    rw [cross,cross,one_pow,one_mul] at t
    exact t

omit [Nonempty I] [DecidableEq I] in
lemma emptyCount (z : Count I) (hz : total z=0) : z = 0 := by
  funext i
  have b : z i ≤ total z := single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Nat.eq_zero_of_le_zero (b.trans hz.le)

lemma Limit.flat (a : Limit μ n L) (hm : ∑ i, μ i = (n:ℝ)+1) (gx : Good x)
    (sx : ∑ i, x i = (n:ℝ)+1) (eq : ((n:ℝ)+1)^(n+1) ≤ diag unitC x L (n+1) 0) :
    NullDir L n (x-μ) := by
  have lin : D unitC x (diag unitC μ L n) 0 = ((n:ℝ)+1)^(n+1) := by
    simp only [D,zero_add,a.grad,←sum_mul,sx,pow_succ]
    ring
  apply propagate a (x-μ) n le_rfl
  · intro z hz
    rw [emptyCount z (by omega)]
    simp only [D,Pi.sub_apply,sub_mul,sum_sub_distrib,zero_add,a.grad,←sum_mul,sx,hm,sub_self]
  intro z j he hz
  rw [emptyCount z (by omega)]
  subst n
  let A := H unitC (diag unitC μ L j) 0
  have pos : diag unitC x L (j+2) 0 ≤ B A x x := by
    obtain ⟨G,s,c,_⟩ := a.seq
    apply le_of_tendsto_of_tendsto (diagLim s x _ _ (by rw [ezero];omega))
      (bilLim s μ x x j 0 (by rw [ezero];omega))
    apply Eventually.of_forall
    intro k
    have b := cascade (c k).reg gx a.full.good j (by
      rw [(c k).linear,sx,(c k).val,pow_succ _ (j+1),mul_comm])
    have u := chainOne (next (c k).reg gx) gx a.full.good _ b
    rw [cross,cross] at u
    dsimp only
    rw [←asB]
    exact u
  have l : B A x μ = ((j:ℝ)+1+1)^(j+2) := by
    unfold A
    rw [←asB]
    push_cast at lin
    exact lin
  have v : B A μ μ = ((j:ℝ)+1+1)^(j+2) := by
    unfold A
    rw [←asB]
    have b := a.val
    push_cast at b
    exact b
  have non := (a.ok j 0 (by rw [ezero];omega)).1 (x-μ) (by rw [subB];exact sub_eq_zero.mpr (l.trans v.symm))
  rw [asB]
  refine non.antisymm ?_
  change 0 ≤ B A (x-μ) (x-μ)
  rw [sqSub (Hsym _ _ _),symB (Hsym _ _ _) μ x]
  have e := eq.trans pos
  push_cast at e
  linarith only [e,l,v]

#print axioms Limit.flat

omit [Nonempty I] in
lemma alt {v : Vec I} (nv : NullDir L n v) {w : Count I} (hw : total w=n)
    {i : I} (pi : 0 < L (w+unitC i)) (vi : v i ≠ 0) :
    ∃ j, j ≠ i ∧ L (w+unitC j) ≠ 0 := by
  by_contra! bad
  have t := nv w hw
  unfold D at t
  rw [sum_eq_single i (fun j _ ne => by rw [bad j ne,mul_zero]) (by simp)] at t
  exact mul_ne_zero vi pi.ne' t

omit [Nonempty I] in
lemma Limit.lone (a : Limit μ n L) {v : Vec I} (nv : NullDir L n v)
    {w : Count I} (hw : total w=n) {i : I} (pi : 0 < L (w+unitC i)) (vi : v i ≠ 0) :
    w i = 0 := by
  obtain ⟨j,ne,nj⟩ := alt nv hw pi vi
  have pj := (a.nn (z:=w+unitC j) (by rw [increment,hw])).lt_of_ne (Ne.symm nj)
  by_contra hn
  obtain ⟨u,rfl⟩ := peelUnit (Nat.pos_of_ne_zero hn)
  rw [add_right_comm] at pj
  have ht : total (u+unitC j)=n := by rw [increment];rwa [increment] at hw
  obtain ⟨k,nk,nz⟩ := alt nv ht pj vi
  have bad := a.width (by rw [increment,hw]) (by rw [increment,ht]) pi
    ((a.nn (z:=u+unitC j+unitC k) (by rw [increment,ht])).lt_of_ne (Ne.symm nz)) i
  simp [unitC,Ne.symm ne,Ne.symm nk] at bad

omit [Nonempty I] in
lemma Limit.sqFree (a : Limit μ n L) {w : Count I} (hw : total w=n) {i j : I}
    (pi : 0 < L (w+unitC i)) (pj : 0 < L (w+unitC j))
    {v : Vec I} (nv : NullDir L n v) (vi : 0 < v i) (vj : v j < 0)
    (b : Count I) (k : I) (wk : w=b+unitC k) :
    L (b+unitC i+unitC j) = 0 := by
  subst w
  have hh := hw
  rw [increment] at hw
  let c := b + unitC k
  let U := b + unitC i
  let W := b + unitC j
  have hu : total U = n := by unfold U;rw [increment,hw]
  have hW : total W = n := by unfold W;rw [increment,hw]
  by_contra h
  have p : 0 < L (U+unitC j) := (a.nn (by rw [increment,hu])).lt_of_ne (Ne.symm h)
  have pp : L (W+unitC i) = L (U+unitC j) := by unfold U W; rw [add_right_comm]
  have ki : k ≠ i := by
    intro he
    have t := a.lone nv hh pi vi.ne'
    simp [unitC,he] at t
  have kj : k ≠ j := by
    intro he
    have t := a.lone nv hh pj vj.ne
    simp [unitC,he] at t
  have h1 : L (U+unitC i) = 0 := by
    by_contra h'
    have t := a.lone nv hu ((a.nn (by rw [increment,hu])).lt_of_ne (Ne.symm h')) vi.ne'
    simp [U,unitC] at t
  have h2 : L (W+unitC j) = 0 := by
    by_contra h'
    have t := a.lone nv hW ((a.nn (by rw [increment,hW])).lt_of_ne (Ne.symm h')) vj.ne
    simp [W,unitC] at t
  have l : ∀ x, v x * (L (U+unitC x) * L (c+unitC j)) ≤
      v x * (L (W+unitC x) * L (c+unitC i)) := by
    intro x
    by_cases xi : x=i
    · subst x
      rw [pp,show L (U+unitC i)=0 from h1,zero_mul,mul_zero]
      exact (mul_pos vi (mul_pos p pi)).le
    by_cases xj : x=j
    · subst x
      rw [show L (W+unitC j)=0 from h2,zero_mul,mul_zero]
      exact (mul_neg_of_neg_of_pos vj (mul_pos p pj)).le
    have e1 : c i = (b+unitC x) i := by simp [c,unitC,Ne.symm xi,Ne.symm ki]
    have e2 : (b+unitC x) j = c j := by simp [c,unitC,Ne.symm xj,Ne.symm kj]
    have s := a.swap (b+unitC x) c (by rw [increment,hw]) hh i j e1.le e2.le
    simp [e1,e2] at s
    unfold U W
    rw [add_right_comm b (unitC i),add_right_comm b (unitC j),s]
  have st : v i * (L (U+unitC i)*L (c+unitC j)) < v i * (L (W+unitC i)*L (c+unitC i)) := by
    rw [pp,show L (U+unitC i)=0 from h1,zero_mul,mul_zero]
    exact mul_pos vi (mul_pos p pi)
  have bad := sum_lt_sum (s:=univ) (fun x _ => l x) ⟨i,mem_univ i,st⟩
  simp only [←mul_assoc,←sum_mul,show ∑ x, v x * L (U+unitC x) = 0 from nv U hu,
    show ∑ x, v x * L (W+unitC x) = 0 from nv W hW,zero_mul,lt_self_iff_false] at bad


omit [Nonempty I] in
lemma Limit.trade (a : Limit μ n L) {b y : Count I} {k p : I}
    (hb : total b=n) (hy : total y=n+1) (pb : 0 < L (b+unitC k)) (py : 0 < L y)
    (low : y k ≤ b k) (high : b p < y p) : 0 < L (b+unitC p) := by
  have ne : k ≠ p := by intro e;subst p;omega
  obtain ⟨c,rfl⟩ := peelUnit (i:=p) (z:=y) (by omega)
  rw [increment] at hy
  simp only [Pi.add_apply,unitC,ne,ite_false,ite_true,add_zero] at low high
  have e := a.swap b c hb (by omega) k p low (by omega)
  have q := mul_pos pb py
  rw [e] at q
  exact (a.nn (by rw [increment,hb])).lt_of_ne (by
    intro he
    rw [←he,zero_mul,zero_mul] at q
    exact lt_irrefl _ q)

omit [Nonempty I] in
lemma Limit.base (a : Limit μ n L) {w : Count I} (hw : total w=n) {i j : I}
    (pi : 0 < L (w+unitC i)) (pj : 0 < L (w+unitC j))
    {v : Vec I} (nv : NullDir L n v) (vi : 0 < v i) (vj : v j < 0)
    {y : Count I} (hy : total y=n+1) (py : 0 < L y) (k : I) : w k ≤ y k := by
  by_contra! low
  have wi := a.lone nv hw pi vi.ne'
  have wj := a.lone nv hw pj vj.ne
  have ki : k ≠ i := by intro e; subst k;omega
  have kj : k ≠ j := by intro e; subst k;omega
  have ij : i ≠ j := by intro e;subst j;linarith
  have more : ∃ p, (w+unitC i) p < y p := by
    by_contra! h
    have e := sum_lt_sum (s:=univ) (fun l _ => h l)
      ⟨k,mem_univ k,by simp [unitC,ki,low]⟩
    have t : total (w+unitC i) = n+1 := by rw [increment,hw]
    exact e.ne (hy.trans t.symm)
  obtain ⟨p,hp⟩ := more
  obtain ⟨b,rfl⟩ := peelUnit (i:=k) (z:=w) (by omega)
  have h := a.sqFree hw pi pj nv vi vj b k rfl
  rw [increment] at hw
  rw [add_right_comm] at pi
  have aux := a.trade (b:=b+unitC i) (k:=k) (p:=p) (by rw [increment,hw]) hy pi py
    (by simp [unitC,ki] at low ⊢;omega) (by rw [add_right_comm] at hp; exact lt_of_le_of_lt (Nat.le_add_right _ _) hp)
  by_cases e : p=j
  · subst p; rw [h] at aux; exact lt_irrefl _ aux
  have bad := a.trade (b:=b+unitC i) (k:=p) (p:=j) (by rw [increment,hw])
    (by rw [increment,increment,hw]) aux pj (by
      have pk : p ≠ k := by intro he;subst p;simp [unitC,ki] at hp low;omega
      simp [unitC,e,pk]) (by simp [unitC,Ne.symm kj,Ne.symm ij])
  rw [h] at bad; exact lt_irrefl _ bad

#print axioms Limit.base

omit [Nonempty I] in
lemma Limit.lowerMean (a : Limit μ n L) (k : I) (m : ℕ)
    (bd : ∀ z, total z=n+1 → 0 < L z → m ≤ z k) : (m:ℝ) ≤ μ k := by
  let W := fun z => L z * mass (List.replicate (n+1) μ) z
  let T := outcomes I (n+1)
  have p : 0 < ∑ z ∈ T, W z := by
    change 0 < ∑ z ∈ outcomes I (n+1), L z * mass (List.replicate (n+1) μ) z
    rw [←expandD,a.val]; positivity
  apply le_of_mul_le_mul_right _ p
  have e := a.mean k
  unfold W T
  rw [← e,mul_sum]
  apply sum_le_sum
  intro z hz
  have sz := (memOut _ _).mp hz
  rcases (a.nn sz).eq_or_lt with h|h
  · simp [←h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bd z sz h) (mul_pos h (massPos a.full sz)).le

omit [Nonempty I] in
lemma Limit.attain (a : Limit μ n L) (i : I) :
    ∃ w, total w=n ∧ 0 < L (w+unitC i) := by
  by_contra! bad
  have eq : (∑ z ∈ outcomes I (n+1), (z i:ℝ) * (L z * mass (List.replicate (n+1) μ) z)) = 0 := by
    apply sum_eq_zero
    intro z hz
    have sz := (memOut _ _).mp hz
    by_cases h : z i=0
    · simp [h]
    obtain ⟨w,rfl⟩ := peelUnit (Nat.pos_of_ne_zero h)
    have le := bad w (by rw [increment] at sz;omega)
    rw [le.antisymm (a.nn sz),zero_mul,mul_zero]
  rw [a.mean,←expandD,a.val] at eq
  exact (mul_pos (a.full i) (by positivity : 0 < ((n:ℝ)+1)^(n+1))).ne' eq

omit [Nonempty I] in
lemma Limit.witness (a : Limit μ n L) {v : Vec I} (nv : NullDir L n v)
    (sv : ∑ k, v k = 0) (ne : v ≠ 0) :
    ∃ w i j, total w=n ∧ 0 < L (w+unitC i) ∧ 0 < L (w+unitC j) ∧ 0 < v i ∧ v j < 0 := by
  obtain ⟨i,vi⟩ : ∃ i, 0 < v i := by
    by_contra! bad
    exact ne (funext fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => bad j)).mp sv i (mem_univ _))
  obtain ⟨w,hw,pw⟩ := a.attain i
  obtain ⟨j,neg⟩ : ∃ j, v j * L (w+unitC j) < 0 := by
    by_contra! bad
    exact (mul_pos vi pw).ne' ((sum_eq_zero_iff_of_nonneg
      (fun j _ => bad j)).mp (nv w hw) i (mem_univ i))
  have pj : 0 < L (w+unitC j) := (a.nn (by rw [increment,hw])).lt_of_ne
    (fun e => by rw [←e,mul_zero] at neg; exact (lt_irrefl _ neg))
  exact ⟨w,i,j,hw,pw,pj,vi,neg_of_mul_neg_left neg pj.le⟩

def countsUp (μ : Vec I) : Count I := fun i => ⌈μ i⌉₊
def denom (μ : Vec I) : ℝ := ∑ i, (countsUp μ i:ℝ)
def common (μ : Vec I) : Vec I := fun i => countsUp μ i / denom μ

omit [Nonempty I] [DecidableEq I] in
lemma denomGe (μ : Vec I) : ∑ i, μ i ≤ denom μ := sum_le_sum fun _ _ => Nat.le_ceil _

omit [Nonempty I] [DecidableEq I] in
lemma commonLaw (μ : Vec I) (hp : 0 < denom μ) : Law (common μ) := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hp.le,?_⟩
  simp only [common,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ hp.ne'

omit [DecidableEq I] in
lemma arithImpossible (hn : 0 < n) {w : Count I} (hw : total w=n)
    {i j : I} (ij : i ≠ j) (wi : w i=0) (wj : w j=0)
    (rel : ∀ k, 0 < w k → (w k:ℝ) * (Fintype.card I - 1:ℝ) < (n:ℝ)+1) : False := by
  classical
  obtain ⟨k,_,mx⟩ := exists_max_image univ w univ_nonempty
  have p : 0 < w k := by
    by_contra! bad
    have h : total w ≤ 0 := sum_nonpos fun l h => (mx l h).trans bad
    omega
  have h : ∀ l, (w l:ℝ) ≤ w k - (if l=i then (w k:ℝ) else 0) -
        (if l=j then (w k:ℝ) else 0) := by
    intro l
    by_cases hi : l=i
    · subst l; simp [ij,wi]
    by_cases hj : l=j
    · subst l; simp [Ne.symm ij,wj]
    simp [hi,hj,mx l (mem_univ l)]
  have u := sum_le_sum (s:=univ) fun l _ => h l
  rw [← Nat.cast_sum,show ∑ l,w l=n from hw] at u
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true] at u
  have pk : (1:ℝ) ≤ w k := by exact_mod_cast p
  linarith only [u,pk,rel k p]
lemma Limit.rigid (a : Limit μ n L) (hn : 0 < n) (hm : ∑ i, μ i = (n:ℝ)+1)
    (nq : NullDir L n (((n:ℝ)+1) • common μ - μ))
    {v : Vec I} (nv : NullDir L n v) (sv : ∑ i, v i = 0) : v = 0 := by
  by_contra ne
  obtain ⟨w,i,j,hw,pi,pj,vi,vj⟩ := a.witness nv sv ne
  have ij : i ≠ j := by intro e;subst j;linarith
  have wi := a.lone nv hw pi vi.ne'
  have wj := a.lone nv hw pj vj.ne
  have low : ∀ k, (w k:ℝ) ≤ μ k := fun k =>
    a.lowerMean k _ (fun _ hy py => a.base hw pi pj nv vi vj hy py k)
  have sm : (n:ℝ)+1 < denom μ := by
    rw [← hm]
    apply sum_lt_sum (fun k _ => Nat.le_ceil (μ k))
    have mi := (a.near (by rw [increment,hw]) pj i).2
    simp [unitC,ij,wi] at mi
    have ci : 1 ≤ countsUp μ i := Nat.cast_pos (α:=ℝ) |>.mp
      ((a.full i).trans_le (Nat.le_ceil _))
    exact ⟨i,mem_univ i,mi.trans_le (by exact_mod_cast ci)⟩
  have ps : 0 < denom μ := lt_trans (by positivity) sm
  have fix : ∀ k, 0 < w k → ((n:ℝ)+1)*countsUp μ k = μ k * denom μ := by
    intro k pk
    obtain ⟨u,hu,pu⟩ := a.attain k
    have eq : (((n:ℝ)+1) • common μ - μ) k = 0 := by
      by_contra h
      have drop := a.lone nq hu pu h
      obtain ⟨l,nl,pl⟩ := alt nq hu pu h
      have sl : total (u+unitC l)=n+1 := by rw [increment,hu]
      have d := a.base hw pi pj nv vi vj sl ((a.nn sl).lt_of_ne (Ne.symm pl)) k
      simp [unitC,Ne.symm nl,drop] at d
      omega
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,common,← mul_div_assoc] at eq
    exact (div_eq_iff ps.ne').mp (sub_eq_zero.mp eq)
  have lge : ∀ k, μ k > w k := by
    intro k
    by_cases z : w k=0
    · simpa [z] using a.full k
    apply lt_of_le_of_ne (low k)
    intro he
    have eq : countsUp μ k = w k := by unfold countsUp;rw [←he,Nat.ceil_natCast]
    have b := fix k (Nat.pos_of_ne_zero z)
    rw [eq,he] at b
    exact (mul_lt_mul_of_pos_right sm (a.full k)).ne (by rw [b,mul_comm])
  have sc : (n:ℝ) + Fintype.card I ≤ denom μ := by
    have h : ∀ k, w k+1 ≤ countsUp μ k := fun k => Nat.succ_le_of_lt
      (Nat.cast_lt (α:=ℝ) |>.mp ((lge k).trans_le (Nat.le_ceil _)))
    have e := sum_le_sum (s:=univ) fun k _ => h k
    rw [sum_add_distrib,show (∑ k,w k)=n from hw] at e
    simp at e
    unfold denom
    exact_mod_cast e
  apply arithImpossible hn hw ij wi wj
  intro k pk
  have ki : k ≠ i := by intro e;subst k;omega
  have up : countsUp μ k ≤ w k + 1 := by
    apply Nat.ceil_le.mpr
    have h := (a.near (by rw [increment,hw]) pi k).2
    simp [unitC,ki] at h
    push_cast
    exact h.le
  have ub : (countsUp μ k:ℝ) ≤ (w k:ℝ)+1 := by exact_mod_cast up
  have b := (mul_lt_mul_of_pos_right (lge k) ps).trans_eq (fix k pk).symm
  have lo := mul_le_mul_of_nonneg_left sc (Nat.cast_nonneg (α:=ℝ) (w k))
  have hi := mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ (n:ℝ)+1)
  linarith only [b,lo,hi]

#print axioms Limit.rigid
/- A square-root reweighting retains information about the omitted first row. -/
def Triple (A B C : S → ℝ) :=
  ∀ z (u v : ℝ), 2*u*v*B z ≤ u^2*A z + v^2*C z

variable {A₀ B₀ C₀ : S → ℝ}

omit [Nonempty I] [DecidableEq I] in
lemma tripleD (e : I → S) (p : Triple A₀ B₀ C₀)
    (hx : Good x) (t : ℝ) :
    Triple (D e x A₀) (D e (t • x) B₀) (D e ((t^2) • x) C₀) := by
  intro z u v
  simp only [D,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (p (z+e i) u (t*v)) (hx.1 i)]

omit [Nonempty I] [DecidableEq I] in
lemma Dplus (e : I → S) (f : S → ℝ) (x y : Vec I) (z : S) :
    D e (x+y) f z = D e x f z + D e y f z := by
  simp [D,add_mul,sum_add_distrib]

omit [Nonempty I] [DecidableEq I] in
lemma Dminus (e : I → S) (f g : S → ℝ) (x : Vec I) (z : S) :
    D e x (f-g) z = D e x f z - D e x g z := by
  simp [D,mul_sub,sum_sub_distrib]

omit [Nonempty I] [DecidableEq I] in
lemma tripleScaled (e : I → S) {y : Vec I} {b : ℝ}
    (s : Scaled xs y b) (law : ∀ v ∈ xs, Law v) :
    ∃ w : Vec I, Scaled xs w (Real.sqrt b) ∧
      ∀ A B C : S → ℝ, Triple A B C → Triple (D e xs.sum A) (D e w B) (D e y C) := by
  induction s with
  | nil => exact ⟨0,by simpa using (Scaled.nil (I:=I)),by simp [Triple,D]⟩
  | @cons xs y x a b pa _ ih =>
    obtain ⟨w,sc,cont⟩ := ih (fun v hv => law v (List.mem_cons_of_mem _ hv))
    refine ⟨Real.sqrt a • x + w,?_,?_⟩
    · rw [Real.sqrt_mul pa.le]
      exact Scaled.cons (Real.sqrt_pos_of_pos pa) sc
    intro A B C h z u v
    have q := tripleD e h (law x (by simp)).good (Real.sqrt a)
    rw [Real.sq_sqrt pa.le] at q
    rw [List.sum_cons,Dplus,Dplus,Dplus]
    linarith only [q z u v,cont A B C h z u v]

omit [Nonempty I] [DecidableEq I] in
lemma tripleDiag (e : I → S) (f : S → ℝ) (pos : ∀ z, 0 ≤ f z)
    {U V W : Vec I}
    (ct : ∀ A B C : S → ℝ, Triple A B C → Triple (D e U A) (D e V B) (D e W C)) (k : ℕ) :
    Triple (diag e U f k) (diag e V f k) (diag e W f k) := by
  induction k with
  | zero =>
    intro z u v
    simp only [diag]
    linarith only [mul_nonneg (sq_nonneg (u-v)) (pos z)]
  | succ k ih => exact ct _ _ _ ih

omit [Nonempty I] [DecidableEq I] in
lemma splitTriple (e : I → S) (f : S → ℝ) (pos : ∀ z, 0 ≤ f z)
    (hx : Good x) (t : ℝ) {U V W : Vec I}
    (ct : ∀ A B C : S → ℝ, Triple A B C → Triple (D e U A) (D e V B) (D e W C)) (k : ℕ) :
    Triple (diag e (x+U) f k - diag e U f k)
      (diag e (t • x+V) f k - diag e V f k)
      (diag e ((t^2) • x+W) f k - diag e W f k) := by
  have both : ∀ A B C : S → ℝ, Triple A B C →
      Triple (D e (x+U) A) (D e (t • x+V) B) (D e ((t^2) • x+W) C) := by
    intro A B C h z u v
    rw [Dplus,Dplus,Dplus]
    linarith only [tripleD e h hx t z u v,ct _ _ _ h z u v]
  induction k with
  | zero => simp [diag,Triple]
  | succ k ih =>
    intro z u v
    have p := tripleD e (tripleDiag e f pos both k) hx t z u v
    have q := ct _ _ _ ih z u v
    simp only [Dminus] at q
    simp only [Pi.sub_apply,diag,Dplus]
    linarith only [p,q]

#print axioms splitTriple

omit [Nonempty I] in
lemma margin (c : Center (x :: xs).sum n g) (sz : xs.length=n)
    (laws : ∀ v ∈ x::xs, Law v) {y : Vec I} {a b t : ℝ} (pa : 0 < a) (sc : Scaled xs y b)
    (ht : 1 < t) (byy : a*b*(n:ℝ)^(n+1) ≤ diag unitC y g (n+1) 0) :
    (t*((n:ℝ)+1)^(n+1)+(t-1)*(n:ℝ)^(n+1) -
      t*(t-1)*diag unitC xs.sum g (n+1) 0)*(a*b) ≤
      t*diag unitC (a • x+y) g (n+1) 0 := by
  have law : ∀ v ∈ xs, Law v := fun v h => laws v (List.mem_cons_of_mem _ h)
  obtain ⟨w,sw,ct⟩ := tripleScaled unitC sc law
  have pb := (scaledLog sc law).1
  let r := Real.sqrt (a*b)
  have pr : 0 < r := Real.sqrt_pos_of_pos (mul_pos pa pb)
  have sq : r^2 = a*b := Real.sq_sqrt (mul_pos pa pb).le
  let v := Real.sqrt a • x+w
  have sv : Scaled (x::xs) v r := by
    unfold r
    rw [Real.sqrt_mul pa.le]
    exact Scaled.cons (Real.sqrt_pos_of_pos pa) sw
  have cap := c.low _ rfl (by rw [List.length_cons,sz]) laws _ _ sv
  rw [List.length_cons,sz,Nat.cast_add,Nat.cast_one,one_mul] at cap
  have pos := fun z => (c.reg.1 z).le
  have p := splitTriple unitC g pos (laws x (by simp)).good (Real.sqrt a) ct (n+1) 0 r 1
  have q := tripleDiag unitC g pos ct (n+1) 0 (t*r) 1
  simp only [Pi.sub_apply,Real.sq_sqrt pa.le,mul_one,one_pow,sq] at p
  rw [mul_pow,sq,one_pow] at q
  have eq := c.val
  rw [List.sum_cons] at eq
  rw [eq] at p
  change _ ≤ diag unitC (Real.sqrt a • x+w) g (n+1) 0 at cap
  have m := mul_le_mul_of_nonneg_left cap pr.le
  rw [mul_left_comm,←pow_two,sq] at m
  linarith only [mul_le_mul_of_nonneg_left p (zero_lt_one.trans ht).le,
    q,mul_le_mul_of_nonneg_left byy (sub_nonneg.mpr ht.le),
    mul_le_mul_of_nonneg_left m (zero_lt_one.trans ht).le]


omit [Nonempty I] in
lemma tailIneq (c : Center (x::xs).sum n g) (sz : xs.length=n) (hn : 0 < n)
    (laws : ∀ v ∈ x::xs, Law v) {t : ℝ} (ht : 1 < t) :
    t*((n:ℝ)+1)^(n+1)+(t-1)*(n:ℝ)^(n+1) -
      t*(t-1)*diag unitC xs.sum g (n+1) 0 ≤
      expectation unitC g (x::xs) 0 * (t*((n:ℝ)+1)^(n+1)) := by
  have pt := zero_lt_one.trans ht
  have hg : ∀ v ∈ xs, Good v := fun v h => (laws v (List.mem_cons_of_mem _ h)).good
  have hx := (laws x (by simp)).good
  have hc := c.low _ rfl (by rw [List.length_cons,sz]) laws
  have hf := c.reg
  apply (div_le_iff₀ (by positivity : 0 < t*((n:ℝ)+1)^(n+1))).mp
  rw [expectation]
  apply coefficient (next hf hx) hg
  intro y b hy
  have hem : xs ≠ [] := by intro h; rw [h,List.length_nil] at sz;omega
  have gy := scaledGood hy hg hem
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := D unitC x (diag unitC y g n) 0
  let b0 := diag unitC y g (n+1) 0
  have pa : 0 < a := (next (diagReg hf gy n) hx).1 _
  have pb : 0 < b0 := (diagReg hf gy (n+1)).1 _
  let r := (n:ℝ)*a
  have pr : 0 < r := mul_pos pn pa
  let v := b0 • x + r • y
  have gv : Good v := by
    have gx := scaleGood hx pb
    have g := scaleGood gy pr
    obtain ⟨i,hi⟩ := gx.2
    exact ⟨fun j => add_nonneg (gx.1 j) (g.1 j),i,add_pos_of_pos_of_nonneg hi (g.1 i)⟩

  have id : D unitC v (diag unitC y g n) 0 = ((n:ℝ)+1)*a*b0 := by
    calc
      _ = b0*a+r*b0 := by
        change _ = b0 * D unitC x (diag unitC y g n) 0 + r * D unitC y (diag unitC y g n) 0
        unfold D
        rw [mul_sum, mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by unfold r; ring
  have hi := tangent hf gv gy n 0 (c:=((n:ℝ)+1)*a) (by positivity) id.le
  let d := t*((n:ℝ)+1)^(n+1)
  have tail := peel hf hx hg hc _ _ hy
  rw [sz,cross,one_mul] at tail
  have byy : b0*(r^xs.length*b)*(n:ℝ)^(n+1) ≤ diag unitC (r • y) g (n+1) 0 := by
    rw [detScale,sz,pow_succ,pow_succ]
    change _ ≤ r^n * r * b0
    change (n:ℝ)^n * b ≤ a at tail
    have h := mul_le_mul_of_nonneg_left tail (by positivity : 0 ≤ b0*r^n*(n:ℝ))
    unfold r at h ⊢
    linarith only [h]
  have low := margin c sz laws pb (scaledAgain hy pr) ht byy
  rw [sz,cross]
  apply cancelCap pa pb
  rw [sz] at low
  have pd : 0 < d := by unfold d; positivity
  have m := low.trans (mul_le_mul_of_nonneg_left hi pt.le)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ pd]
  have u := mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ ((n:ℝ)+1)^(n+1))
  unfold d r b0 at *
  linarith only [u]

#print axioms tailIneq

omit [Nonempty I] in
lemma Limit.tail (a : Limit (x::xs).sum n L) (sz : xs.length=n) (hn : 0 < n)
    (laws : ∀ v ∈ x::xs, Law v) (opt : expectation unitC L (x::xs) 0 ≤ 1) :
    (n:ℝ)^(n+1) ≤ diag unitC xs.sum L (n+1) 0 := by
  obtain ⟨G,s,c,_⟩ := a.seq
  let d := ((n:ℝ)+1)^(n+1)
  let T := diag unitC xs.sum L (n+1) 0
  have le : ∀ t : ℝ, 1 < t → (n:ℝ)^(n+1) ≤ t*T := by
    intro t ht
    have u := diagLim s xs.sum (n+1) 0 (by rw [ezero];omega)
    have v := expLim s (x::xs) (by rw [List.length_cons,sz])
    have b := le_of_tendsto_of_tendsto
      ((u.const_mul (t*(t-1))).const_sub (t*d+(t-1)*(n:ℝ)^(n+1)))
      (v.mul_const (t*d)) (Eventually.of_forall fun k => tailIneq (c k) sz hn laws ht)
    have td : 0 < t*d := mul_pos (zero_lt_one.trans ht) (by unfold d; positivity)
    have l := b.trans (mul_le_of_le_one_left td.le opt)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
    unfold T
    linarith only [l]
  have ct : Continuous (fun t : ℝ => t*T) := continuous_id.mul continuous_const
  have r := ge_of_tendsto (ct.continuousWithinAt (s:=Set.Ioi 1) (x:=1))
    (Filter.eventually_of_mem self_mem_nhdsWithin le)
  simpa only [one_mul] using r

omit [Nonempty I] in
lemma expPerm {ys : List (Vec I)} (p : xs.Perm ys) (L : Pay I) :
    expectation unitC L xs = expectation unitC L ys := by
  induction p generalizing L with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y l => simp only [expectation,commute unitC L x y]
  | trans _ _ ih1 ih2 => exact (ih1 _).trans (ih2 _)

lemma Limit.equalRows (a : Limit xs.sum n L) (sz : xs.length = n+1) (hn : 0<n)
    (laws : ∀ v ∈ xs, Law v) (opt : expectation unitC L xs 0 ≤ 1)
    (nq : NullDir L n (((n:ℝ)+1) • common xs.sum - xs.sum)) :
    ∀ x ∈ xs, x = common xs.sum := by
  have hm := totalLaw laws
  rw [sz,Nat.cast_add,Nat.cast_one] at hm
  have hp : 0 < denom xs.sum := (show 0 < ∑ i, xs.sum i by rw [hm];positivity).trans_le (denomGe _)
  have sq := (commonLaw _ hp).2
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have d : 0 < (n:ℝ)+1 := by positivity
  have qm := a.rigid hn hm nq nq (by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,←mul_sum,hm,sq,mul_one,sub_self])
  have eq := sub_eq_zero.mp qm
  intro x hx
  classical
  obtain ⟨ys,perm⟩ : ∃ ys, xs.Perm (x::ys) := ⟨xs.erase x, (List.perm_cons_erase hx)⟩
  have ss := perm.sum_eq
  have lens := perm.length_eq
  rw [sz,List.length_cons] at lens
  have ly := Nat.succ.inj lens.symm
  have tail := (show Limit (x::ys).sum n L from ss ▸ a).tail ly hn
    (fun v hv => laws v (perm.mem_iff.mpr hv)) (by rw [←expPerm perm];exact opt)
  let t := ((n:ℝ)+1)/n
  have pt : 0 < t := div_pos d p
  have sy := totalLaw (xs:=ys) (fun v hv => laws v (perm.mem_iff.mpr (List.mem_cons_of_mem _ hv)))
  rw [ly] at sy
  have st : ∑ i, (t • ys.sum) i = (n:ℝ)+1 := by
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,sy,t,div_mul_cancel₀ _ p.ne']
  have gy : Good ys.sum := by
    refine ⟨List.sum_nonneg (fun v hv => (laws v (perm.mem_iff.mpr
      (List.mem_cons_of_mem _ hv))).1),?_⟩
    by_contra! bad
    have l := sum_nonpos (s:=univ) fun i _ => bad i
    linarith
  have v := a.flat hm (scaleGood gy pt) st (by
    rw [detScale]
    apply le_trans _ (mul_le_mul_of_nonneg_left tail (pow_nonneg pt.le _))
    rw [←mul_pow,show t*n=(n:ℝ)+1 from div_mul_cancel₀ _ p.ne'])
  have e := sub_eq_zero.mp (a.rigid hn hm nq v (by
    simp only [Pi.sub_apply,sum_sub_distrib,st,hm,sub_self]))
  rw [List.sum_cons] at ss
  funext i
  have r : t * ys.sum i = xs.sum i := congrFun e i
  have m : ((n:ℝ)+1)*common xs.sum i = xs.sum i := congrFun eq i
  have u : xs.sum i = x i + ys.sum i := congrFun ss i
  unfold t at r
  field_simp at r
  apply mul_left_cancel₀ d.ne'
  linarith only [r,m,u,congrArg (fun s : ℝ => (n:ℝ)*s) u]

#print axioms Limit.equalRows
def Near (μ : Vec I) (z : Count I) :=
  ∀ i, ⌊μ i⌋₊ ≤ z i ∧ z i ≤ ⌈μ i⌉₊

def Identical (xs : List (Vec I)) := ∀ x ∈ xs, x = common xs.sum

omit [Nonempty I] in
lemma inBox (a : Limit μ n L) {z : Count I} (hz : total z = n+1)
    (pz : 0 < L z) : Near μ z := by
  intro i
  have pair := a.near hz pz i
  have l : (⌊μ i⌋₊:ℝ) < z i + 1 :=
    (Nat.floor_le (a.full i).le).trans_lt pair.2
  have r : (z i:ℝ) < (⌈μ i⌉₊:ℝ) + 1 := pair.1.trans_le (by
    exact add_le_add_left (Nat.le_ceil _) _)
  constructor
  · apply Nat.le_of_lt_succ; exact_mod_cast l
  · apply Nat.le_of_lt_succ; exact_mod_cast r

lemma tiedActive (hn : 0 < n) (sz : xs.length=n+1) (laws : ∀ v ∈ xs, Law v)
    (hm : Full xs.sum)
    (ub : ∀ z, total z=n+1 → Near xs.sum z →
      mass xs z ≤ mass (List.replicate (n+1) (common xs.sum)) z) :
    Identical xs := by
  have sum := totalLaw laws
  rw [sz,Nat.cast_add,Nat.cast_one] at sum
  obtain ⟨L,a⟩ := build hm sum
  let q := common xs.sum
  have d : 0 < (n:ℝ)+1 := by positivity
  have lq : Law q := commonLaw _ ((d.trans_eq sum.symm).trans_le (denomGe _))
  have cmp : expectation unitC L xs 0 ≤ diag unitC q L (n+1) 0 := by
    rw [expand,sz,expandD]
    apply sum_le_sum
    intro z hz
    have tz := (memOut _ _).mp hz
    rcases (a.nn tz).eq_or_lt with e|p
    · simp [←e]
    exact mul_le_mul_of_nonneg_left (ub z tz (inBox a tz p)) p.le
  have opt : expectation unitC L xs 0 ≤ 1 := cmp.trans (by
    simpa [lq.2] using a.upper lq.good)
  have en := (a.lower rfl sz laws).trans cmp
  have nq := a.flat sum (scaleGood lq.good d)
    (by simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,lq.2,mul_one]) (by
      rw [detScale]; exact le_mul_of_one_le_right (by positivity) en)
  exact a.equalRows sz hn laws opt nq

#print axioms tiedActive

variable (p : I → Prop) [DecidablePred p]
def restrictVec {R : Type} (v : I → R) : Subtype p → R := fun i => v i.val
def zeroExt (z : Count (Subtype p)) : Count I := fun i => if h : p i then z ⟨i,h⟩ else 0

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma extAt (z : Count (Subtype p)) (i : Subtype p) : zeroExt p z i.val = z i := by
  simp [zeroExt,i.property]

omit [Fintype I] [Nonempty I] in
lemma extInc (z : Count (Subtype p)) (i : Subtype p) :
    zeroExt p (z+unitC i) = zeroExt p z + unitC i.val := by
  funext j
  by_cases h : p j
  · simp [zeroExt,h,unitC,Subtype.ext_iff]
  have ne : j ≠ i.val := fun e => h (e.symm ▸ i.property)
  simp [zeroExt,h,unitC,ne]

omit [Fintype I] [DecidableEq I] [Nonempty I] [DecidablePred p] in
lemma restrictSum (ys : List (Vec I)) :
    (ys.map (restrictVec p)).sum = restrictVec p ys.sum := by
  induction ys with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons];rfl


omit [DecidableEq I] [Nonempty I] in
lemma cutSum {R : Type} [AddCommMonoid R] (v : I → R)
    (off : ∀ i, ¬p i → v i = 0) :
    ∑ i : Subtype p, v i.val = ∑ i, v i := by
  have eq := Fintype.sum_subtype_add_sum_subtype p v
  rw [sum_eq_zero (s:=univ) (f:=fun i : {i // ¬p i} => v i.val)
    (fun i _ => off _ i.property),add_zero] at eq
  exact eq

omit [DecidableEq I] [Nonempty I] in
lemma extTotal (z : Count (Subtype p)) : total (zeroExt p z) = total z := by
  unfold total
  rw [←cutSum p (zeroExt p z) (fun i h => by simp [zeroExt,h])]
  simp only [extAt]

omit [DecidableEq I] [Nonempty I] [Fintype I] in
lemma extNear (off : ∀ i, ¬p i → μ i=0) {z : Count (Subtype p)}
    (hz : Near (restrictVec p μ) z) : Near μ (zeroExt p z) := by
  intro i
  by_cases hi : p i
  · simpa [zeroExt,hi,restrictVec] using hz ⟨i,hi⟩
  simp [zeroExt,hi,off _ hi]

omit [Nonempty I] in
lemma massCut (off : ∀ x ∈ xs, ∀ i, ¬p i → x i = 0) (z : Count (Subtype p)) :
    mass (xs.map (restrictVec p)) z = mass xs (zeroExt p z) := by
  have inj : Function.Injective (zeroExt p) := by
    intro u v e
    funext j
    rw [←extAt p u j,←extAt p v j,e]
  suffices e : ∀ y, expectation unitC (hit z) (xs.map (restrictVec p)) y =
      expectation unitC (hit (zeroExt p z)) xs (zeroExt p y) by
    have e0 : zeroExt p 0 = 0 := by
      funext i
      by_cases h : p i <;> simp [zeroExt,h]
    simpa only [mass,e0] using e 0
  induction xs with
  | nil => intro y; simp [expectation,hit,inj.eq_iff]
  | cons x xs ih =>
    intro y
    rw [List.map_cons,expectation,expectation,pull,pull]
    unfold D
    rw [← cutSum p (fun i => x i * expectation unitC (hit (zeroExt p z)) xs
       (zeroExt p y + unitC i)) (fun i hi => by rw [off x (by simp) i hi,zero_mul])]
    apply sum_congr rfl
    intro i _
    rw [ih (fun v hv => off v (List.mem_cons_of_mem _ hv)),extInc]
    rfl

omit [DecidableEq I] [Nonempty I] in
lemma restrictCommon (off : ∀ i, ¬p i → μ i=0) :
    common (restrictVec p μ) = restrictVec p (common μ) := by
  have d : denom (restrictVec p μ) = denom μ :=
    cutSum p (fun i => (countsUp μ i:ℝ)) (fun i h => by simp [countsUp,off i h])
  funext i
  unfold common
  rw [d]
  rfl

omit [DecidableEq I] [Nonempty I] in
lemma inactive (law : ∀ x ∈ xs, Law x) (i : I) (h : ¬0 < xs.sum i) :
    ∀ x ∈ xs, x i=0 := by
  intro x hx
  classical
  have he := (List.perm_cons_erase hx).sum_eq
  have ne : 0 ≤ (xs.erase x).sum := List.sum_nonneg fun v hv =>
    (law v (List.mem_of_mem_erase hv)).1
  rw [he,List.sum_cons,Pi.add_apply] at h
  exact le_antisymm ((le_add_of_nonneg_right (show 0 ≤ (xs.erase x).sum i from ne i)).trans (le_of_not_gt h)) ((law x hx).1 i)

omit [Nonempty I] in
theorem tied (hn : 0 < n) (sz : xs.length=n+1) (laws : ∀ v ∈ xs, Law v)
    (ub : ∀ z, total z=n+1 → Near xs.sum z →
      mass xs z ≤ mass (List.replicate (n+1) (common xs.sum)) z) :
    Identical xs := by
  classical
  let P := fun i => 0 < xs.sum i
  have live : Nonempty (Subtype P) := by
    by_contra emp
    have bad : ∀ i, xs.sum i ≤ 0 := fun i => le_of_not_gt (fun h => emp ⟨⟨i,h⟩⟩)
    have s := sum_nonpos (s:=univ) fun i _ => bad i
    rw [totalLaw laws,sz] at s
    exact (by positivity : (0:ℝ) < ↑(n+1:ℕ)).not_ge s
  let ys := xs.map (restrictVec P)
  have gone : ∀ i, ¬P i → xs.sum i = 0 := by
    have nn : 0 ≤ xs.sum := List.sum_nonneg fun v hv => (laws v hv).1
    exact fun i hi => (le_of_not_gt hi).antisymm (nn i)
  have lost : ∀ x ∈ xs, ∀ i, ¬P i → x i = 0 := fun x hx i hi => inactive laws i hi x hx
  have law : ∀ v ∈ ys, Law v := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact ⟨fun i => (laws x hx).1 _,(cutSum P x (lost x hx)).trans (laws x hx).2⟩
  have off : ∀ i, ¬P i → common xs.sum i = 0 := by
    intro i hi
    simp [common,countsUp,gone _ hi]
  have sy : ys.sum = restrictVec P xs.sum := restrictSum P _
  have cmp : ∀ z, total z=n+1 → Near ys.sum z →
      mass ys z ≤ mass (List.replicate (n+1) (common ys.sum)) z := by
    intro z hz h
    rw [sy] at h ⊢
    rw [restrictCommon P gone,← List.map_replicate]
    have id := massCut P (xs:=List.replicate (n+1) (common xs.sum))
      (by intro v hv;rw [(List.mem_replicate.mp hv).2];exact off) z
    unfold ys
    rw [id,massCut P lost]
    exact ub _ ((extTotal P z).trans hz) (extNear P gone h)
  have f : Full ys.sum := by rw [sy];exact fun i => i.property
  have tie := tiedActive hn (by simpa [ys] using sz) law f cmp
  intro x hx
  have eq := tie (restrictVec P x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [sy,restrictCommon P gone] at eq
  funext i
  by_cases h : P i
  · exact congrFun eq ⟨i,h⟩
  rw [off i h,lost x hx i h]

#print axioms tied

omit [Nonempty I] in
lemma hasNear (sz : xs.length=n+1) (laws : ∀ v ∈ xs, Law v) :
    ∃ z, total z=n+1 ∧ Near xs.sum z := by
  classical
  let P := fun i => 0 < xs.sum i
  have live : Nonempty (Subtype P) := by
    by_contra emp
    have bad : ∀ i, xs.sum i ≤ 0 := fun i => le_of_not_gt (fun h => emp ⟨⟨i,h⟩⟩)
    have s := sum_nonpos (s:=univ) fun i _ => bad i
    rw [totalLaw laws,sz] at s
    exact (by positivity : (0:ℝ) < ↑(n+1:ℕ)).not_ge s
  let ys := xs.map (restrictVec P)
  have gone : ∀ i, ¬P i → xs.sum i = 0 := by
    have nn : 0 ≤ xs.sum := List.sum_nonneg fun v hv => (laws v hv).1
    exact fun i hi => (le_of_not_gt hi).antisymm (nn i)
  have lost : ∀ x ∈ xs, ∀ i, ¬P i → x i = 0 := fun x hx i hi => inactive laws i hi x hx
  have law : ∀ v ∈ ys, Law v := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact ⟨fun i => (laws x hx).1 _,(cutSum P x (lost x hx)).trans (laws x hx).2⟩
  have sy : ys.sum = restrictVec P xs.sum := restrictSum P _
  have f : Full ys.sum := by rw [sy];exact fun i => i.property
  have tl := totalLaw law
  simp only [ys,List.length_map,sz,Nat.cast_add,Nat.cast_one] at tl
  obtain ⟨L,a⟩ := build (n:=n) f tl
  obtain ⟨w,hw,pw⟩ := a.attain (Classical.choice live)
  have tz : total (w+unitC (Classical.choice live))=n+1 := by rw [increment,hw]
  have near := inBox a tz pw
  rw [sy] at near
  exact ⟨_,(extTotal P _).trans tz,extNear P gone near⟩

#print axioms hasNear
open Rounding
open scoped Classical

/-- The integer formula for the peak of the rounded common law. -/
def ceilScore (μ : Vec I) (d : ℕ) := score (countsUp μ) (denom μ) d

omit [Nonempty I] [DecidableEq I] in
lemma denPositive (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Law x) : 0 < denom xs.sum := by
  apply lt_of_lt_of_le _ (denomGe _)
  rw [totalLaw law]
  exact_mod_cast (show 0 < xs.length by omega)

omit [Nonempty I] in
lemma nearMode (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Law x) {z : Count I}
    (sz : total z=xs.length) (near : Near xs.sum z) :
    mass (List.replicate xs.length (common xs.sum)) z = ceilScore xs.sum xs.length := by
  rw [repValue _ _ _ sz]
  apply (exact_mode xs.length (countsUp xs.sum) (denom xs.sum) z sz (denPositive len law)).2
  intro i
  obtain ⟨l,u⟩ := near i
  have p : ⌈xs.sum i⌉₊ ≤ z i + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one _).le.trans (by gcongr)
  unfold countsUp
  omega

def box (xs : List (Vec I)) : Finset (Count I) :=
  (outcomes I xs.length).filter (Near xs.sum)

omit [Nonempty I] in
lemma boxMem {z : Count I} : z ∈ box xs ↔ total z = xs.length ∧ Near xs.sum z := by
  simp only [box,mem_filter,memOut]

omit [Nonempty I] in
lemma hasBox (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Law x) : (box xs).Nonempty := by
  have sz : xs.length = xs.length-1+1 := by omega
  obtain ⟨z,t,b⟩ := hasNear sz law
  exact ⟨z,boxMem.mpr ⟨t.trans sz.symm,b⟩⟩

def boxPeak (xs : List (Vec I)) (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Law x) :=
  (box xs).sup' (hasBox len law) (mass xs)

/-- The original box comparison, including both directions of equality.
The maximum on the left is restricted to the floor/ceiling box. -/
theorem roundedMaximum (xs : List (Vec I)) (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Law x) :
    Law (common xs.sum) ∧
    peak (List.replicate xs.length (common xs.sum)) = ceilScore xs.sum xs.length ∧
    ceilScore xs.sum xs.length ≤ boxPeak xs len law ∧
    (boxPeak xs len law = ceilScore xs.sum xs.length ↔
        ∀ x ∈ xs, x = common xs.sum) := by
  have p := denPositive len law
  let r := common xs.sum
  let C := ceilScore xs.sum xs.length
  let M := boxPeak xs len law
  obtain ⟨z,hz,em⟩ := exists_mem_eq_sup' (hasBox len law) (mass xs)
  have md : ∀ y ∈ box xs, mass (List.replicate xs.length r) y = C :=
    fun y hy => nearMode len law (boxMem.mp hy).1 (boxMem.mp hy).2
  have hi : peak (List.replicate xs.length r) = C := by
    apply (peakBound (countsUp xs.sum) _ p).antisymm
    change C ≤ peak (List.replicate xs.length r)
    rw [repPeak,←md z hz]
    exact le_sup' _ ((memOut _ _).mpr (boxMem.mp hz).1)
  have iff1 : M ≤ C → Identical xs := by
    intro h
    have sz : xs.length = xs.length-1+1 := by omega
    apply tied (by omega : 0 < xs.length-1) sz law
    intro y ty ny
    have hy := (boxMem (xs:=xs)).mpr ⟨ty.trans sz.symm,ny⟩
    rw [←sz]
    exact ((le_sup' (mass xs) hy).trans h).trans_eq (md y hy).symm
  have iff2 : Identical xs → M = C := by
    intro e
    have he : xs = List.replicate xs.length r := List.eq_replicate_iff.mpr ⟨rfl,e⟩
    exact em.trans ((congrArg (fun ys => mass ys z) he).trans (md z hz))
  exact ⟨commonLaw _ p,hi,le_of_not_gt (fun h => h.ne (iff2 (iff1 h.le))),
    fun h => iff1 h.le,iff2⟩

lemma boxLe (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Law x) :
    boxPeak xs len law ≤ peak xs := by
  apply (sup'_le_iff _ _).mpr
  intro z hz
  exact le_sup' (mass xs) ((memOut _ _).mpr (boxMem.mp hz).1)

/-- Any tuple other than the normalized ceiling law strictly improves
in min-entropy when replaced by that specific common law. -/
theorem strictRounding (xs : List (Vec I)) (len : 2 ≤ xs.length)
    (law : ∀ x ∈ xs, Law x) (diff : ¬ ∀ x ∈ xs, x = common xs.sum) :
    minBits xs < minBits (List.replicate xs.length (common xs.sum)) := by
  obtain ⟨lr,eq,le,iff1⟩ := roundedMaximum xs len law
  have st := le.lt_of_ne (fun e => diff (iff1.mp e.symm))
  have lt := (eq.trans_lt st).trans_le (boxLe len law)
  exact div_lt_div_of_pos_right
    (neg_lt_neg (Real.log_lt_log (peakPos (repLaw xs.length lr)) lt))
    (Real.log_pos (by norm_num : (1:ℝ)<2))

/-- In particular no genuinely heterogeneous list can tie the best
common law, even if some symbols have probability zero. -/
theorem noHeterogeneousTie (xs : List (Vec I)) (len : 2 ≤ xs.length)
    (law : ∀ x ∈ xs, Law x) (diff : ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y) :
    ∃ r : Vec I, Law r ∧ minBits xs < minBits (List.replicate xs.length r) := by
  refine ⟨_,(roundedMaximum xs len law).1,strictRounding xs len law ?_⟩
  intro same
  obtain ⟨x,hx,y,hy,ne⟩ := diff
  exact ne ((same x hx).trans (same y hy).symm)

theorem allMaximizers (xs : List (Vec I)) (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Law x) :
    (∀ ys : List (Vec I), ys.length = xs.length → (∀ y ∈ ys, Law y) →
        peak xs ≤ peak ys) ↔
    ∃ r : Vec I, best xs.length r ∧ xs = List.replicate xs.length r := by
  constructor
  · intro opt
    obtain ⟨lr,eq,le,iff1⟩ := roundedMaximum xs len law
    have e := opt _ (List.length_replicate ..) (repLaw xs.length lr)
    have tie := iff1.mp ((boxLe len law).trans (e.trans_eq eq) |>.antisymm le)
    have he := List.eq_replicate_iff.mpr ⟨rfl,tie⟩
    refine ⟨_,⟨lr,?_⟩,he⟩
    intro s ls
    exact (congrArg peak he).symm.trans_le (opt _ (List.length_replicate ..) (repLaw xs.length ls))
  rintro ⟨r,hr,he⟩ ys sz laws
  exact (congrArg peak he).trans_le (bestGlobal hr ys sz laws)

#print axioms roundedMaximum
#print axioms strictRounding
#print axioms noHeterogeneousTie
#print axioms allMaximizers
end Direct
end


noncomputable section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Direct
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The comparison law for a finite order can be chosen from the expected counts
alone. The same law satisfies the supporting inequality for every decomposition
of those counts into independent probability rows. -/
theorem supportingSameMean {μ : Vec I} {n : ℕ} {α : ℝ} (ha : 1 < α)
    (hm : Full μ) (sum : ∑ i, μ i = (n:ℝ)+1) :
    ∃ r : Vec I, Law r ∧ Full r ∧
      ∀ xs : List (Vec I), xs.sum = μ → xs.length = n+1 →
        (∀ x ∈ xs, Law x) → 0 ≤ supportValue α xs r := by
  have pβ := sub_pos.mpr ha
  obtain ⟨t, pt, c, pc, a⟩ := center hm sum (ker (α-1)) (kerRegular pβ)
  obtain ⟨r, lr, pr, k, pk, weights⟩ := normalizedWeights pt pβ (n+1)
  refine ⟨r, lr, pr, ?_⟩
  intro xs hx hn laws
  let g := tilt t c (ker (α-1))
  let M := mass (List.replicate (n+1) r)
  let T := outcomes I (n+1)
  have lower : 1 ≤ expectation unitC g xs 0 :=
    coefficient a.reg (fun x hx => (laws x hx).good) (a.low xs hx hn laws)
  have upper : diag unitC r g (n+1) 0 ≤ 1 := by
    simpa [lr.2] using a.upper hm lr.good
  have inequality := sub_nonneg.mpr (upper.trans lower)
  rw [expandD, expand, hn, ← sum_sub_distrib] at inequality
  unfold supportValue
  rw [hn]
  have eq : ∀ z ∈ T, M z ^ (α-1) * (mass xs z - M z) =
      (k/c) * (g z * mass xs z - g z * M z) := by
    intro z hz
    rw [show M z ^ (α-1) = k*(mono t z * ker (α-1) z) from weights z hz]
    dsimp [g, tilt]
    field_simp
  change 0 ≤ ∑ z ∈ T, M z ^ (α-1) * (mass xs z - M z)
  rw [sum_congr rfl eq, ← mul_sum]
  exact mul_nonneg (div_nonneg pk.le pc.le) inequality

#print axioms supportingSameMean

omit [Nonempty I] in
/-- At a supporting multinomial law, equality of the finite-order entropies
is equivalent to equality of every input row with the comparison law. -/
lemma compareFromSupport {α : ℝ} (ha : 1 < α) {xs : List (Vec I)} {r : Vec I}
    (laws : ∀ x ∈ xs, Law x) (lr : Law r) (supp : 0 ≤ supportValue α xs r) :
    renyiBits α xs ≤ renyiBits α (List.replicate xs.length r) ∧
    (renyiBits α xs = renyiBits α (List.replicate xs.length r) ↔
      ∀ x ∈ xs, x = r) := by
  classical
  by_cases rows : ∀ x ∈ xs, x = r
  · have eqx := List.eq_replicate_iff.mpr ⟨rfl, rows⟩
    have he : renyiBits α xs = renyiBits α (List.replicate xs.length r) :=
      congrArg (renyiBits α) eqx
    exact ⟨he.le, fun _ => rows, fun _ => he⟩
  let M := mass (List.replicate xs.length r)
  let T := outcomes I xs.length
  have diff : ∃ z ∈ T, mass xs z ≠ M z := by
    by_contra! eq
    exact rows (identify laws lr (fun z hz => (eq z hz).symm))
  have gap : (∑ z ∈ T, (M z ^ α + α * (M z ^ (α-1) * (mass xs z-M z)))) <
      ∑ z ∈ T, (mass xs z)^α := by
    apply sum_lt_sum
    · intro z hz
      by_cases e : mass xs z = M z
      · simp [e]
      exact (tangent0 ha (nonnegMass laws z) (nonnegMass (repLaw xs.length lr) z) e).le
    · obtain ⟨z,hz,ne⟩ := diff
      exact ⟨z,hz,tangent0 ha (nonnegMass laws z)
        (nonnegMass (repLaw xs.length lr) z) ne⟩
  rw [sum_add_distrib,← mul_sum] at gap
  have powers : powerSum α (List.replicate xs.length r) < powerSum α xs := by
    unfold powerSum
    rw [List.length_replicate]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by linarith) supp)) gap
  have ent : renyiBits α xs < renyiBits α (List.replicate xs.length r) :=
    div_lt_div_of_pos_right
      (neg_lt_neg (Real.log_lt_log (powerPos (repLaw xs.length lr) α) powers))
      (mul_pos (sub_pos.mpr ha) (Real.log_pos (by norm_num : (1:ℝ)<2)))
  exact ⟨ent.le, fun he => (ent.ne he).elim, fun hr => (rows hr).elim⟩

/-- Theorem 6 for the active alphabet, with one law for all tuples of a fixed
mean and order, including the supporting inequality and the equality criterion. -/
theorem finiteSameMean {μ : Vec I} {n : ℕ} {α : ℝ} (ha : 1 < α)
    (hm : Full μ) (sum : ∑ i, μ i = (n:ℝ)+1) :
    ∃ r : Vec I, Law r ∧ Full r ∧
      ∀ xs : List (Vec I), xs.sum = μ → xs.length = n+1 →
        (∀ x ∈ xs, Law x) → 0 ≤ supportValue α xs r ∧
        renyiBits α xs ≤ renyiBits α (List.replicate (n+1) r) ∧
        (renyiBits α xs = renyiBits α (List.replicate (n+1) r) ↔
          ∀ x ∈ xs, x = r) := by
  obtain ⟨r,lr,pr,support⟩ := supportingSameMean ha hm sum
  refine ⟨r,lr,pr,?_⟩
  intro xs hx hn laws
  have sp := support xs hx hn laws
  exact ⟨sp, by simpa only [hn] using compareFromSupport ha laws lr sp⟩

#print axioms finiteSameMean

omit [Nonempty I] in
lemma supportZeroExtension (p : I → Prop) [DecidablePred p]
    {α : ℝ} {xs : List (Vec I)} {q : Vec I} (ha : 1 < α)
    (off : ∀ x ∈ xs, ∀ i, ¬p i → x i = 0)
    (qoff : ∀ i, ¬p i → q i = 0) :
    supportValue α (xs.map (restrictVec p)) (restrictVec p q) =
      supportValue α xs q := by
  classical
  let U := outcomes (Subtype p) xs.length
  let W := outcomes I xs.length
  let M := mass (List.replicate xs.length q)
  let L := fun z => M z ^ (α-1) * (mass xs z - M z)
  have sub : U.image (zeroExt p) ⊆ W := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (memOut _ _).mpr ((extTotal p v).trans ((memOut _ _).mp hv))
  have inj : Function.Injective (zeroExt p) := by
    intro u v eq
    funext i
    rw [← extAt p u i, ← extAt p v i, eq]
  have outside : ∀ z ∈ W, z ∉ U.image (zeroExt p) → L z = 0 := by
    intro z hz no
    have dif : ∃ i, ¬p i ∧ z i ≠ 0 := by
      by_contra! all
      apply no
      have eq : zeroExt p (restrictVec p z) = z := by
        funext i
        by_cases hi : p i
        · simp [zeroExt,restrictVec,hi]
        · simp [zeroExt,hi,all i hi]
      apply mem_image.mpr
      refine ⟨restrictVec p z, (memOut _ _).mpr ?_, eq⟩
      rw [← extTotal p (restrictVec p z), eq]
      exact (memOut _ _).mp hz
    obtain ⟨i,hi,nz⟩ := dif
    have mz : M z = 0 := by
      unfold M
      rw [iidMass q xs.length z ((memOut _ _).mp hz)]
      have mon : mono q z = 0 := prod_eq_zero (mem_univ i) (by
        rw [qoff i hi, zero_pow nz])
      rw [mon,mul_zero,zero_div]
    simp only [L,mz,Real.zero_rpow (sub_pos.mpr ha).ne',zero_mul]
  have restrictMass : ∀ z, mass (List.replicate xs.length (restrictVec p q)) z =
      M (zeroExt p z) := by
    intro z
    have off' : ∀ x ∈ List.replicate xs.length q, ∀ i, ¬p i → x i = 0 := by
      intro x hx
      rw [(List.mem_replicate.mp hx).2]
      exact qoff
    simpa only [M,List.map_replicate] using massCut p off' z
  unfold supportValue
  simp only [List.length_map]
  change (∑ z ∈ U, mass (List.replicate xs.length (restrictVec p q)) z ^ (α-1) *
      (mass (xs.map (restrictVec p)) z - mass (List.replicate xs.length (restrictVec p q)) z))
      = ∑ z ∈ W, L z
  simp only [restrictMass,massCut p off]
  change (∑ z ∈ U, L (zeroExt p z)) = _
  rw [← sum_image (fun x _ y _ e => inj e)]
  exact sum_subset sub (fun z hz no => outside z hz no)

omit [Nonempty I] in
/-- Fixed expected counts may include unused symbols. The common comparison
law can be chosen on their complement and extended by zero. -/
theorem finiteSameMeanWithZeros {μ : Vec I} {n : ℕ} {α : ℝ} (ha : 1 < α)
    (hm : 0 ≤ μ) (sum : ∑ i, μ i = (n:ℝ)+1) :
    ∃ r : Vec I, Law r ∧ (∀ i, μ i = 0 → r i = 0) ∧
      ∀ xs : List (Vec I), xs.sum = μ → xs.length = n+1 →
        (∀ x ∈ xs, Law x) → 0 ≤ supportValue α xs r ∧
        renyiBits α xs ≤ renyiBits α (List.replicate (n+1) r) ∧
        (renyiBits α xs = renyiBits α (List.replicate (n+1) r) ↔
          ∀ x ∈ xs, x = r) := by
  classical
  let P := fun i => 0 < μ i
  have gone : ∀ i, ¬P i → μ i = 0 := fun i hi => (le_of_not_gt hi).antisymm (hm i)
  have live : Nonempty (Subtype P) := by
    by_contra empty
    have bad : ∀ i, μ i ≤ 0 := fun i => le_of_not_gt (fun h => empty ⟨⟨i,h⟩⟩)
    have zero := sum_nonpos (s:=univ) fun i _ => bad i
    rw [sum] at zero
    exact (by positivity : (0:ℝ)<(n:ℝ)+1).not_ge zero
  have full : Full (restrictVec P μ) := fun i => i.property
  have tot : ∑ i, restrictVec P μ i = (n:ℝ)+1 := (cutSum P μ gone).trans sum
  obtain ⟨r,lr,_,w⟩ := supportingSameMean ha full tot
  let q : Vec I := fun i => if h : P i then r ⟨i,h⟩ else 0
  have off : ∀ i, ¬P i → q i = 0 := fun i hi => by simp [q,hi]
  have on : restrictVec P q = r := funext fun i => by simp [restrictVec,q,i.property]
  have lq : Law q := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h : P i
      · simpa [q,h] using lr.1 ⟨i,h⟩
      · simp [off i h]
    · exact (cutSum P q off).symm.trans ((congrArg (fun v => ∑ i, v i) on).trans lr.2)
  refine ⟨q,lq,fun i hi => off i (by simp [P,hi]),?_⟩
  intro xs hx hn laws
  have lost : ∀ x ∈ xs, ∀ i, ¬P i → x i = 0 := by
    intro x hx' i hi
    apply inactive laws i _ x hx'
    rwa [hx]
  have laws' : ∀ v ∈ xs.map (restrictVec P), Law v := by
    intro v hv
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hv
    exact ⟨fun i => (laws x m).1 _, (cutSum P x (lost x m)).trans (laws x m).2⟩
  have ok := w (xs.map (restrictVec P)) ((restrictSum P xs).trans (congrArg (restrictVec P) hx))
    (by simpa only [List.length_map] using hn) laws'
  rw [← on, supportZeroExtension P ha lost off] at ok
  exact ⟨ok, by simpa only [hn] using compareFromSupport ha laws lq ok⟩

#print axioms finiteSameMeanWithZeros

end Direct
end


/-!
# Four independent draws on five symbols

The fixed rational law crosses uniformity at a unique order above 13.
The two integer sign tests do not rely on floating-point or external data.
The upper bound on the infimum of all losing orders allows distinct laws.
The separate namespace Cell proves the subdivision rules. It takes the exact
endpoint inequalities as hypotheses and does not assert a concrete tree.
-/
namespace FourFive
noncomputable section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def S : ℕ := 10^40
def depth : ℕ := 100
def D : ℕ := 2^depth
def nLo : ℕ := 1079138806225652590418439004118
def nHi : ℕ := 1079138806225652590418439004119
def X : ℕ := 1776637226159714414
def Y : ℕ := 1000000000000000000

def baseNum (x y j : ℕ) := 625 * x^j * y^(4-j)
def baseDen (x y f : ℕ) := f * (x+4*y)^4

/-- With e = 0 or e = 1, enclose S times (x/y)^(n/D).
Each binary digit contributes at most one multiplication before taking
a square root. The integer division and square root both round down. -/
def bound (e x y : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => S
  | l+1, n =>
    let b := 2*n / D
    let w := bound e x y l (2*n % D)
    Nat.sqrt (w * S * x^b / y^b) + e


/-- Rows are (heavy count, factorial product, multiplicity). -/
abbrev Row := ℕ × ℕ × ℕ
def types : List Row :=
  [(0,24,4), (0,6,12), (0,4,6), (0,2,12), (0,1,1),
   (1,6,4), (1,2,12), (1,1,4), (2,4,4), (2,2,6),
   (3,6,4), (4,24,1)]

def approx (n e x y : ℕ) (rows : List Row) : ℕ :=
  (rows.map fun r => r.2.2 *
    (bound e (baseNum x y r.1) (baseDen x y r.2.1) depth n)^16).sum

theorem checkUpper : approx nHi 1 X Y types < approx nHi 0 1 1 types := by
  decide +kernel
theorem checkLower : approx nLo 1 1 1 types < approx nLo 0 X Y types := by
  decide +kernel
#print axioms checkUpper
#print axioms checkLower


def valAt (x y n : ℕ) : ℝ :=
  (S:ℝ) * ((x:ℝ)/y)^((n:ℝ)/D)

lemma stepEq {x y : ℕ} (hx : 0 < x) (n : ℕ) (hy : 0 < y) :
    valAt x y n ^ 2 =
      valAt x y (2*n % D) * S * (x:ℝ)^(2*n/D) / (y:ℝ)^(2*n/D) := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by decide +kernel)
  have xp : 0 < (x:ℝ)/y := by positivity
  have h : (D:ℝ)*↑(2*n/D) + ↑(2*n%D) = 2*(n:ℝ) := by
    exact_mod_cast Nat.div_add_mod (2*n) D
  have id : (n:ℝ)/D * ↑(2:ℕ) = ↑(2*n/D) + (↑(2*n%D) : ℝ)/D := by
    field_simp
    push_cast
    nlinarith
  unfold valAt
  rw [mul_pow, ← Real.rpow_mul_natCast xp.le, id, Real.rpow_add xp,
    Real.rpow_natCast, div_pow]
  ring

lemma bounds {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (l n : ℕ)
    (stop : 2^l * n % D = 0) (hn : n < D) :
    (bound 0 x y l n:ℝ) ≤ valAt x y n ∧
    valAt x y n ≤ (bound 1 x y l n:ℝ) := by
  have dp : 0 < D := by decide +kernel
  induction l generalizing n with
  | zero =>
    simp only [pow_zero,one_mul,Nat.mod_eq_of_lt hn] at stop
    subst n
    simp [bound,valAt]
  | succ l ih =>
    have ht : 2^l * (2*n%D) % D = 0 := by
      rw [Nat.mul_mod_mod,← mul_assoc, ← pow_succ]
      exact stop
    obtain ⟨hl,hu⟩ := ih _ ht (Nat.mod_lt _ dp)
    let b := 2*n / D
    let r := 2*n % D
    let p := bound 0 x y l r
    let q := bound 1 x y l r
    let L := Nat.sqrt (p * S * x^b / y^b)
    let U := Nat.sqrt (q * S * x^b / y^b) + 1
    have yp : 0 < y^b := by positivity
    have yp' : (0:ℝ) < (y:ℝ)^b := by positivity
    have v : 0 ≤ valAt x y n := by unfold valAt; positivity
    have ln : L^2 * y^b ≤ p*S*x^b :=
      (Nat.le_div_iff_mul_le yp).mp (Nat.sqrt_le' _)
    have un : q*S*x^b < U^2 * y^b :=
      (Nat.div_lt_iff_lt_mul yp).mp (Nat.lt_succ_sqrt' _)
    have lo : (L:ℝ)^2 * (y:ℝ)^b ≤ (p:ℝ)*S*(x:ℝ)^b := by exact_mod_cast ln
    have up : (q:ℝ)*S*(x:ℝ)^b < (U:ℝ)^2 * (y:ℝ)^b := by exact_mod_cast un
    change (↑(L+0) : ℝ) ≤ valAt x y n ∧ valAt x y n ≤ (U:ℝ)
    rw [add_zero, ← sq_le_sq₀ (by positivity) v, ← sq_le_sq₀ v (by positivity),
      stepEq hx n hy]
    constructor
    · apply (le_div_iff₀ yp').mpr
      exact lo.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity))
    · apply (div_le_iff₀ yp').mpr
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)) up.le

def order (n : ℕ) : ℝ := ((n:ℝ)/D)*↑(16:ℕ)
def base (x y : ℕ) (r : Row) : ℝ :=
  (baseNum x y r.1:ℝ) / baseDen x y r.2.1
def score (x y : ℕ) (a : ℝ) (rows : List Row := types) : ℝ :=
  (rows.map fun r => (r.2.2:ℝ) * base x y r ^ a).sum

lemma scaleEq (x y n : ℕ) (r : Row) :
    (S:ℝ)^16 * ((r.2.2:ℝ) * base x y r ^ order n) =
      (r.2.2:ℝ) * valAt (baseNum x y r.1) (baseDen x y r.2.1) n ^ 16 := by
  have bp : 0 ≤ base x y r := by unfold base; positivity
  rw [order, Real.rpow_mul_natCast bp]
  unfold base valAt
  rw [mul_pow]
  ring

lemma scoreBounds {x y n : ℕ} (hx : 0 < x) (hy : 0 < y) (hn : n < D) :
    (approx n 0 x y types:ℝ) ≤ (S:ℝ)^16 * score x y (order n) ∧
    (S:ℝ)^16 * score x y (order n) ≤ (approx n 1 x y types:ℝ) := by
  have h : ∀ r ∈ types, 0 < r.2.1 := by decide +kernel
  have comp (r : Row) (hr : r ∈ types) :=
    bounds (x:=baseNum x y r.1) (y:=baseDen x y r.2.1)
      (by unfold baseNum; positivity)
      (by have := h r hr; unfold baseDen; positivity)
      depth n (Nat.mul_mod_right D n) hn
  unfold approx score
  rw [← List.sum_map_mul_left]
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_pow]
  constructor
  · apply List.sum_le_sum
    intro r hr
    rw [scaleEq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (comp r hr).1 _) (by positivity)
  · apply List.sum_le_sum
    intro r hr
    rw [scaleEq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold valAt; positivity) (comp r hr).2 _) (by positivity)
#print axioms scoreBounds

def rho : ℝ := 499/500
lemma rhoPos : 0 < rho := by norm_num [rho]
lemma rhoSmall : rho < 1 := by norm_num [rho]

lemma uniformScore (a : ℝ) :
    score 1 1 a =
      5 + 30 * (1/2:ℝ)^a + 10 * (1/4:ℝ)^a + 20 * (1/6:ℝ)^a + 5 * (1/24:ℝ)^a := by
  norm_num [score,types,base,baseNum,baseDen]
  ring

lemma termSlope {a d x : ℝ} (ha : 13 ≤ a) (hd : 0 < d)
    (hx : 0 < x) (hx1 : x ≤ 1) (k : ℕ)
    (hk : rho^k ≤ x) (gap : (k:ℝ) * x^13 ≤ 1/16) :
    rho^d * x^a - (1-rho^d)/16 ≤ x^(a+d) := by
  have h : 0 < 1 - rho^d := sub_pos.mpr (Real.rpow_lt_one rhoPos.le rhoSmall hd)
  have step : 1 - (k:ℝ)*(1 - rho^d) ≤ x^d := by
    calc
      _ ≤ (rho^d)^k := by
        have b := one_add_mul_le_pow (a:=rho^d-1)
          (by linarith [Real.rpow_pos_of_pos rhoPos d]) k
        rw [add_sub_cancel] at b
        linarith
      _ = (rho^k)^d := by
        rw [← Real.rpow_mul_natCast rhoPos.le, mul_comm d,
            Real.rpow_natCast_mul rhoPos.le]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg rhoPos.le _) hk hd.le
  have budget : (k:ℝ)*x^a ≤ 1/16 := by
    apply le_trans _ gap
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb := Real.rpow_le_rpow_of_exponent_ge hx hx1
      (show ((13:ℕ):ℝ) ≤ a by simpa using ha)
    rwa [Real.rpow_natCast] at hb
  have xp := Real.rpow_pos_of_pos hx a
  rw [Real.rpow_add hx]
  linarith only [mul_le_mul_of_nonneg_left step xp.le,
    mul_le_mul_of_nonneg_right budget h.le,mul_pos xp h]

lemma half : rho^500 ≤ (1/2:ℝ) := by
  unfold rho
  rw [div_pow,div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show (499:ℕ)^500 * 2 ≤ 1 * 500^500 by decide +kernel)

lemma uniformSlope {a d : ℝ} (ha : 13 ≤ a) (hd : 0 < d) :
    rho^d * score 1 1 a < score 1 1 (a+d) := by
  have r : rho^2500 ≤ (1/24:ℝ) := by
    calc
      _ = (rho^500)^5 := pow_mul rho 500 5
      _ ≤ (1/2:ℝ)^5 := pow_le_pow_left₀ (pow_nonneg rhoPos.le _) half _
      _ ≤ _ := by norm_num
  rw [uniformScore, uniformScore]
  linarith only [termSlope ha hd (by norm_num) (by norm_num) 500 half (by norm_num),
    termSlope (x:=(1/4:ℝ)) ha hd (by norm_num) (by norm_num) 2500
      (r.trans (by norm_num)) (by norm_num),
    termSlope (x:=(1/6:ℝ)) ha hd (by norm_num) (by norm_num) 2500
      (r.trans (by norm_num)) (by norm_num),
    termSlope ha hd (by norm_num) (by norm_num) 2500 r (by norm_num),
    Real.rpow_lt_one rhoPos.le rhoSmall hd]

lemma peakBound (r : Row) (hr : r ∈ types) : 0 < base X Y r ∧ base X Y r ≤ rho := by
  have ok : ∀ t ∈ types, 0 < baseNum X Y t.1 ∧ 0 < baseDen X Y t.2.1 ∧
      500 * baseNum X Y t.1 ≤ 499 * baseDen X Y t.2.1 := by decide +kernel
  obtain ⟨p,q,c⟩ := ok r hr
  unfold base rho
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (500:ℝ)]
  exact_mod_cast c

lemma biasedSlope (a : ℝ) {d : ℝ} (hd : 0 < d) :
    score X Y (a+d) ≤ rho^d * score X Y a := by
  unfold score
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro r hr
  obtain ⟨p,q⟩ := peakBound r hr
  rw [Real.rpow_add p, ← mul_assoc, mul_comm (rho^d)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow p.le q hd.le) (by positivity)

lemma persists {a b : ℝ} (ha : 13 ≤ a) (hab : a < b)
    (he : score X Y a ≤ score 1 1 a) : score X Y b < score 1 1 b := by
  have hd := sub_pos.mpr hab
  have hh := (biasedSlope a hd).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos rhoPos _).le) (uniformSlope ha hd))
  rwa [add_sub_cancel] at hh
#print axioms persists


lemma continuousScore (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    Continuous (fun a : ℝ => score x y a) := by
  suffices aux : ∀ rows : List Row, (∀ r ∈ rows, 0 < r.2.1) →
      Continuous (fun a : ℝ => score x y a rows) from aux types (by decide +kernel)
  intro rows h
  induction rows with
  | nil => simpa only [score,List.map_nil,List.sum_nil] using
      (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have hp : 0 < base x y r := by unfold base baseNum baseDen; positivity
    have hc := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [score,List.map_cons,List.sum_cons] at hc ⊢
    exact (continuous_const.mul (Real.continuous_const_rpow hp.ne')).add hc

theorem scoreCrossing
    (lower : score 1 1 (order nLo) < score X Y (order nLo))
    (upper : score X Y (order nHi) < score 1 1 (order nHi)) :
    ∃ c : ℝ, order nLo < c ∧ c < order nHi ∧ score X Y c = score 1 1 c ∧
      (∀ a : ℝ, 13 ≤ a → a < c → score 1 1 a < score X Y a) ∧
      (∀ a : ℝ, c < a → score X Y a < score 1 1 a) := by
  let F := fun a : ℝ => score X Y a - score 1 1 a
  have hc : Continuous F := (continuousScore X Y (by decide +kernel) (by decide +kernel)).sub
    (continuousScore 1 1 (by decide) (by decide))
  have small : 13 ≤ order nLo := by norm_num [order,D,depth,nLo]
  have ol : order nLo < order nHi := by norm_num [order,D,depth,nLo,nHi]
  have signs : (0:ℝ) ∈ Set.Icc (F (order nHi)) (F (order nLo)) :=
    ⟨sub_nonpos.mpr upper.le, sub_nonneg.mpr lower.le⟩
  obtain ⟨c,⟨l,r⟩,e⟩ := intermediate_value_Icc' ol.le hc.continuousOn signs
  have eq : score X Y c = score 1 1 c := sub_eq_zero.mp e
  have hl : order nLo < c := l.lt_of_ne (by intro he; subst c; exact lower.ne eq.symm)
  have hr : c < order nHi := r.lt_of_ne (by intro he; subst c; exact upper.ne eq)
  refine ⟨c,hl,hr,eq,?_,fun a ha => persists (small.trans l) ha eq.le⟩
  intro a ha hac
  exact lt_of_not_ge fun h => (persists ha hac h).ne eq
#print axioms scoreCrossing

lemma scaledCompare {n x y v w : ℕ} (hn : n < D)
    (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) (hw : 0 < w)
    (test : approx n 1 x y types < approx n 0 v w types) :
    score x y (order n) < score v w (order n) := by
  have bound1 := (scoreBounds hx hy hn).2
  have bound2 := (scoreBounds hv hw hn).1
  have gap : (approx n 1 x y types:ℝ) < approx n 0 v w types := by exact_mod_cast test
  exact lt_of_mul_lt_mul_left (bound1.trans_lt (gap.trans_le bound2)) (by positivity)

theorem certificate :
    ∃ c : ℝ, order nLo < c ∧ c < order nHi ∧ score X Y c = score 1 1 c ∧
      (∀ a : ℝ, 13 ≤ a → a < c → score 1 1 a < score X Y a) ∧
      (∀ a : ℝ, c < a → score X Y a < score 1 1 a) :=
  scoreCrossing
    (scaledCompare (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) checkLower)
    (scaledCompare (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) checkUpper)
#print axioms certificate

/-- Enumerate weak compositions with no duplicate and no omitted outcome. -/
def prepend {n : ℕ} (j : ℕ) (z : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons j z

def counts : (n h : ℕ) → List (Fin n → ℕ)
  | 0, h => if h = 0 then [fun _ => 0] else []
  | n+1, h => (List.range (h+1)).flatMap fun j =>
      (counts n (h-j)).map (prepend j)

lemma countsMem {n h : ℕ} (z : Fin n → ℕ) :
    z ∈ counts n h ↔ ∑ i, z i = h := by
  induction n generalizing h with
  | zero =>
    have f : z = fun _ => 0 := funext (fun i => Fin.elim0 i)
    by_cases hh : h = 0
    · simp [counts,hh,f]
    · simp [counts,hh,Ne.symm hh]
  | succ n ih =>
    rw [counts, List.mem_flatMap, Fin.sum_univ_succ]
    constructor
    · rintro ⟨j,hj,hm⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      have eq := (ih w).mp hw
      simp only [prepend, Fin.cons_succ,Fin.cons_zero, eq]
      exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
    · intro hz
      refine ⟨z 0, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
      refine ⟨fun i => z i.succ, (ih _).mpr (by omega), ?_⟩
      exact Fin.cons_self_tail z

lemma countsNodup (n h : ℕ) : (counts n h).Nodup := by
  induction n generalizing h with
  | zero =>
    by_cases hh : h = 0 <;> simp [counts,hh]
  | succ n ih =>
    rw [counts, List.nodup_flatMap]
    constructor
    · intro j _
      apply (ih (h-j)).map
      intro z w eq
      funext i
      simpa [prepend] using congrFun eq i.succ
    · apply List.nodup_range.pairwise_of_forall_ne
      intro i _ j _ ne
      apply List.disjoint_left.mpr
      intro z hi hj
      obtain ⟨u,_,hu⟩ := List.mem_map.mp hi
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hj
      apply ne
      simpa [prepend] using congrFun (hu.trans hv.symm) 0

def denom (z : Fin 5 → ℕ) : ℕ :=
  (z 0).factorial * ((z 1).factorial * ((z 2).factorial *
    ((z 3).factorial * (z 4).factorial)))

def key (z : Fin 5 → ℕ) : ℕ × ℕ := (z 0,denom z)
def keys : List (ℕ × ℕ) := [
    (0,24),(0,6),(0,4),(0,6),(0,24),(0,6),(0,2),(0,2),(0,6),(0,4),
    (0,2),(0,4),(0,6),(0,6),(0,24),(0,6),(0,2),(0,2),(0,6),(0,2),
    (0,1),(0,2),(0,2),(0,2),(0,6),(0,4),(0,2),(0,4),(0,2),(0,2),
    (0,4),(0,6),(0,6),(0,6),(0,24),(1,6),(1,2),(1,2),(1,6),(1,2),
    (1,1),(1,2),(1,2),(1,2),(1,6),(1,2),(1,1),(1,2),(1,1),(1,1),
    (1,2),(1,2),(1,2),(1,2),(1,6),(2,4),(2,2),(2,4),(2,2),(2,2),
    (2,4),(2,2),(2,2),(2,2),(2,4),(3,6),(3,6),(3,6),(3,6),(4,24)]

lemma keysCheck : (counts 5 4).map key = keys := by decide +kernel

lemma histogram (f : ℕ → ℕ → ℝ) :
    ((counts 5 4).map (fun z => f (z 0) (denom z))).sum =
      (types.map fun r => (r.2.2:ℝ)*f r.1 r.2.1).sum := by
  let g : ℕ × ℕ → ℝ := fun t => f t.1 t.2
  have e : (counts 5 4).map (fun z => f (z 0) (denom z)) =
      keys.map g := by rw [← keysCheck, List.map_map]; rfl
  rw [e]
  norm_num only [keys,types,g,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.cast_ofNat,Nat.cast_one]
  ring

#print axioms histogram

/- Interface to the paper's actual unordered count experiment. -/
def input (x y : ℕ) : Direct.Vec (Fin 5) :=
  Fin.cons ((x:ℝ)/(x+4*(y:ℝ))) (fun _ => (y:ℝ)/(x+4*(y:ℝ)))

def draws (x y : ℕ) := List.replicate 4 (input x y)

lemma inputLaw {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : Direct.Law (input x y) := by
  have pos : (0:ℝ) < (x:ℝ)+4*(y:ℝ) := by positivity
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simp only [input, Fin.cons_zero]; positivity
    | succ i => simp only [input, Fin.cons_succ]; positivity
  · rw [Fin.sum_univ_succ]
    simp only [input, Fin.cons_zero, Fin.cons_succ,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp

lemma uniformInput : input 1 1 = (fun _ => (1/5:ℝ)) := by
  funext i
  cases i using Fin.cases with
  | zero => norm_num [input]
  | succ i => norm_num [input]

lemma exactMass {x y : ℕ} (z : Fin 5 → ℕ) (hz : Direct.total z = 4) :
    Direct.mass (draws x y) z =
      (24/625:ℝ) * base x y (z 0,denom z,1) := by
  unfold draws
  rw [Direct.iidMass _ _ _ hz]
  have f : Direct.fac z = (denom z:ℝ) := by
    simp [Direct.fac,denom, Fin.prod_univ_succ]
  rw [f]
  unfold Direct.total at hz
  rw [Fin.sum_univ_succ] at hz
  have h : ∑ i : Fin 4, z i.succ = 4 - z 0 := by omega
  have j : z 0 + (4 - z 0) = 4 := by omega
  unfold Direct.mono
  rw [Fin.prod_univ_succ]
  simp only [input,Fin.cons_succ,Fin.cons_zero]
  rw [Finset.prod_pow_eq_pow_sum _ (fun i : Fin 4 => z i.succ), h,
    div_pow, div_pow, div_mul_div_comm, ← pow_add, j]
  norm_num only [base, baseNum, baseDen, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, Nat.factorial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma exactPower (x y : ℕ) (a : ℝ) :
    Direct.powerSum a (draws x y) = (24/625:ℝ)^a * score x y a := by
  have full : Direct.outcomes (Fin 5) 4 = (counts 5 4).toFinset := by
    ext z
    rw [Direct.memOut,List.mem_toFinset,countsMem]
    rfl
  let g := fun (j f : ℕ) => base x y (j,f,1)^a
  have terms : Direct.powerSum a (draws x y) =
      ∑ z ∈ Direct.outcomes (Fin 5) 4, (24/625:ℝ)^a * g (z 0) (denom z) := by
    unfold Direct.powerSum
    rw [show (draws x y).length = 4 by simp [draws]]
    apply Finset.sum_congr rfl
    intro z hz
    rw [exactMass z ((Direct.memOut z 4).mp hz),
      Real.mul_rpow (by norm_num) (by unfold base; positivity)]
  rw [terms, ← Finset.mul_sum, full, List.sum_toFinset _ (countsNodup 5 4), histogram g]
  rfl

lemma bitsLess {u v a : ℝ} (hu : 0 < u) (h : u < v) (ha : 1 < a) :
    -Real.log v / ((a-1)*Real.log 2) < -Real.log u / ((a-1)*Real.log 2) :=
  div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hu h))
    (mul_pos (sub_pos.mpr ha) (Real.log_pos (by norm_num : (1:ℝ)<2)))


lemma compareFromIdentity {I : Type} [Fintype I] [DecidableEq I]
    {xs ys : List (Direct.Vec I)} {a k A B : ℝ} (ha : 1 < a)
    (laws : ∀ z ∈ xs, Direct.Law z)
    (hx : Direct.powerSum a xs = k * A) (hy : Direct.powerSum a ys = k * B)
    (hk : 0 < k) (gap : A < B) : Direct.renyiBits a ys < Direct.renyiBits a xs := by
  have lt : Direct.powerSum a xs < Direct.powerSum a ys := by
    rw [hx,hy]
    exact mul_lt_mul_of_pos_left gap hk
  exact bitsLess (Direct.powerPos laws a) lt ha

lemma entropyCompare {x y v w : ℕ} (hx : 0 < x) (hy : 0 < y) {a : ℝ} (ha : 1 < a)
    (better : score x y a < score v w a) :
    Direct.renyiBits a (draws v w) < Direct.renyiBits a (draws x y) :=
  compareFromIdentity (xs:=draws x y) (ys:=draws v w) (a:=a)
    (A:=score x y a) (B:=score v w a) (k:=(24/625:ℝ)^a) ha
    (Direct.repLaw 4 (inputLaw hx hy)) (exactPower x y a) (exactPower v w a)
    (Real.rpow_pos_of_pos (by norm_num) a) better

def uniform := draws 1 1
def witness := draws X Y

theorem genuineLaws :
    uniform = List.replicate 4 (fun _ : Fin 5 => (1/5:ℝ)) ∧
    (∀ p ∈ uniform, Direct.Law p) ∧ (∀ p ∈ witness, Direct.Law p) ∧
    (witness.length = 4) :=
  ⟨by simp [uniform,draws,uniformInput], Direct.repLaw 4 (inputLaw (by decide) (by decide)),
    Direct.repLaw 4 (inputLaw (by decide +kernel) (by decide +kernel)), by simp [witness,draws]⟩

/-- This crossing is for a fixed rational competitor. No global lower bound
on the first order of symmetry breaking is asserted here. -/
theorem witnessCrossing :
    ∃ c : ℝ, order nLo < c ∧ c < order nHi ∧
      Direct.renyiBits c uniform = Direct.renyiBits c witness ∧
      (∀ a : ℝ, 13 ≤ a → a < c → Direct.renyiBits a witness < Direct.renyiBits a uniform) ∧
      (∀ a : ℝ, c < a → Direct.renyiBits a uniform < Direct.renyiBits a witness) := by
  obtain ⟨c,hl,hr,eq,below,above⟩ := certificate
  have lo : 13 ≤ order nLo := by norm_num [order,D,depth,nLo]
  refine ⟨c,hl,hr,?_,?_,?_⟩
  · unfold uniform witness Direct.renyiBits
    rw [exactPower,exactPower,eq]
  · intro a ha h
    exact entropyCompare (by decide) (by decide) (by linarith) (below a ha h)
  · intro a h
    exact entropyCompare (by decide +kernel) (by decide +kernel) (by linarith) (above a h)

/-- A strict global obstruction to uniform optimality at every finite order
at or above this rational threshold, with independent, valid, identical inputs. -/
theorem uniformLoses {a : ℝ} (ha : 13.62064664861264564074996976346 ≤ a) :
    Direct.renyiBits a uniform < Direct.renyiBits a witness := by
  obtain ⟨c,_,hr,_,_,above⟩ := witnessCrossing
  have ub : order nHi < 13.62064664861264564074996976346 := by
    norm_num [order,nHi,D,depth]
  exact above a ((hr.trans ub).trans_le ha)

#print axioms exactPower
#print axioms genuineLaws
#print axioms witnessCrossing
#print axioms uniformLoses


/-- Any four independent input laws may compete. No symmetry restriction
is placed on the competitor. Only orders strictly above three are tested. -/
def losingOrders : Set ℝ :=
  {a | 3 < a ∧ ∃ xs : List (Direct.Vec (Fin 5)), xs.length = 4 ∧
    (∀ p ∈ xs, Direct.Law p) ∧ Direct.renyiBits a uniform < Direct.renyiBits a xs}

def firstLoss : ℝ := sInf losingOrders

theorem globalUpper :
    losingOrders.Nonempty ∧ 3 ≤ firstLoss ∧
      firstLoss < order nHi ∧ order nHi < 13.62064664861264564074996976346 := by
  obtain ⟨c,hl,hr,_,_,above⟩ := witnessCrossing
  obtain ⟨a,hc,ha⟩ := exists_between hr
  have lo : 13 ≤ order nLo := by norm_num [order,D,depth,nLo]
  have mem : a ∈ losingOrders := ⟨by linarith, witness, genuineLaws.2.2.2,
    genuineLaws.2.2.1, above a hc⟩
  have lb : ∀ b ∈ losingOrders, (3:ℝ) ≤ b := fun _ hb => hb.1.le
  exact ⟨⟨a,mem⟩, le_csInf ⟨a,mem⟩ lb, (csInf_le ⟨3,lb⟩ mem).trans_lt ha,
    by norm_num [order,nHi,D,depth]⟩

/-- The crossing enclosure has width exactly 2^(-96). -/
theorem intervalWidth : order nHi - order nLo = (1:ℝ)/2^96 := by
  norm_num [order,nHi,nLo,D,depth]

#print axioms globalUpper
#print axioms intervalWidth

end
end FourFive

namespace Cell
noncomputable section
open Finset
set_option maxHeartbeats 1200000
variable {T : Type} {s : Finset T} {w x y : T → ℝ}

def Weights (s : Finset T) (w : T → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1

def Z (s : Finset T) (x : T → ℝ) (a : ℝ) := ∑ i ∈ s, x i ^ a
def intercept (s : Finset T) (w : T → ℝ) := -∑ i ∈ s, w i * Real.log (w i)
def slope (s : Finset T) (w x : T → ℝ) := ∑ i ∈ s, w i * Real.log (x i)
def line (s : Finset T) (w x : T → ℝ) (a : ℝ) :=
  intercept s w + a * slope s w x

lemma zpos (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 < x i) (a : ℝ) : 0 < Z s x a :=
  sum_pos (fun i hi => Real.rpow_pos_of_pos (hx i hi) _) hs

lemma relative (hw : Weights s w) (hy : ∀ i ∈ s, 0 < y i)
    (tot : ∑ i ∈ s, y i = 1) :
    ∑ i ∈ s, w i * (Real.log (y i) - Real.log (w i)) ≤ 0 := by
  have single : ∀ i ∈ s, w i * (Real.log (y i) - Real.log (w i)) ≤ y i - w i := by
    intro i hi
    rcases (hw.1 i hi).eq_or_lt with h | h
    · rw [← h,zero_mul,sub_zero]
      exact (hy i hi).le
    rw [← Real.log_div (hy i hi).ne' h.ne']
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hy i hi) h)) h.le) ?_
    rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one]
  have h := sum_le_sum single
  rwa [sum_sub_distrib,hw.2,tot,sub_self] at h

lemma dual (hs : s.Nonempty) (hw : Weights s w) (hx : ∀ i ∈ s, 0 < x i) (a : ℝ) :
    line s w x a ≤ Real.log (Z s x a) := by
  have p := zpos hs hx a
  let v := fun i => x i ^ a / Z s x a
  have vp : ∀ i ∈ s, 0 < v i := fun i hi => div_pos (Real.rpow_pos_of_pos (hx i hi) a) p
  have vt : ∑ i ∈ s, v i = 1 := by
    unfold v
    rw [← sum_div]
    exact div_self p.ne'
  have eq : ∑ i ∈ s, w i * (Real.log (v i) - Real.log (w i)) =
      line s w x a - Real.log (Z s x a) := by
    have h : ∑ i ∈ s, w i * (Real.log (v i) - Real.log (w i)) =
        ∑ i ∈ s, (a * (w i * Real.log (x i)) - w i * Real.log (Z s x a) -
          w i * Real.log (w i)) := by
      apply sum_congr rfl
      intro i hi
      dsimp [v]
      rw [Real.log_div (Real.rpow_pos_of_pos (hx i hi) a).ne' p.ne', Real.log_rpow (hx i hi)]
      ring
    rw [h,sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_mul, hw.2]
    unfold line intercept slope
    ring
  exact sub_nonpos.mp (eq ▸ relative hw vp vt : line s w x a - Real.log (Z s x a) ≤ 0)

lemma attained (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 < x i) (a : ℝ) :
    ∃ v, Weights s v ∧ line s v x a = Real.log (Z s x a) := by
  have p := zpos hs hx a
  let v := fun i => x i ^ a / Z s x a
  have vt : ∑ i ∈ s, v i = 1 := by
    unfold v
    rw [← sum_div]
    exact div_self p.ne'
  refine ⟨v,⟨fun i hi => (div_pos (Real.rpow_pos_of_pos (hx i hi) _) p).le, vt⟩,?_⟩
  have h : ∑ i ∈ s, v i * Real.log (v i) =
      ∑ i ∈ s, (a * (v i * Real.log (x i)) - v i * Real.log (Z s x a)) := by
    apply sum_congr rfl
    intro i hi
    dsimp [v]
    rw [Real.log_div (Real.rpow_pos_of_pos (hx i hi) a).ne' p.ne', Real.log_rpow (hx i hi)]
    ring
  unfold line intercept slope
  rw [h,sum_sub_distrib,← mul_sum,← sum_mul,vt]
  ring

lemma interval {l a r : ℝ} (hl : l ≤ a) (hr : a ≤ r)
    (hs : s.Nonempty) (hy : ∀ i ∈ s, 0 < y i)
    (low : Real.log (Z s y l) < line s w x l)
    (high : Real.log (Z s y r) < line s w x r) :
    Real.log (Z s y a) < line s w x a := by
  obtain ⟨v,hv,eq⟩ := attained hs hy a
  rw [← eq]
  have left := (dual hs hv hy l).trans_lt low
  have right := (dual hs hv hy r).trans_lt high
  unfold line at left right ⊢
  rcases le_total (slope s v y) (slope s w x) with h|h
  · linarith only [left,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  · linarith only [right,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]
#print axioms interval

variable {I : Type} [Fintype I]
def positive : Set (I → ℝ) := {q | ∀ i, 0 < q i}

omit [Fintype I] in
lemma posConvex : Convex ℝ (positive (I:=I)) := by
  intro p hp q hq u v hu hv e i
  exact (convex_Ioi (𝕜:=ℝ) (0:ℝ)) (hp i) (hq i) hu hv e

lemma logMassConcave (h : ℕ) (z : I → ℕ) :
    ConcaveOn ℝ positive (fun p => Real.log (Rounding.multinomial h p z)) := by
  refine ⟨posConvex, ?_⟩
  intro p hp q hq u v hu hv e
  have hc := posConvex hp hq hu hv e
  dsimp only
  rw [(Rounding.log_mass h p z hp).2, (Rounding.log_mass h q z hq).2,
      (Rounding.log_mass h _ z hc).2]
  simp only [smul_eq_mul, mul_add, Finset.mul_sum]
  have main : (∑ i, u * ((z i:ℝ)*Real.log (p i) - Real.log (z i).factorial)) +
      (∑ i, v * ((z i:ℝ)*Real.log (q i) - Real.log (z i).factorial)) ≤
      ∑ i, ((z i:ℝ)*Real.log ((u • p + v • q) i) - Real.log (z i).factorial) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have m : u * Real.log (p i) + v * Real.log (q i) ≤
        Real.log ((u • p + v • q) i) :=
      strictConcaveOn_log_Ioi.concaveOn.2 (hp i) (hq i) hu hv e
    linarith only [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (z i)),
      congrArg (fun t => t * Real.log (z i).factorial) e]
  linarith only [main,congrArg (fun t => t * Real.log h.factorial) e]

lemma lineConcave {s : Finset (I → ℕ)} {w : (I → ℕ) → ℝ}
    (hw : Weights s w) (h : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ positive (fun p => line s w (Rounding.multinomial h p) a) := by
  refine ⟨posConvex,?_⟩
  intro p hp q hq u v hu hv e
  have sl : u * slope s w (Rounding.multinomial h p) +
        v * slope s w (Rounding.multinomial h q) ≤
      slope s w (Rounding.multinomial h (u • p + v • q)) := by
    unfold slope
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    have L := (logMassConcave h z).2 hp hq hu hv e
    simp only [smul_eq_mul] at L
    linarith only [mul_le_mul_of_nonneg_left L (hw.1 z hz)]
  simp only [smul_eq_mul,line]
  linarith only [mul_le_mul_of_nonneg_left sl ha,congrArg (fun t => t * intercept s w) e]

/-- The weighted leaf rule. One witness is shared by all vertices and both endpoints.
The reference law may be any strictly positive vector. -/
theorem weightedLeaf {s : Finset (I → ℕ)} {w : (I → ℕ) → ℝ}
    {l a r : ℝ} {V : Set (I → ℝ)} {p b : I → ℝ} (h : ℕ)
    (hs : s.Nonempty) (hw : Weights s w) (hb : b ∈ positive)
    (hv : V ⊆ positive) (hp : p ∈ convexHull ℝ V)
    (ha : 0 ≤ a) (hl : l ≤ a) (hr : a ≤ r)
    (ends : ∀ q ∈ V,
      Real.log (Z s (Rounding.multinomial h b) l) < line s w (Rounding.multinomial h q) l ∧
      Real.log (Z s (Rounding.multinomial h b) r) < line s w (Rounding.multinomial h q) r) :
    Z s (Rounding.multinomial h b) a < Z s (Rounding.multinomial h p) a := by
  have bp : ∀ z ∈ s, 0 < Rounding.multinomial h b z :=
    fun z _ => (Rounding.log_mass h b z hb).1
  let t := Real.log (Z s (Rounding.multinomial h b) a)
  have keep : V ⊆ {q | q ∈ positive ∧ t < line s w (Rounding.multinomial h q) a} := by
    intro q hq
    exact ⟨hv hq, interval hl hr hs bp (ends q hq).1 (ends q hq).2⟩
  obtain ⟨pp,gap⟩ := convexHull_min keep ((lineConcave hw h ha).convex_gt t) hp
  have xp : ∀ z ∈ s, 0 < Rounding.multinomial h p z :=
    fun z _ => (Rounding.log_mass h p z pp).1
  exact (Real.log_lt_log_iff (zpos hs bp a) (zpos hs xp a)).mp
    (gap.trans_le (dual hs hw xp a))

#print axioms weightedLeaf

variable [DecidableEq I]

lemma countIdentity (h : ℕ) (p : I → ℝ) (a : ℝ) :
    Direct.powerSum a (List.replicate h p) =
      Z (Direct.outcomes I h) (Rounding.multinomial h p) a := by
  unfold Direct.powerSum Z
  rw [List.length_replicate]
  apply sum_congr rfl
  intro z hz
  rw [Direct.repValue h p z ((Direct.memOut z h).mp hz)]

/-- The leaf comparison expressed using the same count entropy as the main theorems. -/
theorem excludes {h : ℕ} {w : (I → ℕ) → ℝ}
    {l a r : ℝ} {V : Set (I → ℝ)} {p b : I → ℝ}
    (hw : Weights (Direct.outcomes I h) w) (hb : b ∈ positive)
    (hv : V ⊆ positive) (hp : p ∈ convexHull ℝ V)
    (ha : 1 < a) (hl : l ≤ a) (hr : a ≤ r)
    (ends : ∀ q ∈ V, ∀ t ∈ ({l,r} : Set ℝ),
      Real.log (Direct.powerSum t (List.replicate h b)) <
        line (Direct.outcomes I h) w (Rounding.multinomial h q) t) :
    Direct.renyiBits a (List.replicate h p) < Direct.renyiBits a (List.replicate h b) := by
  have hs : (Direct.outcomes I h).Nonempty := by
    by_contra hn
    have t := hw.2
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty] at t
    exact zero_ne_one t
  have gap := weightedLeaf h hs hw hb hv hp (by linarith : 0 ≤ a) hl hr
    (fun q hq => by
      simp only [countIdentity] at ends
      exact ⟨ends q hq l (by simp), ends q hq r (by simp)⟩)
  unfold Direct.renyiBits
  rw [countIdentity,countIdentity]
  exact FourFive.bitsLess (zpos hs (fun z _ => (Rounding.log_mass h b z hb).1) a) gap ha
#print axioms excludes

/- Barycentric geometry of the decoded subdivision. -/
section Geometry
variable {J E : Type} [Fintype J] [DecidableEq J]
abbrev Vertices (J E : Type) := J → E → ℝ

def Inside (V : Vertices J E) (p : E → ℝ) : Prop :=
  ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ ∑ j, u j = 1 ∧ ∀ i, ∑ j, u j * V j i = p i

omit [DecidableEq J] in
lemma inHull {V : Vertices J E} {p : E → ℝ} (hp : Inside V p) :
    p ∈ convexHull ℝ (Set.range V) := by
  obtain ⟨u,h,s,e⟩ := hp
  have eq : ∑ j, u j • V j = p := by
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul] using e i
  rw [← eq]
  exact (convex_convexHull ℝ (Set.range V)).sum_mem (fun j _ => h j) s
    (fun j _ => subset_convexHull ℝ _ (Set.mem_range_self j))

def halfCell (V : Vertices J E) (i j : J) : Vertices J E :=
  fun k t => if k = i then (V i t + V j t)/2 else V k t

lemma smaller {V : Vertices J E} {p : E → ℝ} {u : J → ℝ}
    (hu : ∀ j, 0 ≤ u j) (sum : ∑ j, u j = 1) (eq : ∀ t, ∑ j, u j * V j t = p t)
    {i j : J} (ne : i ≠ j) (le : u i ≤ u j) : Inside (halfCell V i j) p := by
  let v := fun k => u k + (if k = i then u i else 0) - (if k = j then u i else 0)
  refine ⟨v,?_,?_,?_⟩
  · intro k
    by_cases hk : k = j
    · subst k; simp [v,ne.symm,le]
    · simp only [v, ite_eq_right hk, sub_zero]
      exact add_nonneg (hu k) (by split <;> [exact hu i; exact le_rfl])
  · simp [v,sum_sub_distrib,sum_add_distrib,sum]
  · intro t
    have pointwise (k : J) : v k * halfCell V i j k t =
        u k * V k t + (if k = i then u i * V j t else 0) -
        (if k = j then u i * V j t else 0) := by
      by_cases hi : k = i
      · subst k; simp only [v,halfCell,ite_true,ite_eq_right ne]; ring
      by_cases hj : k = j
      · subst k; simp only [v,halfCell,ite_eq_right hi,ite_true]; ring
      simp [v,halfCell,hi,hj]
    simp only [pointwise,sum_sub_distrib,sum_add_distrib]
    simp [eq]

theorem splitCovers {V : Vertices J E} {p : E → ℝ} {i j : J}
    (ne : i ≠ j) (hp : Inside V p) :
    Inside (halfCell V i j) p ∨ Inside (halfCell V j i) p := by
  obtain ⟨u,h,s,e⟩ := hp
  exact (le_total (u i) (u j)).imp (smaller h s e ne) (smaller h s e ne.symm)

#print axioms splitCovers
end Geometry

def root : Vertices (Fin 5) (Fin 5) := fun j i =>
  1/32 + if i.val ≤ j.val then 27 / (32 * ((j.val:ℝ)+1)) else 0

theorem rootCovers {p : Fin 5 → ℝ} (hs : ∑ i, p i = 1)
    (h0 : p 1 ≤ p 0) (h1 : p 2 ≤ p 1) (h2 : p 3 ≤ p 2)
    (h3 : p 4 ≤ p 3) (h4 : 1/32 ≤ p 4) : Inside root p := by
  let w : Fin 5 → ℝ := ![32/27*(p 0 - p 1),64/27*(p 1 - p 2),
    96/27*(p 2 - p 3),128/27*(p 3 - p 4),160/27*(p 4 - 1/32)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hs
  refine ⟨w,?_,?_,?_⟩
  · simp [Fin.forall_fin_succ, w]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · norm_num [w,Fin.sum_univ_succ] at hs ⊢
    linarith
  · norm_num [Fin.forall_fin_succ,w,root,Fin.sum_univ_succ] at hs ⊢
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms rootCovers

abbrev Point := Fin 5 → ℝ
abbrev Simplex := Vertices (Fin 5) (Fin 5)
abbrev Atom := Fin 5 → ℕ
def ball (b : Point) : Set Point :=
  {p | ∀ i j, p i / b i ≤ (101/100:ℝ) * (p j / b j)}

theorem ballConvex (b : Point) : Convex ℝ (ball b) := by
  intro p hp q hq u v hu hv _ i j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (hp i j) hu,mul_le_mul_of_nonneg_left (hq i j) hv]

/-- Logical certificates for the four operations of the subdivision.
The weighted constructor asks for exact real inequalities. A serialized
tree with numeric data still has to provide these proofs. -/
inductive Certified (h : ℕ) (b0 : Point) (allowed : Set Point) : Simplex → ℝ → ℝ → Prop
  | neighborhood {V : Simplex} {l r : ℝ} (b : Point)
      (keep : ball b ⊆ allowed) (vertices : ∀ j, V j ∈ ball b) :
      Certified h b0 allowed V l r
  | weighted {V : Simplex} {l r : ℝ} (w : Atom → ℝ)
      (valid : Weights (Direct.outcomes (Fin 5) h) w)
      (pos : Set.range V ⊆ positive)
      (ends : ∀ q ∈ Set.range V, ∀ t ∈ ({l,r} : Set ℝ),
        Real.log (Direct.powerSum t (List.replicate h b0)) <
          line (Direct.outcomes (Fin 5) h) w (Rounding.multinomial h q) t) :
      Certified h b0 allowed V l r
  | time {V : Simplex} {l m r : ℝ}
      (left : Certified h b0 allowed V l m) (right : Certified h b0 allowed V m r) :
      Certified h b0 allowed V l r
  | edge {V : Simplex} {l r : ℝ} {i j : Fin 5} (ne : i ≠ j)
      (left : Certified h b0 allowed (halfCell V i j) l r)
      (right : Certified h b0 allowed (halfCell V j i) l r) :
      Certified h b0 allowed V l r

theorem Certified.sound {h : ℕ} {b0 : Point} (ub : b0 ∈ positive) {A : Set Point} {V : Simplex} {l r a : ℝ}
    (cert : Certified h b0 A V l r) {p : Point} (ha : 1 < a) (lo : l ≤ a) (hi : a ≤ r)
    (hp : Inside V p) :
    p ∈ A ∨ Direct.renyiBits a (List.replicate h p) < Direct.renyiBits a (List.replicate h b0) := by
  induction cert with
  | neighborhood b keep vertices =>
    left
    apply keep
    apply convexHull_min _ (ballConvex b) (inHull hp)
    rintro _ ⟨i,rfl⟩
    exact vertices i
  | weighted w valid pos ends =>
    right
    exact excludes valid ub pos (inHull hp) ha lo hi ends
  | @time _ _ m _ _ _ ihl ihr =>
    rcases le_total a m with h|h
    · exact ihl lo h hp
    · exact ihr h hi hp
  | edge ne _ _ ihl ihr =>
    rcases splitCovers ne hp with h|h
    · exact ihl lo hi h
    · exact ihr lo hi h

/-- The conclusion for the sorted simplex after the boundary cutoff. -/
theorem localized {A : Set Point} {l r a : ℝ} (cert : Certified 4 (FourFive.input 1 1) A root l r)
    {p : Point} (ha : 1 < a) (lo : l ≤ a) (hi : a ≤ r)
    (hs : ∑ i, p i = 1) (h0 : p 1 ≤ p 0) (h1 : p 2 ≤ p 1)
    (h2 : p 3 ≤ p 2) (h3 : p 4 ≤ p 3) (h4 : 1/32 ≤ p 4)
    (comp : Direct.renyiBits a FourFive.uniform ≤ Direct.renyiBits a (List.replicate 4 p)) :
    p ∈ A := by
  have ub : FourFive.input 1 1 ∈ positive := by
    rw [FourFive.uniformInput]
    intro i
    norm_num
  unfold FourFive.uniform FourFive.draws at comp
  exact (cert.sound ub ha lo hi (rootCovers hs h0 h1 h2 h3 h4)).resolve_right comp.not_gt

#print axioms ballConvex
#print axioms Certified.sound
#print axioms localized

end
end Cell

/-!
# Finite-order maximizers and unused symbols

At a common law missing a symbol, replacing just one row with a
small mixture with the missing point mass gives disjoint count supports.
The resulting strict decrease rules out all boundary optima.
-/
noncomputable section
namespace Direct
open Finset
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def finiteBest (n : ℕ) (a : ℝ) (r : Vec I) :=
  Law r ∧ ∀ s : Vec I, Law s →
    powerSum a (List.replicate n r) ≤ powerSum a (List.replicate n s)

omit [Nonempty I] in
lemma disjointDecrease {a P Q : ℝ} (ha : 1 < a) (hp : 0 < P) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)^a * P + t^a * Q < P := by
  have c : Continuous (fun t : ℝ => t^(a-1) * Q) :=
    (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr ha.le))).mul continuous_const
  have z : (0:ℝ)^(a-1)*Q < P := by
    rw [Real.zero_rpow (sub_pos.mpr ha).ne', zero_mul]; exact hp
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), t^(a-1)*Q < P :=
    (c.continuousAt.eventually (gt_mem_nhds z)).filter_mono nhdsWithin_le_nhds
  have ub : Set.Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1,by exact (zero_lt_one : (0:ℝ)<1),Set.Subset.rfl⟩
  obtain ⟨t,ht,lt⟩ := (ev.and (Filter.eventually_mem_set.mpr ub)).exists
  have le : (1-t)^a ≤ 1-t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr lt.2)
      (sub_le_self (1:ℝ) lt.1.le) ha.le
  have e : t^a = t * t^(a-1) := by
    conv_lhs => rw [show a = 1 + (a-1) by ring, Real.rpow_add lt.1, Real.rpow_one]
  refine ⟨t,lt.1,lt.2,?_⟩
  rw [e,mul_assoc]
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right le hp.le)
    (mul_lt_mul_of_pos_left ht lt.1)).trans_eq (by ring)

theorem finiteBestFull {n : ℕ} {a : ℝ} (ha : 1 < a) {r : Vec I}
    (hr : finiteBest (n+1) a r) : Full r := by
  intro i
  by_contra! neg
  have ri := neg.antisymm (hr.1.1 i)
  let d : Vec I := fun j => if j = i then 1 else 0
  let xs := List.replicate n r
  have ld : Law d := ⟨by intro j; simp [d]; split <;> norm_num, by simp [d]⟩
  have la := List.forall_mem_cons.mpr (And.intro hr.1 (repLaw n hr.1))
  have lb := List.forall_mem_cons.mpr (And.intro ld (repLaw n hr.1))
  obtain ⟨t,ht,h1,dec⟩ := disjointDecrease (Q:=powerSum a (d::xs)) ha (powerPos la a)
  let b := (1-t) • r + t • d
  have b0 := sub_nonneg.mpr h1.le
  have law : Law b := by
    refine ⟨fun j => add_nonneg (mul_nonneg b0 (hr.1.1 j)) (mul_nonneg ht.le (ld.1 j)),?_⟩
    simp only [b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,ld.2,hr.1.2]
    ring
  have splitMass : powerSum a (b::xs) =
      (1-t)^a * powerSum a (r::xs) + t^a * powerSum a (d::xs) := by
    simp only [powerSum,List.length_cons,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    have e : mass (b::xs) z = (1-t)*mass (r::xs) z + t*mass (d::xs) z := by
      simp only [b,mass,expectation,pull,D,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [e]
    by_cases h : z i = 0
    · have zero : mass (d::xs) z = 0 := by
        unfold mass
        rw [expectation,pull]
        simp [D,d,xs,iidEval]
        exact impossible r z (unitC i) i (by simp [h,unitC]) n
      rw [zero,mul_zero,add_zero,Real.zero_rpow (zero_lt_one.trans ha).ne',
        mul_zero,add_zero,Real.mul_rpow b0 (nonnegMass la z)]
    · have zero : mass (r::xs) z = 0 := by
        have tz : total z = n+1 := by simpa [xs] using (memOut _ _).mp hz
        have m : mono r z = 0 := prod_eq_zero (mem_univ i) (by rw [ri,zero_pow h])
        unfold xs
        rw [← List.replicate_succ,iidMass _ _ _ tz,m,mul_zero,zero_div]
      rw [zero,mul_zero,zero_add,Real.zero_rpow (zero_lt_one.trans ha).ne',
        mul_zero,zero_add,Real.mul_rpow ht.le (nonnegMass lb z)]
  obtain ⟨s,ls,cmp⟩ := allFinite ha (List.forall_mem_cons.mpr ⟨law,repLaw n hr.1⟩)
  rw [List.length_cons,List.length_replicate] at cmp
  have bad := (hr.2 s ls).trans cmp
  rw [List.replicate_succ] at bad
  exact dec.not_ge (bad.trans_eq splitMass)

theorem finiteAttained (n : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ r : Vec I, finiteBest n a r := by
  obtain ⟨q,lq,_⟩ := uniformLaw (I:=I)
  obtain ⟨r,lr,mi⟩ := compactLaw.exists_isMinOn ⟨q,lq⟩
    (contPower (I:=I) n ha).continuousOn
  exact ⟨r,lr,fun _ h => mi h⟩

theorem allFiniteMaximizers (xs : List (Vec I)) {a : ℝ} (ha : 1 < a)
    (len : 0 < xs.length) (laws : ∀ x ∈ xs, Law x) :
    (∀ ys : List (Vec I), ys.length = xs.length → (∀ y ∈ ys, Law y) →
      powerSum a xs ≤ powerSum a ys) ↔
    ∃ r : Vec I, finiteBest xs.length a r ∧ Full r ∧ xs = List.replicate xs.length r := by
  constructor
  · intro opt
    have same : ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
      by_contra! diff
      obtain ⟨s,ls,lt⟩ := strictAll ha laws diff
      exact lt.not_ge (opt _ (List.length_replicate ..) (repLaw xs.length ls))
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil xs (List.ne_nil_of_length_pos len)
    have he : xs = List.replicate xs.length r :=
      List.eq_replicate_iff.mpr ⟨rfl,fun x hx => same x hx r hr⟩
    have bestR : finiteBest xs.length a r := by
      refine ⟨laws r hr, fun s ls => ?_⟩
      exact (congrArg (powerSum a) he).symm.trans_le
        (opt _ (List.length_replicate ..) (repLaw xs.length ls))
    refine ⟨r,bestR,?_,he⟩
    rw [← Nat.succ_pred_eq_of_pos len] at bestR
    exact finiteBestFull ha bestR
  rintro ⟨r,hr,_,he⟩ ys sz law
  obtain ⟨s,ls,cmp⟩ := allFinite ha law
  rw [sz] at cmp
  exact (congrArg (powerSum a) he).trans_le ((hr.2 s ls).trans cmp)

#print axioms finiteAttained
#print axioms finiteBestFull
#print axioms allFiniteMaximizers
end Direct
end

namespace FourFive
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
/-- The scaled first moment of the heavy count, with the same root
enclosures as the power sum. This is a check on integer endpoints. -/
def firstMoment (n e : ℕ) : ℕ := approx n e X Y
  (types.map fun r => (r.1,r.2.1,r.1 * r.2.2))

theorem gapIntegers :
    10^31 * approx nLo 1 1 1 types + approx nLo 1 X Y types <
      10^31 * approx nLo 0 X Y types := by
  decide +kernel

theorem gradientIntegers :
    let L := approx nHi 0 X Y types
    let U := approx nLo 1 X Y types
    let B := X + 4*Y
    10^19 * (4*X*U) + B*U < 10^19 * (B*firstMoment nHi 0) ∧
    10^19 * (B*firstMoment nLo 1) < 10^19 * (4*X*L) + 2*B*L := by
  decide +kernel

/-- Scalar final step given a log gap and the quadratic support bound.
The analytic Hessian estimate and the cell data are separate inputs. -/
theorem quadraticExclusion {v gap g d : ℝ} (positive : (1:ℝ)/10^31 < gap)
    (small : g^2 < (1:ℝ)/10^35) (support : gap - g*d + d^2/2 ≤ v) : 0 < v := by
  nlinarith [sq_nonneg (d-g)]

/-- The separation of the two crossings follows from strict suboptimality
of the fixed witness at the true transition, a lower bound on its rate
of improvement, and the strong-convexity estimate. -/
theorem crossingSeparation {ac av gap g d : ℝ} (pos : 0 < gap)
    (small : g^2 < (1:ℝ)/10^35) (support : gap - g*d + d^2/2 ≤ 0)
    (before : 0 < gap → ac < av) (rate : (av-ac)/1000 ≤ gap) :
    0 < av-ac ∧ av-ac < (1:ℝ)/10^32 := by
  refine ⟨sub_pos.mpr (before pos), ?_⟩
  nlinarith [sq_nonneg (d-g)]

#print axioms crossingSeparation
#print axioms gapIntegers
#print axioms gradientIntegers
#print axioms quadraticExclusion
end FourFive

/-! A one-row variational inequality and the quantitative interior bound. -/
noncomputable section
open Finset
open scoped Topology
namespace Direct
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
lemma massAffine (r d : Vec I) (xs : List (Vec I)) (z : Count I) (t : ℝ) :
    mass (((1-t) • r + t • d)::xs) z = (1-t)*mass (r::xs) z + t*mass (d::xs) z := by
  simp only [mass,expectation,pull,D,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- At a minimizer any replacement of one input has nonnegative first variation. -/
theorem oneRowSupport {n : ℕ} {a : ℝ} (ha : 1 < a) {r d : Vec I}
    (hr : finiteBest (n+1) a r) (ld : Law d) :
    0 ≤ supportValue a (d :: List.replicate n r) r := by
  let xs := List.replicate n r
  let T := outcomes I (n+1)
  let p := mass (r::xs)
  let q := mass (d::xs)
  let y := fun (t : ℝ) (z : Count I) => (1-t)*p z+t*q z
  let g := fun t => ∑ z ∈ T, y t z ^ (a-1) * (q z - p z)
  have co : Continuous g := by
    apply continuous_finsetSum
    intro z _
    exact (Continuous.rpow_const (by unfold y; fun_prop)
      (fun _ => Or.inr (sub_nonneg.mpr ha.le))).mul continuous_const
  have goal : 0 ≤ g 0 := by
    apply ge_of_tendsto (co.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    apply Filter.eventually_of_mem (U:=Set.Ioo (0:ℝ) 1)
      (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1,by exact (zero_lt_one : (0:ℝ)<1),Set.Subset.rfl⟩)
    intro t ht
    let b := (1-t) • r + t • d
    have lb : Law b := by
      refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hr.1.1 j))
        (mul_nonneg ht.1.le (ld.1 j)),?_⟩
      simp only [b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,ld.2,hr.1.2]
      ring
    have law := List.forall_mem_cons.mpr (And.intro lb (repLaw n hr.1))
    obtain ⟨s,ls,cmp⟩ := allFinite ha law
    rw [List.length_cons,List.length_replicate] at cmp
    have opt := (hr.2 s ls).trans cmp
    have eq : ∀ z, mass (b::xs) z = y t z := fun z => massAffine r d xs z t
    rw [List.replicate_succ] at opt
    change powerSum a (r::xs) ≤ powerSum a (b::xs) at opt
    simp only [powerSum, List.length_cons, show xs.length = n from List.length_replicate .., eq] at opt
    have h : ∑ z ∈ T, (y t z ^ a - a*t*(y t z ^ (a-1)*(q z-p z))) ≤
        ∑ z ∈ T, p z ^ a := by
      apply sum_le_sum
      intro z _
      have hp : 0 ≤ p z := nonnegMass (List.forall_mem_cons.mpr ⟨hr.1,repLaw n hr.1⟩) _
      have hy : 0 ≤ y t z := eq z ▸ nonnegMass law z
      have aux : y t z ^ a + a*(y t z ^ (a-1)*(p z-y t z)) ≤ p z ^ a := by
        by_cases e : p z = y t z
        · simp [e]
        exact (tangent0 ha hp hy e).le
      exact le_trans (le_of_eq (by unfold y; ring)) aux
    rw [sum_sub_distrib,← mul_sum] at h
    have k : 0 ≤ a*t*g t := by
      have eq := sub_le_iff_le_add.mp (h.trans opt)
      exact le_of_add_le_add_left ((add_zero _).trans_le eq)
    exact nonneg_of_mul_nonneg_right k (mul_pos (zero_lt_one.trans ha) ht.1)
  simp only [supportValue,List.length_cons,List.length_replicate,List.replicate_succ]
  simpa only [g,y,sub_zero,one_mul,zero_mul,add_zero] using goal

omit [Nonempty I] in
lemma unitMassBound {xs : List (Vec I)} (laws : ∀ x ∈ xs, Law x)
    {z : Count I} (hz : z ∈ outcomes I xs.length) : mass xs z ≤ 1 := by
  exact (single_le_sum (f:=mass xs) (fun w _ => nonnegMass laws w) hz).trans_eq (unitMass laws)

omit [Nonempty I] in
lemma atomCoordinateBound {r : Vec I} (lr : Law r) {n : ℕ} {z : Count I}
    (hz : total z = n+1) (i : I) (hi : 0 < z i) :
    mass (List.replicate (n+1) r) z ≤ ((n:ℝ)+1)*r i := by
  obtain ⟨u,hu⟩ : ∃ u, z = u + unitC i := by
    refine ⟨z - unitC i,?_⟩
    symm
    funext j
    change z j - unitC i j + unitC i j = z j
    apply Nat.sub_add_cancel
    by_cases he : j = i
    · subst j; simp [unitC]; omega
    simp [unitC,he]
  subst z
  have sz := hz
  rw [increment] at sz
  have tu := Nat.succ.inj sz
  have bound := unitMassBound (repLaw n lr) (z:=u)
    (by rw [List.length_replicate]; exact (memOut ..).mpr tu)
  have pu := facPos u
  have e : mass (List.replicate (n+1) r) (u + unitC i) =
      (((n:ℝ)+1)*r i * mass (List.replicate n r) u) / ((u i:ℝ)+1) := by
    rw [iidMass _ _ _ hz,iidMass _ _ _ tu,monoStep,facStep,Nat.factorial_succ]
    push_cast
    field_simp
  rw [e]
  apply (div_le_iff₀ (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left (bound.trans (by simp)) (mul_nonneg (by positivity) (lr.1 i))

omit [Nonempty I] in
lemma powerMeanFloor {xs : List (Vec I)} (laws : ∀ x ∈ xs, Law x) {a : ℝ}
    (ha : 1 < a) :
    (((outcomes I xs.length).card:ℝ)⁻¹)^(a-1) ≤ powerSum a xs := by
  let T := outcomes I xs.length
  obtain ⟨z,hz,_⟩ := atomPos laws
  have p : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨z,hz⟩)
  let b := (T.card:ℝ)⁻¹
  have pb : 0 < b := inv_pos.mpr p
  have nb : (T.card:ℝ)*b = 1 := mul_inv_cancel₀ p.ne'
  have h : ∑ w ∈ T, (b^a+a*(b^(a-1)*(mass xs w-b))) ≤ powerSum a xs := by
    apply sum_le_sum
    intro w _
    by_cases e : mass xs w = b
    · simp [e]
    exact (tangent0 ha (nonnegMass laws w) pb.le e).le
  have val : ∑ w ∈ T, mass xs w = 1 := unitMass laws
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,sum_sub_distrib,
    val,sum_const,nsmul_eq_mul,nb,sub_self,mul_zero,mul_zero,add_zero] at h
  change b^(a-1) ≤ _
  rw [Real.rpow_sub_one pb.ne']
  exact (le_of_eq (by unfold b; rw [div_inv_eq_mul,mul_comm])).trans h

omit [Nonempty I] in
lemma entropyScale {xs : List (Vec I)} (laws : ∀ x ∈ xs, Law x) {a : ℝ} (ha : 1 < a) :
    (2:ℝ) ^ (-renyiBits a xs) = (powerSum a xs)^((a-1)⁻¹) := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  have p := sub_pos.mpr ha
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos (powerPos laws a)]
  congr 1
  unfold renyiBits
  field_simp

theorem interiorCertificate {n : ℕ} {a : ℝ} (ha : 1 < a) {r : Vec I}
    (hr : finiteBest (n+1) a r) (i : I) :
    let xs := List.replicate (n+1) r
    ∃ z ∈ outcomes I (n+1), 0 < z i ∧
      ((outcomes I (n+1)).card:ℝ)⁻¹ ≤ (2:ℝ)^(-renyiBits a xs) ∧
      (2:ℝ)^(-renyiBits a xs) ≤ mass xs z ∧ mass xs z ≤ ((n:ℝ)+1)*r i := by
  let xs := List.replicate (n+1) r
  let d : Vec I := fun j => if j=i then 1 else 0
  let ys := d :: List.replicate n r
  let T := outcomes I (n+1)
  have ld : Law d := ⟨by intro j; simp [d]; split <;> norm_num,by simp [d]⟩
  have lx := repLaw (n+1) hr.1
  have ly : ∀ y ∈ ys, Law y := List.forall_mem_cons.mpr ⟨ld,repLaw n hr.1⟩
  have sx : xs.length = n+1 := List.length_replicate ..
  have sy : ys.length = n+1 := by simp [ys]
  have beta := sub_pos.mpr ha
  have ps := powerPos lx a
  have cmp := oneRowSupport ha hr ld
  change 0 ≤ supportValue a ys r at cmp
  unfold supportValue at cmp
  rw [sy] at cmp
  let W := fun z => mass xs z ^ (a-1)
  have c : 0 ≤ ∑ z ∈ T, W z * (mass ys z - mass xs z) := cmp
  simp_rw [mul_sub] at c
  rw [sum_sub_distrib] at c
  have eq : ∑ z ∈ T, W z * mass xs z = powerSum a xs := by
    unfold powerSum
    rw [sx]
    apply sum_congr rfl
    intro z hz
    have p := massPos (finiteBestFull ha hr) ((memOut ..).mp hz)
    unfold W xs
    rw [Real.rpow_sub_one p.ne',div_mul_cancel₀ _ p.ne']
  rw [eq] at c
  have totalY : ∑ z ∈ T, mass ys z = 1 := by
    have h := unitMass ly
    rwa [sy] at h
  obtain ⟨z,hz,live,bound⟩ : ∃ z ∈ T, 0 < mass ys z ∧ powerSum a xs ≤ W z := by
    by_contra! bad
    obtain ⟨w,hw,pw⟩ := atomPos ly
    rw [sy] at hw
    have strict : ∑ z ∈ T, W z * mass ys z < ∑ z ∈ T, powerSum a xs * mass ys z := by
      apply sum_lt_sum
      · intro j hj
        rcases (nonnegMass ly j).eq_or_lt with h|h
        · simp [← h]
        exact (mul_lt_mul_of_pos_right (bad j hj h) h).le
      exact ⟨w,hw,mul_lt_mul_of_pos_right (bad w hw pw) pw⟩
    rw [← mul_sum,totalY,mul_one] at strict
    exact strict.not_ge (sub_nonneg.mp c)
  have zi : 0 < z i := by
    by_contra! h
    have zero : mass ys z = 0 := by
      unfold ys mass
      rw [expectation,pull]
      simp [D,d,iidEval]
      exact impossible r z (unitC i) i (by simp [unitC];omega) n
    exact live.ne' zero
  refine ⟨z,hz,zi,?_,?_,atomCoordinateBound hr.1 ((memOut ..).mp hz) i zi⟩
  · have lo := powerMeanFloor lx ha
    change ((outcomes I xs.length).card:ℝ)⁻¹ ^ (a-1) ≤ powerSum a xs at lo
    rw [sx] at lo
    rw [entropyScale lx ha]
    have f := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) (a-1)) lo (inv_pos.mpr beta).le
    rwa [← Real.rpow_mul (by positivity),mul_inv_cancel₀ beta.ne',Real.rpow_one] at f
  · rw [entropyScale lx ha]
    have f := Real.rpow_le_rpow ps.le bound (inv_pos.mpr beta).le
    unfold W at f
    rwa [← Real.rpow_mul (nonnegMass lx z),mul_inv_cancel₀ beta.ne',Real.rpow_one] at f

#print axioms oneRowSupport
#print axioms powerMeanFloor
#print axioms entropyScale
#print axioms atomCoordinateBound
#print axioms interiorCertificate
end Direct
end

namespace Direct
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
private def asBag (z : Count I) : Multiset I := ∑ i, Multiset.replicate (z i) i

private lemma bagCount (z : Count I) (j : I) : (asBag z).count j = z j := by
  unfold asBag
  rw [Multiset.count_sum', Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    exact Multiset.count_eq_zero_of_notMem (fun e => hk (Multiset.mem_replicate.mp e).2.symm)
  · simp

omit [DecidableEq I] in
private lemma bagSize (z : Count I) : (asBag z).card = total z := by
  simp [asBag, Multiset.card_sum, total]

private lemma bagInv (s : Multiset I) : asBag (fun i => s.count i) = s := by
  apply Multiset.ext.mpr
  intro i
  exact bagCount _ _

theorem outcomeCard (I : Type) [Fintype I] [DecidableEq I] (h : ℕ) :
    (outcomes I h).card = (Fintype.card I + h - 1).choose h := by
  let e : (↥(outcomes I h)) ≃ _root_.Sym I h := {
    toFun := fun z => ⟨asBag z.val, (bagSize z.val).trans ((memOut _ _).mp z.property)⟩
    invFun := fun s => ⟨fun i => s.val.count i, (memOut _ _).mpr
      ((bagSize _).symm.trans ((congrArg Multiset.card (bagInv s.val)).trans s.property))⟩
    left_inv := fun z => Subtype.ext (funext (bagCount z.val))
    right_inv := fun s => Subtype.ext (bagInv s.val)
  }
  rw [← Fintype.card_coe, Fintype.card_congr e, _root_.Sym.card_sym_eq_choose]

#print axioms outcomeCard
end Direct

namespace Direct
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Proposition 3. The peak is restricted to observations containing i.
The sample length is positive, the alphabet is arbitrary. -/
theorem quantitativeInterior {h : ℕ} (hh : 0 < h) {a : ℝ} (ha : 1 < a)
    {r : Vec I} (hr : finiteBest h a r) (i : I) :
    let xs := List.replicate h r
    let active := (outcomes I h).filter fun z => 0 < z i
    Full r ∧ ∃ witness : active.Nonempty,
      active.sup' witness (mass xs) ≤ (h:ℝ)*r i ∧
      (powerSum a xs)^((a-1)⁻¹) ≤ active.sup' witness (mass xs) ∧
      (powerSum a xs)^((a-1)⁻¹) = (2:ℝ)^(-renyiBits a xs) ∧
      (((Fintype.card I + h - 1).choose h:ℕ):ℝ)⁻¹ ≤ (2:ℝ)^(-renyiBits a xs) := by
  cases h with
  | zero => exact (lt_irrefl _ hh).elim
  | succ n =>
    obtain ⟨z,hz,zi,lo,up,_⟩ := interiorCertificate ha hr i
    have eq := entropyScale (repLaw (n+1) hr.1) ha
    rw [outcomeCard] at lo
    refine ⟨finiteBestFull ha hr, ⟨z,mem_filter.mpr ⟨hz,zi⟩⟩,?_,?_,eq.symm,lo⟩
    · apply sup'_le
      intro w hw
      obtain ⟨mem,hi⟩ := mem_filter.mp hw
      rw [Nat.cast_succ]
      exact atomCoordinateBound hr.1 ((memOut _ _).mp mem) i hi
    · exact (eq.symm.trans_le up).trans (le_sup' _ (mem_filter.mpr ⟨hz,zi⟩))

#print axioms quantitativeInterior
end Direct

/-! Collision probability is discretely convex under replacement of rows. -/
noncomputable section
namespace Direct
open Finset
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I]

private lemma groupPSD {U V : Type} [DecidableEq V] (S : Finset U)
    (key : U → V) (f : U → ℝ) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, if key u = key v then f u*f v else 0 := by
  classical
  let K := S.image key
  have id : ∀ u ∈ S, ∀ v ∈ S,
      (if key u = key v then f u*f v else 0) =
        ∑ k ∈ K, (if key u = k then f u else 0) * (if key v = k then f v else 0) := by
    intro u hu v _
    rw [sum_eq_single_of_mem (key u) (mem_image_of_mem key hu)]
    · simp [eq_comm]
    · intro k _ ne
      simp [Ne.symm ne]
  simp_rw [show (∑ u ∈ S, ∑ v ∈ S, if key u = key v then f u*f v else 0) =
    ∑ u ∈ S, ∑ v ∈ S, ∑ k ∈ K, (if key u = k then f u else 0) *
      (if key v = k then f v else 0) from sum_congr rfl (fun u hu => sum_congr rfl (id u hu))]
  simp_rw [show ∀ u, (∑ v ∈ S, ∑ k ∈ K, (if key u = k then f u else 0) *
      (if key v = k then f v else 0)) =
      ∑ k ∈ K, ∑ v ∈ S, (if key u = k then f u else 0) *
      (if key v = k then f v else 0) from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro k _
  simp_rw [← mul_sum,← sum_mul]
  exact mul_self_nonneg _

private abbrev Slot (I : Type) := Count I × I × I
private def slots (xs : List (Vec I)) : Finset (Slot I) :=
  outcomes I xs.length ×ˢ (univ ×ˢ univ)
private def shiftKey (t : Slot I) (b : I) : ℤ :=
  (t.1 b : ℤ) + (unitC t.2.1 b : ℤ) - (unitC t.2.2 b : ℤ)
private def wt (xs : List (Vec I)) (r : Vec I) (t : Slot I) : ℝ :=
  mass xs t.1 * r t.2.1 * r t.2.2

omit [Fintype I] in
private lemma sameKey (z w : Count I) (i j k l : I) :
    shiftKey (z,i,j) = shiftKey (w,l,k) ↔ w + unitC j + unitC l = z + unitC i + unitC k := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro b
  simp only [shiftKey,Pi.add_apply]
  omega

private lemma collisionExp (xs : List (Vec I)) (r s : Vec I) :
    powerSum 2 (r::s::xs) =
      ∑ u ∈ slots xs, ∑ v ∈ slots xs,
        if shiftKey u = shiftKey v then wt xs s u * wt xs r v else 0 := by
  classical
  let T := outcomes I xs.length
  let ys := r::s::xs
  have ev : ∀ f : Count I → ℝ, expectation unitC f ys 0 =
      ∑ z ∈ T, (∑ i, s i * (∑ k, r k * f (z + unitC i + unitC k))) * mass xs z := by
    intro f
    unfold ys
    rw [expectation,expectation,expand]
    rfl
  have E : powerSum 2 ys = expectation unitC (mass ys) ys 0 := by
    rw [expand]
    simp [powerSum,sq]
  have ev2 : ∀ x, mass ys x =
      ∑ w ∈ T, (∑ j, s j * (∑ l, r l * hit x (w + unitC j + unitC l))) * mass xs w :=
    fun x => ev (hit x)
  rw [E,ev]
  simp only [ev2,slots,sum_product,mul_sum,sum_mul]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  simp only [sameKey,wt,hit]
  split <;> ring

theorem collisionConvex (xs : List (Vec I)) (r s : Vec I) :
    powerSum 2 (r::s::xs) + powerSum 2 (s::r::xs) ≤
      powerSum 2 (r::r::xs) + powerSum 2 (s::s::xs) := by
  have p := groupPSD (slots xs) shiftKey (fun t => wt xs r t - wt xs s t)
  rw [← sub_nonneg]
  simp only [collisionExp,← sum_add_distrib,← sum_sub_distrib]
  refine p.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  split <;> ring

#print axioms collisionConvex
end Direct
end

noncomputable section
namespace Direct
open Finset
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

private lemma moveRow (x : Vec I) (left right : List (Vec I)) :
    powerSum 2 (left ++ (x::right)) = powerSum 2 (x::(left ++ right)) := by
  have move : ∀ f : Count I → ℝ, expectation unitC f (left ++ (x::right)) =
      expectation unitC (D unitC x f) (left ++ right) := by
    induction left with
    | nil => intro f; rfl
    | cons y l ih =>
      intro f
      rw [List.cons_append,expectation,ih,List.cons_append,expectation,commute]
  simp only [powerSum,List.length_append,List.length_cons,Nat.add_succ,mass,move]
  rfl

private def curve (r s : Vec I) (k l : ℕ) :=
  powerSum 2 (List.replicate k s ++ List.replicate l r)

private lemma bend (r s : Vec I) (k l : ℕ) :
    2 * curve r s (k+1) (l+1) ≤ curve r s k (l+2) + curve r s (k+2) l := by
  let tail := List.replicate k s ++ List.replicate l r
  have both : curve r s (k+1) (l+1) = powerSum 2 (r::s::tail) := by
    unfold curve
    rw [List.replicate_succ (n:=l),moveRow,List.replicate_succ (n:=k),List.cons_append]
  have first : curve r s k (l+2) = powerSum 2 (r::r::tail) := by
    unfold curve
    rw [List.replicate_succ (n:=l+1),moveRow,List.replicate_succ (n:=l)]
    exact moveRow r (r::List.replicate k s) (List.replicate l r)
  have second : curve r s (k+2) l = powerSum 2 (s::s::tail) := by
    unfold curve
    rw [List.replicate_succ (n:=k+1),List.replicate_succ (n:=k),List.cons_append,List.cons_append]
  have comm : powerSum 2 (s::r::tail) = powerSum 2 (r::s::tail) :=
    moveRow r [s] tail
  have convex := collisionConvex tail r s
  rw [comm] at convex
  rw [first,second,both,two_mul]
  exact convex

variable [Nonempty I]
/-- Any change to just the first row of an optimal common tuple strictly
increases the power sum. This also covers samples of size one. -/
theorem oneRowStrict {n : ℕ} {a : ℝ} (ha : 1 < a) {r s : Vec I}
    (hr : finiteBest (n+1) a r) (ls : Law s) (ne : s ≠ r) :
    powerSum a (List.replicate (n+1) r) < powerSum a (s :: List.replicate n r) := by
  let ys := s :: List.replicate n r
  have laws : ∀ x ∈ ys, Law x := List.forall_mem_cons.mpr ⟨ls,repLaw _ hr.1⟩
  have len : ys.length = n+1 := by simp [ys]
  obtain ⟨q,lq,le⟩ := allFinite ha laws
  rw [len] at le
  have eq := (compareFromSupport ha laws hr.1 (oneRowSupport ha hr ls)).2
  rw [len] at eq
  apply lt_of_le_of_ne ((hr.2 _ lq).trans le)
  intro h
  have same : renyiBits a ys = renyiBits a (List.replicate (n+1) r) := by
    unfold renyiBits
    rw [h]
  exact ne (eq.mp same s (List.mem_cons_self ..))

theorem collisionUnique {n : ℕ} {r s : Vec I}
    (hr : finiteBest (n+1) 2 r) (ls : Law s) (ne : s ≠ r) :
    powerSum 2 (List.replicate (n+1) r) < powerSum 2 (List.replicate (n+1) s) := by
  have step : ∀ k l : ℕ, k+l=n →
      curve r s k (l+1) < curve r s (k+1) l := by
    intro k
    induction k with
    | zero =>
      intro l hl
      rw [Nat.zero_add] at hl
      subst l
      exact oneRowStrict (by norm_num) hr ls ne
    | succ k ih =>
      intro l hl
      have h := ih (l+1) (by omega)
      linarith only [h,bend r s k l]
  have rise : ∀ k l : ℕ, k+l=n →
      curve r s 0 (n+1) < curve r s (k+1) l := by
    intro k
    induction k with
    | zero =>
      intro l hl
      rw [Nat.zero_add] at hl
      subst l
      exact step 0 n (Nat.zero_add _)
    | succ k ih =>
      intro l hl
      exact (ih (l+1) (by omega)).trans (step (k+1) l hl)
  simpa only [curve,List.replicate_zero,List.nil_append,List.append_nil] using rise n 0 rfl

#print axioms oneRowStrict
#print axioms collisionUnique
end Direct
end


namespace Direct
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma permLaw (σ : Equiv.Perm I) {r : Vec I} (lr : Law r) : Law (r ∘ σ) :=
  ⟨fun i => lr.1 (σ i), (Equiv.sum_comp σ r).trans lr.2⟩

lemma iidPerm (σ : Equiv.Perm I) (r : Vec I) (n : ℕ) (a : ℝ) :
    powerSum a (List.replicate n (r ∘ σ)) = powerSum a (List.replicate n r) := by
  have tot (e : Equiv.Perm I) (z : Count I) : total (z ∘ e) = total z := Equiv.sum_comp e z
  simp only [powerSum,List.length_replicate]
  symm
  refine sum_nbij' (fun z => z ∘ σ) (fun z => z ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact (memOut ..).mpr ((tot σ z).trans ((memOut ..).mp hz))
  · intro z hz
    exact (memOut ..).mpr ((tot σ.symm z).trans ((memOut ..).mp hz))
  · intro z _
    funext i
    simp
  · intro z _
    funext i
    simp
  intro z hz
  have p := (memOut ..).mp hz
  have m : mono (r ∘ σ) (z ∘ σ) = mono r z := Equiv.prod_comp σ fun i => r i ^ z i
  have f : fac (z ∘ σ) = fac z := Equiv.prod_comp σ fun i => ((z i).factorial:ℝ)
  rw [iidMass _ _ _ p,iidMass _ _ _ ((tot σ z).trans p),m,f]

variable [Nonempty I]
noncomputable def fair (I : Type) [Fintype I] : Vec I := fun _ => (Fintype.card I:ℝ)⁻¹

theorem collisionOptimalLaw (n : ℕ) {q : Vec I} :
    finiteBest (n+1) 2 q ↔ q = fair I := by
  have uniq : ∀ r : Vec I, finiteBest (n+1) 2 r → r = fair I := by
    intro r hr
    have same : ∀ σ : Equiv.Perm I, r ∘ σ = r := by
      intro σ
      by_contra ne
      exact (collisionUnique hr (permLaw σ hr.1) ne).ne (iidPerm σ r (n+1) 2).symm
    funext i
    have eq : ∀ j, r j = r i := by
      intro j
      simpa using congrFun (same (Equiv.swap i j)) i
    have val : (Fintype.card I:ℝ) * r i = 1 := by
      calc
        _ = ∑ _j : I, r i := by rw [sum_const,card_univ,nsmul_eq_mul]
        _ = ∑ j : I, r j := sum_congr rfl fun j _ => (eq j).symm
        _ = 1 := hr.1.2
    have pos : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    change r i = (Fintype.card I:ℝ)⁻¹
    apply mul_left_cancel₀ pos.ne'
    rw [mul_inv_cancel₀ pos.ne']
    exact val
  refine ⟨uniq q,fun h => ?_⟩
  obtain ⟨r,hr⟩ := finiteAttained (I:=I) (n+1) (by norm_num : (1:ℝ)<2)
  rwa [h, ← uniq r hr]

#print axioms iidPerm
#print axioms collisionOptimalLaw
end Direct

namespace Direct
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Uniform laws uniquely maximize the entropy in bits at order two,
including for heterogeneous inputs. -/
theorem collisionBits (xs : List (Vec I)) (len : 0 < xs.length)
    (law : ∀ x ∈ xs, Law x) :
    let ys := List.replicate xs.length (fair I)
    renyiBits 2 xs ≤ renyiBits 2 ys ∧ (renyiBits 2 xs = renyiBits 2 ys ↔ xs = ys) := by
  let ys := List.replicate xs.length (fair I)
  have ha : (1:ℝ)<2 := by norm_num
  have canon : ∀ q : Vec I, finiteBest xs.length 2 q ↔ q = fair I := by
    intro q
    rw [← Nat.succ_pred_eq_of_pos len]
    exact collisionOptimalLaw _
  have bestU := (canon (fair I)).mpr rfl
  have ly : ∀ x ∈ ys, Law x := repLaw xs.length bestU.1
  have gl : ∀ zs : List (Vec I), zs.length = xs.length → (∀ z ∈ zs, Law z) →
      powerSum 2 ys ≤ powerSum 2 zs := by
    intro zs sz laws
    obtain ⟨r,lr,cmp⟩ := allFinite ha laws
    rw [sz] at cmp
    exact (bestU.2 r lr).trans cmp
  have le := gl xs rfl law
  by_cases eq : xs = ys
  · change renyiBits 2 xs ≤ renyiBits 2 ys ∧ (renyiBits 2 xs = renyiBits 2 ys ↔ xs = ys)
    rw [eq]
    simp
  have lt : powerSum 2 ys < powerSum 2 xs := by
    apply lt_of_le_of_ne le
    intro tie
    obtain ⟨r,hr,_,e⟩ := (allFiniteMaximizers xs ha len law).mp
      (fun zs sz lz => tie.symm.trans_le (gl zs sz lz))
    rw [(canon r).mp hr] at e
    exact eq e
  have strict : renyiBits 2 xs < renyiBits 2 ys :=
    div_lt_div_of_pos_right
      (neg_lt_neg (Real.log_lt_log (powerPos ly 2) lt))
      (mul_pos (sub_pos.mpr ha) (Real.log_pos ha))
  exact ⟨strict.le,iff_of_false strict.ne eq⟩
#print axioms collisionBits
end Direct
open Finset
noncomputable section
namespace Cube
set_option maxHeartbeats 1500000


lemma vand (a b n : ℕ) (hn : a ≤ n) :
    ∑ j ∈ range (n+1), a.choose j * b.choose j = (b+a).choose a := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => b.choose i * a.choose j)]
  rw [← sum_subset (show range (a+1) ⊆ range (n+1) from range_mono (by omega))
    (f:=fun j => a.choose j * b.choose j) (by
      intro j _ hj
      simp only [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega : a < j),zero_mul])]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  rw [Nat.choose_symm (by omega : j ≤ a),mul_comm]

lemma inner (k l d : ℕ) (hd : d ≤ k+l) :
    (∑ j ∈ range (k+l+1), k.choose j * l.choose j * j.choose d) =
      k.choose d * (k+l-d).choose k := by
  rw [show k+l+1 = d+(k+l-d+1) by omega,sum_range_add]
  have z : ∑ j ∈ range d, k.choose j*l.choose j*j.choose d = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj),mul_zero]
  rw [z,zero_add]
  by_cases h : l < d
  · rw [Nat.choose_eq_zero_of_lt (by omega : k+l-d < k),mul_zero]
    apply sum_eq_zero
    intro j _
    rw [Nat.choose_eq_zero_of_lt (by omega : l < d+j),mul_zero,zero_mul]
  by_cases e : k < d
  · rw [Nat.choose_eq_zero_of_lt e,zero_mul]
    apply sum_eq_zero
    intro j _
    rw [Nat.choose_eq_zero_of_lt (by omega : k < d+j),zero_mul,zero_mul]
  conv_rhs =>
    rw [← Nat.choose_symm (by omega : k ≤ k+l-d),show k+l-d-k=l-d by omega,
      show k+l-d = (k-d)+l by omega,Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k-d).choose i * l.choose j),mul_sum]
  rw [← sum_subset (show range (l-d+1) ⊆ range (k+l-d+1) from range_mono (by omega))
    (f:=fun j => k.choose (d+j) * l.choose (d+j) * (d+j).choose d) (by
      intro j _ hj
      simp only [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega : l < d+j),mul_zero,zero_mul])]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  rw [mul_right_comm (k.choose _),Nat.choose_mul (by omega : d ≤ d+j),
    Nat.add_sub_cancel_left,mul_assoc,show l-d-j=l-(d+j) by omega,
    Nat.choose_symm (by omega : d+j ≤ l)]

lemma cubeIdentity (k l : ℕ) :
    ∑ j ∈ range (k+l+1), k.choose j * l.choose j * (k+l+j).choose j =
      (k+l).choose k ^ 2 := by
  have e : ∀ j, (k+l+j).choose j =
      ∑ d ∈ range (k+l+1), (k+l).choose d * j.choose d := by
    intro j
    rw [vand _ _ _ le_rfl,add_comm j,Nat.choose_symm_add]
  simp_rw [e,mul_sum]
  rw [sum_comm, sq]
  conv_rhs =>
    lhs
    rw [add_comm k l,← vand k l (k+l) (by omega)]
  rw [sum_mul]
  apply sum_congr rfl
  intro d hd
  simp only [mem_range] at hd
  have eq : (k+l).choose d * (k+l-d).choose k = (k+l).choose k * l.choose d := by
    by_cases h : d ≤ l
    · rw [← Nat.choose_symm (by omega : k ≤ k+l-d),show k+l-d-k=l-d by omega,
          ← Nat.choose_mul h,Nat.choose_symm_add]
    rw [Nat.choose_eq_zero_of_lt (by omega : k+l-d < k),
      Nat.choose_eq_zero_of_lt (by omega : l < d),mul_zero,mul_zero]
  simp_rw [show ∀ j, k.choose j*l.choose j*((k+l).choose d*j.choose d) =
    (k+l).choose d*(k.choose j*l.choose j*j.choose d) from fun _ => by ring]
  rw [← mul_sum,inner k l d (by omega),mul_left_comm,eq]
  ring
#print axioms cubeIdentity


def term (a b : ℝ) (n k : ℕ) := a^k * b^(n-k) * (n.choose k:ℝ)

lemma mean (a b : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), term a b n k * (b*k-a*(n-k:ℝ)) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sub_eq_zero,sum_range_succ',sum_range_succ]
  simp only [Nat.cast_zero,mul_zero,sub_self,add_zero]
  apply sum_congr rfl
  intro i hi
  have h : i < n := mem_range.mp hi
  have e : (n.choose (i+1):ℝ)*((i:ℝ)+1) = (n.choose i:ℝ)*((n:ℝ)-i) := by
    rw [← Nat.cast_sub h.le]
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold term
  rw [show n-i = n-(i+1)+1 by omega,pow_succ,pow_succ,Nat.cast_succ]
  linear_combination a^i * b^(n-(i+1)) * a * b * e

def coef (h j : ℕ) : ℝ :=
  ((h+j).factorial:ℝ) / (((h-2*j).factorial:ℝ)*(j.factorial:ℝ)^3)
def row (x y : ℝ) (h j : ℕ) : ℝ :=
  coef h j * (x^3*y^3)^j * (x^3+y^3)^(h-2*j)
def part (x y : ℝ) (h j k : ℕ) : ℝ :=
  (h.choose k:ℝ) * k.choose j * (h-k).choose j * (h+j).choose j *
  (x^3)^k * (y^3)^(h-k)
lemma chooseFac {n k : ℕ} (hk : k ≤ n) :
    (n.choose k:ℝ) = (n.factorial:ℝ) / ((k.factorial:ℝ)*((n-k).factorial:ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

lemma shift (x y : ℝ) (h j k : ℕ) (hk : k+2*j ≤ h) :
    part x y h j (j+k) =
      coef h j * (x^3*y^3)^j * term (x^3) (y^3) (h-2*j) k := by
  unfold part coef term
  rw [chooseFac (by omega : j+k ≤ h), chooseFac (by omega : j ≤ j+k),
    chooseFac (by omega : j ≤ h-(j+k)), chooseFac (by omega : j ≤ h+j),
    chooseFac (by omega : k ≤ h-2*j),show h+j-j=h by omega,show j+k-j=k by omega,
    show h-(j+k)-j=h-2*j-k by omega]
  rw [pow_add,show (y^3)^(h-(j+k)) = (y^3)^j * (y^3)^(h-2*j-k) by
    rw [← pow_add,show j+(h-2*j-k)=h-(j+k) by omega],mul_pow]
  field_simp


def bal (x y : ℝ) (h k : ℕ) := y*k-x*((h:ℝ)-k)
def drift (x y : ℝ) (h j : ℕ) := (h:ℝ)*x*y-j*(x^2+x*y+y^2)

lemma rowSum (x y : ℝ) (h j : ℕ) (hj : 2*j ≤ h) :
    (x^3+y^3) * (∑ k ∈ range (h+1), part x y h j k * bal x y h k) =
      (x^2-y^2) * (row x y h j * drift x y h j) := by
  let n := h-2*j
  have hn : (n:ℝ) = h-2*(j:ℝ) := by
    unfold n
    rw [Nat.cast_sub hj]
    push_cast
    rfl
  let A := coef h j * (x^3*y^3)^j
  let f := fun k => part x y h j k * bal x y h k
  have cut : ∑ k ∈ range (h+1), f k = ∑ k ∈ range (n+1), f (j+k) := by
    rw [← sum_subset (show range (j+(n+1)) ⊆ range (h+1) from range_mono (by omega))
      (f:=f) (by
        intro k hm hk
        simp only [mem_range] at hk hm
        simp [f,part,Nat.choose_eq_zero_of_lt (by omega : h-k<j)])]
    rw [sum_range_add]
    have z : ∑ k ∈ range j, f k = 0 := by
      apply sum_eq_zero
      intro k hk
      simp [f,part,Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
    rw [z,zero_add]
  change (x^3+y^3) * (∑ k ∈ range (h+1), f k) = _
  rw [cut,mul_sum]
  have E : ∀ k ∈ range (n+1), (x^3+y^3)*f (j+k) =
      ((x^2-y^2)*A*drift x y h j)*term (x^3) (y^3) n k +
      ((x+y)*A)*(term (x^3) (y^3) n k * (y^3*k-x^3*((n:ℝ)-k))) := by
    intro k hk
    simp only [mem_range] at hk
    unfold f
    rw [shift x y h j k (by omega)]
    change (x^3+y^3)*(A*term (x^3) (y^3) n k * bal x y h (j+k)) = _
    unfold bal drift
    rw [Nat.cast_add,hn]
    ring
  rw [sum_congr rfl E,sum_add_distrib,← mul_sum,← mul_sum,mean,mul_zero,add_zero]
  have e : ∑ k ∈ range (n+1), term (x^3) (y^3) n k = (x^3+y^3)^n :=
    (add_pow _ _ _).symm
  rw [e]
  unfold row A n
  ring

def cub (x y : ℝ) (h k : ℕ) := (h.choose k:ℝ)^3 * (x^3)^k * (y^3)^(h-k)
lemma colSum (x y : ℝ) (h k : ℕ) (hk : k ≤ h) :
    ∑ j ∈ range (h/2+1), part x y h j k = cub x y h k := by
  have E := cubeIdentity k (h-k)
  rw [Nat.add_sub_of_le hk] at E
  have F : (∑ j ∈ range (h+1), (k.choose j:ℝ) * (h-k).choose j * (h+j).choose j) =
      (h.choose k:ℝ)^2 := by exact_mod_cast E
  rw [sum_subset (show range (h/2+1) ⊆ range (h+1) from range_mono (by omega))
    (f:=fun j => part x y h j k) (by
      intro j _ hj
      simp only [mem_range] at hj
      by_cases e : k < j
      · simp [part,Nat.choose_eq_zero_of_lt e]
      simp [part,Nat.choose_eq_zero_of_lt (by omega : h-k < j)])]
  unfold part cub
  simp_rw [← sum_mul,mul_assoc (h.choose k:ℝ)]
  rw [← mul_sum,F]
  ring


def loss (x y h j : ℝ) :=
  (x^3+y^3)^2*j^3 - (x^3*y^3)*(h-2*j)*(h-2*j-1)*(h+j+1)
lemma recStep (x y : ℝ) (h j : ℕ) (hj : j < h/2) :
    (x^3+y^3)^2 * ((j:ℝ)+1)^3 * row x y h (j+1) =
      (x^3*y^3)*((h:ℝ)-2*j)*(h-2*(j:ℝ)-1)*(h+(j:ℝ)+1) * row x y h j := by
  let n := h-2*(j+1)
  have H : h-2*(j:ℝ) = (n:ℝ)+1+1 := by
    have H : h = n+1+1+2*j := by omega
    have e : (h:ℝ) = n+1+1+2*(j:ℝ) := by exact_mod_cast H
    linarith
  unfold row coef
  rw [show h-2*j=n+1+1 by omega,show h-2*(j+1)=n by rfl,← add_assoc h j 1,
    Nat.factorial_succ (h+j),Nat.factorial_succ (n+1),Nat.factorial_succ n,
    Nat.factorial_succ j,H,add_sub_cancel_right,pow_succ (x^3*y^3) j,
    pow_succ (x^3+y^3) (n+1),pow_succ (x^3+y^3) n]
  push_cast
  field_simp

lemma lossZero (x y : ℝ) (h : ℕ) :
    ∑ j ∈ range (h/2+1), row x y h j * loss x y h j = 0 := by
  let f := fun j : ℕ => (x^3+y^3)^2*(j:ℝ)^3*row x y h j
  let g := fun j : ℕ => x^3*y^3*((h:ℝ)-2*j)*(h-2*(j:ℝ)-1)*(h+(j:ℝ)+1)*row x y h j
  have tail : g (h/2) = 0 := by
    have e : h=2*(h/2) ∨ h=2*(h/2)+1 := by omega
    have v : (h:ℝ)=2*((h/2:ℕ):ℝ) ∨ (h:ℝ)=2*((h/2:ℕ):ℝ)+1 := by exact_mod_cast e
    unfold g
    rcases v with v|v <;> rw [v] <;> ring
  have first : f 0 = 0 := by simp [f]
  have eq : ∀ j : ℕ, row x y h j * loss x y h j = f j - g j := by
    intro j; unfold f g loss; ring
  simp_rw [eq]
  rw [sum_sub_distrib,sub_eq_zero,sum_range_succ',sum_range_succ,first,tail,add_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  unfold f g
  rw [Nat.cast_succ]
  exact recStep x y h j (mem_range.mp hj)


def factor (x y h : ℝ) :=
  3*(x^3-y^3)^2*(h*x*y)^2+3*(x^3*y^3)*h^2*(x^2+x*y+y^2)^2

lemma square (x y : ℝ) (h j : ℕ) :
    (x^2+x*y+y^2)^3 * loss x y h j + factor x y h * drift x y h j =
      (x^3-y^3)^2 * (drift x y h j)^2 * ((x^2+x*y+y^2)*j+2*h*x*y) +
      (x^2+x*y+y^2)^3 * (x^3*y^3) * ((h:ℝ)-2*j)*(3*j+1) := by
  unfold loss factor drift
  ring

lemma gain {x y : ℝ} (hx : 0<x) (hy : 0<y) {h : ℕ} (hh : 0<h) :
    0 < ∑ j ∈ range (h/2+1), row x y h j * drift x y h j := by
  have hreal : (0:ℝ) < h := by exact_mod_cast hh
  have e : 0 < ∑ j ∈ range (h/2+1),
      ((x^2+x*y+y^2)^3*(row x y h j*loss x y h j) +
      factor x y h * (row x y h j * drift x y h j)) := by
    have trans : ∀ j : ℕ,
        (x^2+x*y+y^2)^3*(row x y h j*loss x y h j) +
        factor x y h * (row x y h j * drift x y h j) =
        row x y h j*((x^2+x*y+y^2)^3*loss x y h j+factor x y h*drift x y h j) :=
      fun _ => by ring
    simp_rw [trans,square]
    apply sum_pos'
    · intro j hj
      have h2 : 2*(j:ℝ) ≤ h := by
        rw [mem_range] at hj
        exact_mod_cast (show 2*j ≤ h by omega)
      have hz := sub_nonneg.mpr h2
      unfold row coef
      positivity
    · refine ⟨0,mem_range.mpr (Nat.succ_pos _),?_⟩
      simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
      unfold row coef
      positivity
  rw [sum_add_distrib,← mul_sum,← mul_sum,lossZero,mul_zero,zero_add] at e
  exact pos_of_mul_pos_right e (by unfold factor; positivity)

def score (x y : ℝ) (h : ℕ) := ∑ k ∈ range (h+1), cub x y h k * bal x y h k

theorem binomialSign {x y : ℝ} (hxy : y<x) (hy : 0<y) {h : ℕ} (hh : 0<h) :
    0 < score x y h := by
  have hx := hy.trans hxy
  have b : 0<x^2-y^2 := by nlinarith
  have a : 0<x^3+y^3 := by positivity
  apply pos_of_mul_pos_right _ a.le
  have e : score x y h =
      ∑ j ∈ range (h/2+1), ∑ k ∈ range (h+1), part x y h j k * bal x y h k := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [← sum_mul,colSum x y h k (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [e,mul_sum,sum_congr rfl (fun j hj => rowSum x y h j
    (by rw [mem_range] at hj; omega)),← mul_sum]
  exact mul_pos b (gain hx hy hh)
#print axioms binomialSign


open Direct
variable {I : Type} [Fintype I] [DecidableEq I]

def changePair (i j : I) (z : Count I) (k l : ℕ) : Count I :=
  fun b => if b=i then k else if b=j then l else z b

lemma totalPair {i j : I} (ne : i ≠ j) (z : Count I) (k l : ℕ)
    (e : k+l=z i+z j) : total (changePair i j z k l) = total z := by
  let F : Finset I := univ.erase i
  have hj : j ∈ F := mem_erase.mpr ⟨ne.symm,mem_univ j⟩
  unfold total
  rw [← add_sum_erase univ (changePair i j z k l) (mem_univ i),
    ← add_sum_erase F _ hj,← add_sum_erase univ z (mem_univ i),
    ← add_sum_erase F z hj,← add_assoc,← add_assoc]
  congr 1
  · simpa [changePair,ne.symm] using e
  apply sum_congr rfl
  intro b hb
  simp only [F,mem_erase] at hb
  simp [changePair,hb.1,hb.2.1]

lemma groupPair {i j : I} (ne : i ≠ j) (h : ℕ) (f : Count I → ℝ) :
    ∑ z ∈ outcomes I h, f z =
      ∑ z ∈ (outcomes I h).filter (fun z => z i=0),
        ∑ k ∈ range (z j+1), f (changePair i j z k (z j-k)) := by
  rw [sum_sigma']
  let forth := fun z : Count I => (⟨changePair i j z 0 (z i+z j),z i⟩ : Σ _ : Count I, ℕ)
  let back := fun p : (Σ _ : Count I, ℕ) =>
    changePair i j p.1 p.2 (p.1 j - p.2)
  refine sum_nbij' forth back ?_ ?_ ?_ ?_ ?_
  · intro z hz
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨(memOut ..).mpr ((totalPair ne z 0 (z i+z j)
      (zero_add _)).trans ((memOut ..).mp hz)), by simp [forth,changePair]⟩,?_⟩
    simp [forth,changePair,ne.symm]
  · rintro ⟨z,k⟩ hz
    obtain ⟨m,t⟩ := mem_sigma.mp hz
    obtain ⟨mz,e⟩ := mem_filter.mp m
    change z i = 0 at e
    change k ∈ range (z j+1) at t
    rw [mem_range] at t
    exact (memOut ..).mpr ((totalPair ne z k (z j-k) (by omega)).trans ((memOut ..).mp mz))
  · intro z _
    funext b
    by_cases bi : b=i
    · simp [forth,back,changePair,bi]
    by_cases bj : b=j <;> simp [forth,back,changePair,bi,bj,ne.symm]
  · rintro ⟨z,k⟩ hz
    obtain ⟨m,t⟩ := mem_sigma.mp hz
    have e : z i = 0 := (mem_filter.mp m).2
    change k ∈ range (z j+1) at t
    rw [mem_range] at t
    apply Sigma.ext
    · funext b
      by_cases bi : b=i
      · simp [forth,changePair,bi,e]
      by_cases bj : b=j
      · simp [forth,back,changePair,bj,ne.symm,Nat.add_sub_of_le (show k ≤ z j by omega)]
      simp [forth,back,changePair,bi,bj]
    · simp [forth,back,changePair]
  intro z _
  congr 1
  funext b
  by_cases bi : b=i
  · simp [forth,changePair,bi]
  by_cases bj : b=j <;> simp [forth,changePair,bi,bj,ne.symm]

def outside (r : Vec I) (i j : I) (z : Count I) (h : ℕ) :=
  (h.factorial:ℝ) * (∏ b ∈ (univ.erase i).erase j, r b ^ z b) /
    ((∏ b ∈ (univ.erase i).erase j, ((z b).factorial:ℝ))*((z j).factorial:ℝ))

lemma pairFormula {i j : I} (ne : i ≠ j) (r : Vec I) (z : Count I)
    (h k : ℕ) (hk : k ≤ z j) :
    let w := changePair i j z k (z j-k)
    (h.factorial:ℝ)*mono r w/fac w =
      outside r i j z h * ( (z j).choose k:ℝ) * (r i)^k * (r j)^(z j-k) := by
  let F := univ.erase i
  have hj : j ∈ F := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  let w := changePair i j z k (z j-k)
  have g : ∀ f : I → ℕ → ℝ, (∏ b, f b (w b)) =
      f i k * (f j (z j-k) * ∏ b ∈ F.erase j, f b (z b)) := by
    intro f
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase F _ hj]
    have a : w i = k := by simp [w,changePair]
    have b : w j = z j-k := by simp [w,changePair,ne.symm]
    rw [a,b]
    congr 2
    apply prod_congr rfl
    intro u hu
    simp only [F,mem_erase] at hu
    simp [w,changePair,hu.1,hu.2.1]
  dsimp only
  unfold mono fac outside
  rw [g (fun b n => r b ^ n),g (fun _ n => (n.factorial:ℝ)),chooseFac hk]
  unfold F
  have p : 0 < ∏ b ∈ (univ.erase i).erase j, ((z b).factorial:ℝ) :=
    prod_pos fun _ _ => by positivity
  field_simp

def diff (r : Vec I) (i j : I) (z : Count I) : ℝ := r j*z i-r i*z j
lemma strictPair {r : Vec I} (pr : ∀ i, 0<r i) {i j : I} (lt : r j < r i)
    {h : ℕ} (hh : 0<h) :
    0 < ∑ z ∈ outcomes I h,
      ((h.factorial:ℝ)*mono r z/fac z)^3 * diff r i j z := by
  have ne : i ≠ j := fun e => lt.ne (congrArg r e.symm)
  let S := (outcomes I h).filter fun z => z i=0
  rw [groupPair ne]
  have e : ∀ z : Count I,
      (∑ k ∈ range (z j+1), ((h.factorial:ℝ)*mono r (changePair i j z k (z j-k)) /
        fac (changePair i j z k (z j-k)))^3 * diff r i j (changePair i j z k (z j-k))) =
        outside r i j z h ^ 3 * score (r i) (r j) (z j) := by
    intro z
    unfold score
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have p := Nat.le_of_lt_succ (mem_range.mp hk)
    have id : diff r i j (changePair i j z k (z j-k)) = bal (r i) (r j) (z j) k := by
      simp [diff,changePair,ne.symm,bal,Nat.cast_sub p]
    have t := pairFormula ne r z h k p
    dsimp only at t
    rw [id,t]
    unfold cub
    simp only [mul_pow,← pow_mul]
    rw [Nat.mul_comm k 3,Nat.mul_comm (z j-k) 3]
    ring
  simp_rw [e]
  have pos (z : Count I) : 0 < outside r i j z h := by
    unfold outside
    exact div_pos (mul_pos (by positivity) (prod_pos fun i _ => pow_pos (pr i) _))
      (mul_pos (prod_pos fun _ _ => by positivity) (by positivity))
  apply sum_pos'
  · intro z _
    by_cases t : z j=0
    · simp [t,score,bal]
    exact (mul_pos (pow_pos (pos z) _) (binomialSign lt (pr j) (Nat.pos_of_ne_zero t))).le
  let w : Count I := fun b => if b=j then h else 0
  have m : w ∈ S := mem_filter.mpr ⟨(memOut ..).mpr (by simp [total,w]), by simp [w,ne]⟩
  exact ⟨w,m,mul_pos (pow_pos (pos w) _) (binomialSign lt (pr j) (by simp [w,hh]))⟩
#print axioms strictPair


end Cube
end

noncomputable section
namespace Direct
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1500000

def forceSymbol (i : I) : Vec I := fun j => if j=i then 1 else 0

lemma forcedAtom (i : I) (r : Vec I) {n : ℕ} {z : Count I} (hz : total z = n+1) :
    ((n:ℝ)+1) * r i * mass (forceSymbol i :: List.replicate n r) z =
      (z i:ℝ) * mass (List.replicate (n+1) r) z := by
  have e : mass (forceSymbol i :: List.replicate n r) z =
      diag unitC r (hit z) n (unitC i) := by
    unfold mass
    rw [expectation,pull]
    simp [D,forceSymbol,iidEval]
  rw [e,iidMass _ _ _ hz]
  by_cases hi : z i = 0
  · rw [impossible r z (unitC i) i (by simp [unitC,hi]) n, hi]
    simp
  obtain ⟨u,hu⟩ : ∃ u, z = u+unitC i := by
    refine ⟨z-unitC i,?_⟩
    symm
    funext j
    change z j - unitC i j + unitC i j = z j
    apply Nat.sub_add_cancel
    by_cases je : j=i
    · subst j; simp [unitC];omega
    simp [unitC,je]
  subst z
  rw [increment] at hz
  have d := iidFormula r u (unitC i) n (Nat.succ.inj hz)
  rw [add_comm (unitC i) u] at d
  rw [d,monoStep,facStep,Nat.factorial_succ]
  simp only [Pi.add_apply,unitC,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  have p := facPos u
  field_simp

variable [Nonempty I]
/-- The power tilt at any finite-order optimum preserves each expected count. -/
theorem tiltedCenter {r : Vec I} {n : ℕ} {a : ℝ} (ha : 1<a)
    (hr : finiteBest (n+1) a r) (i : I) :
    ∑ z ∈ outcomes I (n+1), mass (List.replicate (n+1) r) z ^ a *
      ((z i:ℝ)-((n:ℝ)+1)*r i) = 0 := by
  let M := mass (List.replicate (n+1) r)
  let T := outcomes I (n+1)
  let F := fun j => ∑ z ∈ T, M z ^ a * ((z j:ℝ)-((n:ℝ)+1)*r j)
  have pos : ∀ j, 0 ≤ F j := by
    intro j
    have law : Law (forceSymbol j) :=
      ⟨by intro k; simp [forceSymbol];split <;> norm_num,by simp [forceSymbol]⟩
    have s := oneRowSupport ha hr law
    unfold supportValue at s
    simp only [List.length_cons,List.length_replicate] at s
    have c := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (hr.1.1 j)) s
    rw [mul_sum] at c
    apply c.trans
    apply le_of_eq
    apply sum_congr rfl
    intro z hz
    have t := (memOut ..).mp hz
    have p := massPos (finiteBestFull ha hr) t
    have id := forcedAtom j r t
    unfold M
    rw [Real.rpow_sub_one p.ne']
    field_simp
    linear_combination id
  have totalF : ∑ j, F j = 0 := by
    unfold F
    rw [sum_comm]
    apply sum_eq_zero
    intro z hz
    have t : ∑ j, z j = n+1 := (memOut ..).mp hz
    rw [← mul_sum,sum_sub_distrib,← mul_sum,hr.1.2,← Nat.cast_sum,t]
    simp
  exact le_antisymm ((single_le_sum (f:=F) (fun j _ => pos j) (mem_univ i)).trans_eq totalF) (pos i)

theorem thirdOptimalLaw (n : ℕ) {q : Vec I} :
    finiteBest (n+1) 3 q ↔ q = fair I := by
  have ha : (1:ℝ)<3 := by norm_num
  have uniq : ∀ r : Vec I, finiteBest (n+1) 3 r → r = fair I := by
    intro r hr
    have pr := finiteBestFull ha hr
    have ge : ∀ i j, r i ≤ r j := by
      intro i j
      by_contra! h
      have g := Cube.strictPair pr h (Nat.succ_pos n)
      have e := tiltedCenter ha hr i
      have f := tiltedCenter ha hr j
      have eq : ∑ z ∈ outcomes I (n+1),
          ((((n+1).factorial:ℝ)*mono r z/fac z)^3 * Cube.diff r i j z) = 0 := by
        have zero := congrArg₂ (fun a b : ℝ => r j * a - r i * b) e f
        rw [mul_zero,mul_zero,sub_zero, mul_sum,mul_sum,← sum_sub_distrib] at zero
        refine Eq.trans (sum_congr rfl ?_) zero
        intro z hz
        rw [iidMass _ _ _ ((memOut ..).mp hz)]
        unfold Cube.diff
        rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        ring
      exact g.ne' eq
    funext i
    have val : (Fintype.card I:ℝ) * r i = 1 := by
      calc
        _ = ∑ _j : I, r i := by rw [sum_const,card_univ,nsmul_eq_mul]
        _ = ∑ j : I, r j := sum_congr rfl fun j _ => (ge i j).antisymm (ge j i)
        _ = 1 := hr.1.2
    have p : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    change r i = (Fintype.card I:ℝ)⁻¹
    apply mul_left_cancel₀ p.ne'
    rw [mul_inv_cancel₀ p.ne']
    exact val
  refine ⟨uniq q,fun h => ?_⟩
  obtain ⟨r,hr⟩ := finiteAttained (I:=I) (n+1) ha
  rwa [h, ← uniq r hr]
#print axioms forcedAtom
#print axioms tiltedCenter
#print axioms thirdOptimalLaw


theorem thirdBits (xs : List (Vec I)) (len : 0 < xs.length)
    (law : ∀ x ∈ xs, Law x) :
    let ys := List.replicate xs.length (fair I)
    renyiBits 3 xs ≤ renyiBits 3 ys ∧ (renyiBits 3 xs = renyiBits 3 ys ↔ xs = ys) := by
  let ys := List.replicate xs.length (fair I)
  have ha : (1:ℝ)<3 := by norm_num
  have canon : ∀ q : Vec I, finiteBest xs.length 3 q ↔ q = fair I := by
    intro q
    rw [← Nat.succ_pred_eq_of_pos len]
    exact thirdOptimalLaw _
  have bestU := (canon (fair I)).mpr rfl
  have ly : ∀ x ∈ ys, Law x := repLaw xs.length bestU.1
  have gl : ∀ zs : List (Vec I), zs.length = xs.length → (∀ z ∈ zs, Law z) →
      powerSum 3 ys ≤ powerSum 3 zs := by
    intro zs sz laws
    obtain ⟨r,lr,cmp⟩ := allFinite ha laws
    rw [sz] at cmp
    exact (bestU.2 r lr).trans cmp
  have le := gl xs rfl law
  by_cases eq : xs = ys
  · change renyiBits 3 xs ≤ renyiBits 3 ys ∧ (renyiBits 3 xs = renyiBits 3 ys ↔ xs = ys)
    rw [eq]
    simp
  have lt : powerSum 3 ys < powerSum 3 xs := by
    apply lt_of_le_of_ne le
    intro tie
    obtain ⟨r,hr,_,e⟩ := (allFiniteMaximizers xs ha len law).mp
      (fun zs sz lz => tie.symm.trans_le (gl zs sz lz))
    rw [(canon r).mp hr] at e
    exact eq e
  have strict : renyiBits 3 xs < renyiBits 3 ys :=
    div_lt_div_of_pos_right
      (neg_lt_neg (Real.log_lt_log (powerPos ly 3) lt))
      (mul_pos (sub_pos.mpr ha) (Real.log_pos (by norm_num : (1:ℝ)<2)))
  exact ⟨strict.le,iff_of_false strict.ne eq⟩
#print axioms thirdBits
end Direct
end

/-! Uniform windows for all finite alphabets of a fixed sample size. -/
noncomputable section
namespace Window
open Finset Filter Topology
set_option maxHeartbeats 1500000

def sec (a t : ℝ) : ℝ := if t=1 then a else (1-t^a)/(1-t)

lemma secBounds {a t : ℝ} (ha : 1<a) (ht : 0<t) :
    min a (a*t^(a-1)) ≤ sec a t ∧ sec a t ≤ max a (a*t^(a-1)) := by
  by_cases e : t=1
  · subst t; simp [sec]
  have v := Direct.pow_tangent ht.le ha e
  have w := Direct.strict_tangent (show (0:ℝ) ≤ 1 by norm_num) ht ha (Ne.symm e)
  rw [Real.one_rpow] at w
  rw [sec,ite_eq_right e]
  rcases lt_or_gt_of_ne e with h|h
  · exact ⟨(min_le_right ..).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)),
      ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)).trans (le_max_left ..)⟩
  · exact ⟨(min_le_left ..).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)),
      ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)).trans (le_max_right ..)⟩

lemma secCont {a t : ℝ} (ha : 1<a) :
    ContinuousAt (fun p : ℝ × ℝ => sec p.1 p.2) (a,t) := by
  by_cases e : t=1
  · subst t
    let g := fun p : ℝ × ℝ => p.1*p.2^(p.1-1)
    have cg : ContinuousAt g (a,1) := continuousAt_fst.mul
      (continuousAt_snd.rpow (continuousAt_fst.sub continuousAt_const) (Or.inl one_ne_zero))
    have c := continuousAt_fst (p:=(a,(1:ℝ)))
    have b : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,1),
        min p.1 (g p) ≤ sec p.1 p.2 ∧ sec p.1 p.2 ≤ max p.1 (g p) := by
      filter_upwards [c.eventually (lt_mem_nhds ha),
        (continuousAt_snd (p:=(a,(1:ℝ)))).eventually (lt_mem_nhds zero_lt_one)]
        with p hp ht using secBounds hp ht
    have left : Tendsto (fun p => min p.1 (g p)) (𝓝 (a,1)) (𝓝 a) := by
      simpa [g] using (c.min cg)
    have right : Tendsto (fun p => max p.1 (g p)) (𝓝 (a,1)) (𝓝 a) := by
      simpa [g] using (c.max cg)
    have u := tendsto_of_tendsto_of_tendsto_of_le_of_le' left right (b.mono fun _ h => h.1)
      (b.mono fun _ h => h.2)
    unfold ContinuousAt
    simpa only [sec,ite_true] using u
  have c : ContinuousAt (fun p : ℝ × ℝ => (1-p.2^p.1)/(1-p.2)) (a,t) :=
    (continuousAt_const.sub (continuousAt_snd.rpow continuousAt_fst
       (Or.inr (zero_lt_one.trans ha)))).div (continuousAt_const.sub continuousAt_snd)
       (sub_ne_zero.mpr (Ne.symm e))
  apply c.congr
  filter_upwards [(continuousAt_snd (p:=(a,t))).eventually (eventually_ne_nhds e)] with p hp
  exact (ite_eq_right hp).symm

def wt (a t : ℝ) (h k : ℕ) : ℝ := ((h.choose k:ℝ)*t^(h-k)) ^ a
def bias (a t : ℝ) (h : ℕ) := ∑ k ∈ range (h+1), wt a t h k * Cube.bal 1 t h k
def slope (h : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ k ∈ range (h+1), (h.choose k:ℝ)^p.1 *
    (-(sec p.1 (p.2^(h-k)) * ∑ i ∈ range (h-k), p.2^i) * Cube.bal 1 1 h k -
      k * (p.2^(h-k))^p.1)

lemma cont (h : ℕ) {a t : ℝ} (ha : 1<a) : ContinuousAt (slope h) (a,t) := by
  have x := continuousAt_fst (p:=(a,t))
  have y := continuousAt_snd (p:=(a,t))
  unfold slope ContinuousAt
  apply tendsto_finsetSum
  intro k _
  have c := (secCont (t:=t^(h-k)) ha).comp
    (f:=fun p : ℝ × ℝ => (p.1,p.2^(h-k))) (x.prodMk (y.pow _))
  exact (continuousAt_const.rpow x (Or.inr (zero_lt_one.trans ha))).mul
    ((((c.mul (show ContinuousAt (fun p : ℝ × ℝ => ∑ i ∈ range (h-k), p.2^i) (a,t) by fun_prop)).neg.mul continuousAt_const)).sub
      (continuousAt_const.mul ((y.pow _).rpow x (Or.inr (zero_lt_one.trans ha)))))

lemma atOne (h : ℕ) (a : ℝ) : bias a 1 h = 0 := by
  let f := fun k => wt a 1 h k * Cube.bal 1 1 h k
  have e : ∑ k ∈ range (h+1), f (h-k) = ∑ k ∈ range (h+1), f k :=
    sum_range_reflect f (h+1)
  have u : ∑ k ∈ range (h+1), f (h-k) = -(∑ k ∈ range (h+1), f k) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have kl := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [f,wt,Cube.bal,one_pow,Nat.choose_symm kl,Nat.cast_sub kl]
    ring
  change ∑ k ∈ range (h+1), f k = 0
  linarith

lemma divide (h : ℕ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (1-t)*slope h (a,t) = bias a t h := by
  have aux (m : ℕ) : (1-t)*(sec a (t^m)*∑ i ∈ range m, t^i) = 1-(t^m)^a := by
    rw [mul_left_comm,show (1-t)*(∑ i ∈ range m, t^i)=1-t^m by
      linarith [mul_geom_sum t m]]
    by_cases e : t^m=1
    · simp [e]
    rw [sec,ite_eq_right e,div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm e))]
  have sub : bias a t h = bias a t h - bias a 1 h := by rw [atOne,sub_zero]
  rw [sub]
  unfold bias slope
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [wt,one_pow,mul_one,Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg ht _)]
  unfold Cube.bal
  linear_combination -((h.choose k:ℝ)^a)*(1*k-1*((h:ℝ)-k)) * aux (h-k)


lemma extend {f g : ℝ → ℝ} (cf : ContinuousAt f 1) (cg : ContinuousAt g 1)
    (eq : ∀ t : ℝ, 0<t → t<1 → f t=g t) : f 1=g 1 := by
  have h : f =ᶠ[𝓝[<] (1:ℝ)] g :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => eq t ht.1 ht.2
  exact tendsto_nhds_unique (cf.continuousWithinAt.congr' h) cg.continuousWithinAt

lemma shift2 (h : ℕ) (t : ℝ) :
    ∑ k ∈ range (h+1), wt 2 t h k * (t*k)^2 =
    ∑ k ∈ range (h+1), wt 2 t h k * ((h:ℝ)-k)^2 := by
  rw [sum_range_succ',sum_range_succ]
  simp only [Nat.cast_zero,mul_zero,sub_self,zero_pow (by decide : 2≠0),add_zero]
  apply sum_congr rfl
  intro k hk
  have p : k<h := mem_range.mp hk
  have e : (h.choose (k+1):ℝ)*((k:ℝ)+1) = (h.choose k:ℝ)*((h:ℝ)-k) := by
    rw [← Nat.cast_sub p.le]
    exact_mod_cast Nat.choose_succ_right_eq h k
  unfold wt
  rw [Real.rpow_two,Real.rpow_two,Nat.cast_succ,show h-k=h-(k+1)+1 by omega,pow_succ t,
      ← mul_pow,← mul_pow]
  congr 1
  linear_combination t^(h-(k+1))*t*e

def energy (h : ℕ) (t : ℝ) :=
    ∑ k ∈ range (h+1), wt 2 t h k * (Cube.bal 1 t h k)^2

lemma doubleEq (h : ℕ) {t : ℝ} (ht : 0<t) (lt : t<1) :
    2*t*h*slope h (2,t) = energy h t := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm lt.ne))
  rw [mul_left_comm,divide _ _ ht.le,bias,energy,mul_sum,mul_sum]
  have e := sub_eq_zero.mpr (shift2 h t)
  rw [← sum_sub_distrib] at e
  apply sub_eq_zero.mp
  rw [← mul_zero (1+t),← e,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold Cube.bal
  ring

lemma two {h : ℕ} (hh : 0<h) {t : ℝ} (ht : 0<t) (le : t≤1) :
    0 < slope h (2,t) := by
  have e : 2*t*h*slope h (2,t) = energy h t := by
    rcases le.eq_or_lt with rfl|lt
    · apply extend (f:=fun x => 2*x*h*slope h (2,x)) (g:=energy h)
      · refine (show ContinuousAt (fun x : ℝ => 2*x*h) 1 by fun_prop).mul ?_
        exact (cont h (a:=2) (t:=1) (by norm_num)).comp
          (f:=fun x => ((2:ℝ),x)) (by fun_prop)
      · unfold energy wt Cube.bal
        simp only [Real.rpow_two]
        fun_prop
      · exact fun _ => doubleEq h
    exact doubleEq h ht lt
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*t*h by positivity)
  rw [e]
  apply sum_pos'
  · intro k _
    unfold wt
    positivity
  refine ⟨0,mem_range.mpr (Nat.succ_pos _),?_⟩
  simp only [wt,Cube.bal,Nat.cast_zero,mul_zero,Nat.choose_zero_right,Nat.cast_one,
    one_mul,sub_zero,zero_sub,neg_sq]
  positivity


def rhs (h : ℕ) (t : ℝ) := (1+t) *
    ∑ j ∈ range (h/2+1), Cube.row 1 t h j * Cube.drift 1 t h j

lemma tripleEq (h : ℕ) {t : ℝ} (ht : 0<t) (lt : t<1) :
    (1+t^3)*slope h (3,t) = rhs h t := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm lt.ne))
  rw [mul_left_comm,divide _ _ ht.le]
  have z : bias 3 t h = Cube.score 1 t h := by
    unfold bias Cube.score
    apply sum_congr rfl
    intro k _
    unfold wt Cube.cub
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    simp only [mul_pow,one_pow,mul_one,← pow_mul,Nat.mul_comm (h-k) 3]
  have e : Cube.score 1 t h =
      ∑ j ∈ range (h/2+1), ∑ k ∈ range (h+1), Cube.part 1 t h j k * Cube.bal 1 t h k := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [← sum_mul,Cube.colSum 1 t h k (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [z,e,show (1:ℝ)+t^3=1^3+t^3 by ring,mul_sum,sum_congr rfl (fun j hj =>
    Cube.rowSum 1 t h j (by rw [mem_range] at hj; omega)),← mul_sum]
  unfold rhs
  ring

lemma three {h : ℕ} (hh : 0<h) {t : ℝ} (ht : 0<t) (le : t≤1) :
    0 < slope h (3,t) := by
  have e : (1+t^3)*slope h (3,t) = rhs h t := by
    rcases le.eq_or_lt with rfl|lt
    · apply extend (f:=fun x => (1+x^3)*slope h (3,x)) (g:=rhs h)
      · refine (show ContinuousAt (fun x : ℝ => 1+x^3) 1 by fun_prop).mul ?_
        exact (cont h (a:=3) (t:=1) (by norm_num)).comp
          (f:=fun x => ((3:ℝ),x)) (by fun_prop)
      · unfold rhs Cube.row Cube.drift
        fun_prop
      · exact fun _ => tripleEq h
    exact tripleEq h ht lt
  apply pos_of_mul_pos_right _ (show 0 ≤ 1+t^3 by positivity)
  rw [e]
  exact mul_pos (by positivity) (Cube.gain zero_lt_one ht hh)


/-- The other endpoint has a different vanishing factor. -/
def edge (h : ℕ) (p : ℝ × ℝ) :=
  (h:ℝ) + ∑ k ∈ range h, p.2^(p.1-1) *
    (((h.choose k:ℝ)*p.2^(h-k-1))^p.1) * Cube.bal 1 p.2 h k

lemma edgeCont (h : ℕ) {a : ℝ} (ha : 1<a) : ContinuousAt (edge h) (a,0) := by
  have u := continuousAt_fst (p:=(a,(0:ℝ)))
  have v := continuousAt_snd (p:=(a,(0:ℝ)))
  let S := fun p : ℝ × ℝ => ∑ k ∈ range h, p.2^(p.1-1) *
    (((h.choose k:ℝ)*p.2^(h-k-1))^p.1) * Cube.bal 1 p.2 h k
  suffices cs : ContinuousAt S (a,0) from continuousAt_const.add cs
  unfold S ContinuousAt
  apply tendsto_finsetSum
  intro k _
  have p : ContinuousAt (fun z : ℝ × ℝ => (h.choose k:ℝ)*z.2^(h-k-1)) (a,0) := by fun_prop
  have b : ContinuousAt (fun z : ℝ × ℝ => Cube.bal 1 z.2 h k) (a,0) := by
    unfold Cube.bal
    fun_prop
  exact ((v.rpow (u.sub continuousAt_const) (Or.inr (sub_pos.mpr ha))).mul
    (p.rpow u (Or.inr (zero_lt_one.trans ha)))).mul b

lemma edgeEq (h : ℕ) (a : ℝ) {t : ℝ} (ht : 0<t) :
    t*edge h (a,t) = bias a t h := by
  unfold edge bias
  rw [sum_range_succ,mul_add,mul_sum,add_comm]
  congr 1
  · apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have e : (h.choose k:ℝ)*t^(h-k) = t*((h.choose k:ℝ)*t^(h-k-1)) := by
      conv_lhs => rw [show h-k=h-k-1+1 by omega,pow_succ]
      ring
    unfold wt
    rw [e,Real.mul_rpow ht.le (by positivity),Real.rpow_sub_one ht.ne']
    field_simp
  simp [wt,Cube.bal]

def valid (h : ℕ) (p : ℝ × ℝ) := 0 < p.2 → p.2 < 1 → 0 < bias p.1 p.2 h

theorem binomialWindow {h : ℕ} (hh : 0<h) {a : ℝ} (ha : a=2 ∨ a=3) :
    ∀ᶠ b in 𝓝 a, ∀ t : ℝ, 0<t → t<1 → 0 < bias b t h := by
  have h1 : 1<a := by rcases ha with rfl|rfl <;> norm_num
  let S := {p : ℝ × ℝ | valid h p}
  have tube : ({a} : Set ℝ) ×ˢ Set.Icc 0 1 ⊆ interior S := by
    rintro ⟨b,t⟩ ⟨hb,ht⟩
    change b=a at hb
    subst b
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 (a,t), valid h p
    change t ∈ Set.Icc (0:ℝ) 1 at ht
    rcases ht.1.eq_or_lt with e|p
    · subst t
      have pos : 0 < edge h (a,0) := by
        simp [edge,Real.zero_rpow (sub_pos.mpr h1).ne',hh]
      filter_upwards [(edgeCont h h1).eventually (lt_mem_nhds pos)] with z hz
      intro q _
      rw [← edgeEq h _ q]
      exact mul_pos q hz
    have pos : 0 < slope h (a,t) := by
      rcases ha with rfl|rfl
      · exact two hh p ht.2
      exact three hh p ht.2
    filter_upwards [(cont h h1).eventually (lt_mem_nhds pos)] with z hz
    intro q l
    rw [← divide h _ q.le]
    exact mul_pos (sub_pos.mpr l) hz
  obtain ⟨u,v,ou,_,au,iv,sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior tube
  filter_upwards [ou.mem_nhds (au (Set.mem_singleton a))] with b hb
  intro t p l
  have m : (b,t) ∈ S := interior_subset (sub ⟨hb,iv ⟨p.le,l.le⟩⟩)
  exact m p l

def Good (H : ℕ) (a : ℝ) :=
  1<a ∧ ∀ h : ℕ, h≤H → 0<h → ∀ t : ℝ, 0<t → t<1 → 0<bias a t h

theorem commonWindow (H : ℕ) {a : ℝ} (ha : a=2 ∨ a=3) :
    ∀ᶠ b in 𝓝 a, Good H b := by
  have h1 : 1<a := by rcases ha with rfl|rfl <;> norm_num
  have all : ∀ᶠ b in 𝓝 a, ∀ h ∈ range (H+1), 0<h →
      ∀ t : ℝ, 0<t → t<1 → 0 < bias b t h := by
    apply (Filter.eventually_all_finset _).mpr
    intro h _
    by_cases p : 0<h
    · exact (binomialWindow p ha).mono fun _ v _ => v
    exact Filter.Eventually.of_forall fun _ r => (p r).elim
  filter_upwards [all,lt_mem_nhds h1] with b hb h
  exact ⟨h,fun k hk => hb k (mem_range.mpr (Nat.lt_succ_of_le hk))⟩
#print axioms binomialWindow
#print axioms commonWindow


open Direct Cube
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pairSign {h : ℕ} (hh : 0<h) {a : ℝ} (ok : Window.Good h a) {r : Vec I}
    (pr : Full r) {i j : I} (lt : r j < r i) :
    0 < ∑ z ∈ outcomes I h,
      ((h.factorial:ℝ)*mono r z/fac z)^a * Cube.diff r i j z := by
  have ne : i ≠ j := fun e => lt.ne (congrArg r e.symm)
  let S := (outcomes I h).filter fun z => z i=0
  let t := r j / r i
  have pt : 0<t := div_pos (pr j) (pr i)
  have bt : t<1 := (div_lt_one (pr i)).mpr lt
  have div : r i*t = r j := mul_div_cancel₀ _ (pr i).ne'
  let A := fun z : Count I => outside r i j z h * r i ^ z j
  have pos (z : Count I) : 0 < A z := by
    unfold A outside
    exact mul_pos (div_pos (mul_pos (by positivity) (prod_pos fun u _ => pow_pos (pr u) _))
      (mul_pos (prod_pos fun _ _ => by positivity) (by positivity))) (pow_pos (pr i) _)
  rw [groupPair ne]
  have e : ∀ z : Count I,
      (∑ k ∈ range (z j+1), ((h.factorial:ℝ)*mono r (changePair i j z k (z j-k)) /
        fac (changePair i j z k (z j-k)))^a * Cube.diff r i j (changePair i j z k (z j-k))) =
        (A z ^ a * r i) * bias a t (z j) := by
    intro z
    unfold bias
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have p := Nat.le_of_lt_succ (mem_range.mp hk)
    have id : Cube.diff r i j (changePair i j z k (z j-k)) = r i * Cube.bal 1 t (z j) k := by
      simp [Cube.diff,changePair,ne.symm,Cube.bal,Nat.cast_sub p]
      linear_combination - (k:ℝ) * div
    have u := pairFormula ne r z h k p
    dsimp only at u
    have decomp : outside r i j z h * ((z j).choose k:ℝ)* (r i)^k*(r j)^(z j-k) =
        A z * (((z j).choose k:ℝ)*t^(z j-k)) := by
      unfold A
      rw [← div,mul_pow]
      have B : r i ^ z j = r i ^ k * r i ^ (z j-k) := by rw [← pow_add,Nat.add_sub_of_le p]
      rw [B]
      ring
    rw [id,u,decomp,Real.mul_rpow (pos z).le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pt.le _))]
    unfold wt
    ring
  simp_rw [e]
  apply sum_pos'
  · intro z hz
    by_cases u : z j=0
    · simp [u,bias,Cube.bal]
    have m : z j ≤ h := by
      have q : ∑ k, z k = h := (memOut ..).mp (mem_filter.mp hz).1
      exact (single_le_sum (f:=z) (fun k _ => Nat.zero_le _) (mem_univ j)).trans_eq q
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos (pos z) _) (pr i))
      (ok.2 _ m (Nat.pos_of_ne_zero u) t pt bt)).le
  let w : Count I := fun b => if b=j then h else 0
  have m : w ∈ S := mem_filter.mpr ⟨(memOut ..).mpr (by simp [total,w]), by simp [w,ne]⟩
  refine ⟨w,m,mul_pos (mul_pos (Real.rpow_pos_of_pos (pos w) _) (pr i)) ?_⟩
  rw [show w j=h by simp [w]]
  exact ok.2 _ le_rfl hh t pt bt

#print axioms pairSign
end Window
end

namespace Direct
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem windowOptimalLaw (n : ℕ) {a : ℝ} (ok : Window.Good (n+1) a) {q : Vec I} :
    finiteBest (n+1) a q ↔ q = fair I := by
  have ha := ok.1
  have uniq : ∀ r : Vec I, finiteBest (n+1) a r → r = fair I := by
    intro r hr
    have pr := finiteBestFull ha hr
    have ge : ∀ i j, r i ≤ r j := by
      intro i j
      by_contra! h
      have g := Window.pairSign (Nat.succ_pos n) ok pr h
      have e := tiltedCenter ha hr i
      have f := tiltedCenter ha hr j
      have eq : ∑ z ∈ outcomes I (n+1),
          ((((n+1).factorial:ℝ)*mono r z/fac z)^a * Cube.diff r i j z) = 0 := by
        have zero := congrArg₂ (fun a b : ℝ => r j * a - r i * b) e f
        rw [mul_zero,mul_zero,sub_zero, mul_sum,mul_sum,← sum_sub_distrib] at zero
        refine Eq.trans (sum_congr rfl ?_) zero
        intro z hz
        rw [iidMass _ _ _ ((memOut ..).mp hz)]
        unfold Cube.diff
        ring
      exact g.ne' eq
    funext i
    have val : (Fintype.card I:ℝ) * r i = 1 := by
      calc
        _ = ∑ _j : I, r i := by rw [sum_const,card_univ,nsmul_eq_mul]
        _ = ∑ j : I, r j := sum_congr rfl fun j _ => (ge i j).antisymm (ge j i)
        _ = 1 := hr.1.2
    have p : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    change r i = (Fintype.card I:ℝ)⁻¹
    apply mul_left_cancel₀ p.ne'
    rw [mul_inv_cancel₀ p.ne']
    exact val
  refine ⟨uniq q,fun h => ?_⟩
  obtain ⟨r,hr⟩ := finiteAttained (I:=I) (n+1) ha
  rwa [h, ← uniq r hr]
#print axioms windowOptimalLaw

theorem windowBits (xs : List (Vec I)) {a : ℝ} (ok : Window.Good xs.length a) (len : 0 < xs.length)
    (law : ∀ x ∈ xs, Law x) :
    let ys := List.replicate xs.length (fair I)
    renyiBits a xs ≤ renyiBits a ys ∧ (renyiBits a xs = renyiBits a ys ↔ xs = ys) := by
  let ys := List.replicate xs.length (fair I)
  have ha := ok.1
  have canon : ∀ q : Vec I, finiteBest xs.length a q ↔ q = fair I := by
    intro q
    rw [← Nat.succ_pred_eq_of_pos len] at ok ⊢
    exact windowOptimalLaw _ ok
  have bestU := (canon (fair I)).mpr rfl
  have ly : ∀ x ∈ ys, Law x := repLaw xs.length bestU.1
  have gl : ∀ zs : List (Vec I), zs.length = xs.length → (∀ z ∈ zs, Law z) →
      powerSum a ys ≤ powerSum a zs := by
    intro zs sz laws
    obtain ⟨r,lr,cmp⟩ := allFinite ha laws
    rw [sz] at cmp
    exact (bestU.2 r lr).trans cmp
  have le := gl xs rfl law
  by_cases eq : xs = ys
  · change renyiBits a xs ≤ renyiBits a ys ∧ (renyiBits a xs = renyiBits a ys ↔ xs = ys)
    rw [eq]
    simp
  have lt : powerSum a ys < powerSum a xs := by
    apply lt_of_le_of_ne le
    intro tie
    obtain ⟨r,hr,_,e⟩ := (allFiniteMaximizers xs ha len law).mp
      (fun zs sz lz => tie.symm.trans_le (gl zs sz lz))
    rw [(canon r).mp hr] at e
    exact eq e
  have strict : renyiBits a xs < renyiBits a ys :=
    div_lt_div_of_pos_right
      (neg_lt_neg (Real.log_lt_log (powerPos ly a) lt))
      (mul_pos (sub_pos.mpr ha) (Real.log_pos (by norm_num : (1:ℝ)<2)))
  exact ⟨strict.le,iff_of_false strict.ne eq⟩

#print axioms windowBits

/-- One radius works for every finite nonempty alphabet at fixed sample size. -/
theorem uniformNeighborhood (H : ℕ) (hh : 0<H) {c : ℝ} (hc : c=2 ∨ c=3) :
    ∃ ε : ℝ, 0<ε ∧ ∀ a : ℝ, |a-c| < ε → 1<a ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (xs : List (Vec J)),
        xs.length=H → (∀ x ∈ xs, Law x) →
        let ys := List.replicate H (fair J)
        renyiBits a xs ≤ renyiBits a ys ∧ (renyiBits a xs = renyiBits a ys ↔ xs = ys) := by
  obtain ⟨δ,pd,sub⟩ := Metric.eventually_nhds_iff.mp (Window.commonWindow H hc)
  refine ⟨δ,pd,?_⟩
  intro a d
  have ok := sub (y:=a) (by rwa [Real.dist_eq])
  refine ⟨ok.1,?_⟩
  intro J _ _ _ xs len law
  subst H
  exact windowBits xs ok hh law

#print axioms uniformNeighborhood
end Direct

noncomputable section
namespace Direct
open Finset Filter Topology
set_option maxHeartbeats 900000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/- Equal totals and balance determine an integer vector up to permutation. -/
omit [Nonempty I] in
lemma matchBalanced {l m : Count I} (e : total l = total m)
    (b : ∀ i j, l i ≤ l j + 1) (d : ∀ i j, m i ≤ m j + 1) :
    ∃ σ : Equiv.Perm I, l = m ∘ σ := by
  let f := fun σ : Equiv.Perm I => ∑ i, l i * m (σ i)
  let _ : Fintype (Equiv.Perm I) := Fintype.ofInjective (fun (e : Equiv.Perm I) i => e i) (fun _ _ h => Equiv.ext (congrFun h))
  obtain ⟨σ,_,opt⟩ := exists_max_image univ f univ_nonempty
  have eq : ∑ i, l i = ∑ i, m (σ i) := e.trans (Equiv.sum_comp σ m).symm
  have lo : ∀ i, l i ≤ m (σ i) := by
    intro i
    by_contra! hi
    obtain ⟨j,hj⟩ : ∃ j, l j < m (σ j) := by
      by_contra! h
      exact (sum_lt_sum (fun j _ => h j) ⟨i,mem_univ i,hi⟩).ne eq.symm
    have ne : i ≠ j := by rintro rfl; omega
    have a : l i = l j + 1 ∧ m (σ j) = m (σ i) + 1 := by
      have := b i j
      have := d (σ j) (σ i)
      omega
    let τ := (Equiv.swap i j).trans σ
    have h := opt τ (mem_univ _)
    have diff : f τ = f σ + 1 := by
      unfold f
      have v : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ v,
          ← add_sum_erase _ (fun k => l k * m (σ k)) (mem_univ i),
          ← add_sum_erase _ (fun k => l k * m (σ k)) v]
      have t : ∑ k ∈ (univ.erase i).erase j, l k * m (τ k) =
          ∑ k ∈ (univ.erase i).erase j, l k * m (σ k) := by
        apply sum_congr rfl
        intro k hk
        simp only [mem_erase] at hk
        simp [τ,Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1]
      rw [t,show τ i=σ j by simp [τ],show τ j=σ i by simp [τ],a.1,a.2]
      ring
    omega
  refine ⟨σ,funext fun i => (lo i).antisymm (le_of_not_gt fun hi => ?_)⟩
  exact (sum_lt_sum (fun j _ => lo j) ⟨i,mem_univ i,hi⟩).ne eq

theorem bestOrbit {h : ℕ} (hh : 0<h) (cn : 1 < Fintype.card I)
    {p q : Vec I} (hp : best h p) (hq : best h q) :
    ∃ σ : Equiv.Perm I, p = q ∘ σ := by
  obtain ⟨l,m,rfl,rfl,e,b,d⟩ := uniqueDenominator hh cn hp hq
  have v := e
  rw [costsNat,costsNat,Nat.cast_inj] at v
  obtain ⟨σ,rfl⟩ := matchBalanced v b d
  exact ⟨σ,funext fun i => by simp only [normInt,Function.comp_apply,e]⟩

#print axioms bestOrbit

lemma realPeakPower {xs : List (Vec I)} (law : ∀ x ∈ xs, Law x)
    {a : ℝ} (ha : 0<a) :
    peak xs ^ a ≤ powerSum a xs ∧
    powerSum a xs ≤ ((outcomes I xs.length).card:ℝ) * peak xs ^ a := by
  obtain ⟨z,hz,eq⟩ := exists_mem_eq_sup' (nonemptyOut (I:=I) xs.length) (mass xs)
  constructor
  · unfold peak
    rw [eq]
    exact single_le_sum (f:=fun w => (mass xs w)^a)
      (fun w _ => Real.rpow_nonneg (nonnegMass law w) _) hz
  · simpa only [powerSum,nsmul_eq_mul] using sum_le_card_nsmul (outcomes I xs.length)
      (fun w => (mass xs w)^a) (peak xs ^ a)
      (fun w hw => Real.rpow_le_rpow (nonnegMass law w) (le_sup' (mass xs) hw) ha.le)

theorem logPeakGap {h : ℕ} {a : ℝ} (ha : 1<a) {p q : Vec I}
    (hp : best h p) (hq : finiteBest h a q) :
    let gap := Real.log (peak (List.replicate h q)) - Real.log (peak (List.replicate h p))
    0 ≤ gap ∧ gap ≤ Real.log ((outcomes I h).card:ℝ) / a := by
  have pos : 0<a := by linarith
  have u := peakPos (repLaw h hp.1)
  have v := peakPos (repLaw h hq.1)
  have c : 0 < ((outcomes I h).card:ℝ) := by exact_mod_cast card_pos.mpr (nonemptyOut _)
  have b := ((realPeakPower (repLaw h hq.1) pos).1.trans (hq.2 _ hp.1)).trans
    (realPeakPower (repLaw h hp.1) pos).2
  rw [List.length_replicate] at b
  have z := Real.log_le_log (Real.rpow_pos_of_pos v _) b
  rw [Real.log_mul c.ne' (Real.rpow_pos_of_pos u a).ne',Real.log_rpow v,Real.log_rpow u] at z
  exact ⟨sub_nonneg.mpr (Real.log_le_log u (hp.2 _ hq.1)),(le_div_iff₀ pos).mpr (by linarith)⟩
#print axioms logPeakGap

theorem orbitLocalization {h : ℕ} (hh : 0<h) (cn : 1 < Fintype.card I)
    {p : Vec I} (hp : best h p) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ a : ℝ in atTop, ∀ q : Vec I, finiteBest h a q →
      ∃ σ : Equiv.Perm I, dist q (p ∘ σ) < ε := by
  let U := ⋃ σ : Equiv.Perm I, Metric.ball (p ∘ σ) ε
  have ou : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  suffices z : ∀ᶠ a : ℝ in atTop, ∀ q : Vec I, finiteBest h a q → q ∈ U by
    filter_upwards [z] with a ha q hq using Set.mem_iUnion.mp (ha q hq)
  by_cases b : ({q : Vec I | Law q} \ U).Nonempty
  · obtain ⟨r,hr,mi⟩ := (compactLaw.diff ou).exists_isMinOn b (contPeak h).continuousOn
    have lt : peak (List.replicate h p) < peak (List.replicate h r) := by
      apply (hp.2 r hr.1).lt_of_ne
      intro e
      have br : best h r := ⟨hr.1,fun s hs => e.ge.trans (hp.2 s hs)⟩
      obtain ⟨σ,eq⟩ := bestOrbit hh cn br hp
      exact hr.2 (Set.mem_iUnion.mpr ⟨σ,by rw [eq]; exact Metric.mem_ball_self he⟩)
    let d := Real.log (peak (List.replicate h r)) - Real.log (peak (List.replicate h p))
    have pd : 0<d := sub_pos.mpr (Real.log_lt_log (peakPos (repLaw _ hp.1)) lt)
    filter_upwards [eventually_gt_atTop (1:ℝ),
      eventually_gt_atTop (Real.log ((outcomes I h).card:ℝ) / d)] with a ha big q hq
    by_contra no
    have v : peak (List.replicate h r) ≤ peak (List.replicate h q) := mi (show q ∈ _ from ⟨hq.1,no⟩)
    have u := Real.log_le_log (peakPos (repLaw _ hr.1)) v
    have w := (le_div_iff₀ (show 0<a by linarith)).mp (logPeakGap ha hp hq).2
    have k := (div_lt_iff₀ pd).mp big
    unfold d at k
    nlinarith
  exact Eventually.of_forall fun _ q hq => Classical.byContradiction fun no => b ⟨q,hq.1,no⟩
#print axioms orbitLocalization
end Direct
end

noncomputable section
namespace FourFive
open Direct Finset Filter Topology
set_option maxHeartbeats 900000

lemma uniformFair : uniform = List.replicate 4 (fair (Fin 5)) := by
  unfold uniform draws fair
  simp [uniformInput,one_div]

theorem firstLossStrict : 3 < firstLoss := by
  obtain ⟨δ,pos,h⟩ := uniformNeighborhood 4 (by decide) (c:=3) (Or.inr rfl)
  refine lt_of_lt_of_le (show (3:ℝ)<3+δ from lt_add_of_pos_right _ pos) ?_
  apply le_csInf globalUpper.1
  rintro a ⟨lo,xs,len,law,better⟩
  by_contra! lt
  have cmp := (h a (abs_lt.mpr ⟨by linarith,by linarith⟩)).2 (Fin 5) xs len law
  rw [uniformFair] at better
  exact better.not_ge cmp.1

lemma bitsContinuous (xs : List (Vec (Fin 5))) (law : ∀ r ∈ xs, Law r)
    {a : ℝ} (ha : 1<a) : ContinuousAt (fun b : ℝ => renyiBits b xs) a := by
  have p : 0<a := by linarith
  have c : ContinuousAt (fun b : ℝ => powerSum b xs) a :=
    by
      unfold powerSum ContinuousAt
      apply tendsto_finsetSum
      intro z _
      exact (continuousAt_const (y:=mass xs z)).rpow continuousAt_id (Or.inr p)
  exact (c.log (powerPos law a).ne').neg.div
    ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
    (mul_ne_zero (sub_pos.mpr ha).ne' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')

lemma losingLower : BddBelow losingOrders := ⟨3,fun _ h => h.1.le⟩

/-- Uniformity remains optimal at the infimum, even against unequal inputs. -/
theorem uniformThroughFirstLoss {a : ℝ} (lo : 3≤a) (hi : a≤firstLoss)
    (xs : List (Vec (Fin 5))) (len : xs.length=4) (law : ∀ r ∈ xs, Law r) :
    renyiBits a xs ≤ renyiBits a uniform := by
  rcases lo.eq_or_lt with e|h
  · subst a
    obtain ⟨δ,pos,u⟩ := uniformNeighborhood 4 (by decide) (c:=3) (Or.inr rfl)
    rw [uniformFair]
    exact ((u 3 (by simpa using pos)).2 (Fin 5) xs len law).1
  by_contra! lt
  have ha : 1<a := by linarith
  have ev : ∀ᶠ b : ℝ in 𝓝 a, renyiBits b uniform < renyiBits b xs :=
    (bitsContinuous uniform genuineLaws.2.1 ha).eventually_lt (bitsContinuous xs law ha) lt
  obtain ⟨δ,pos,inc⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨b,l,r⟩ := exists_between (max_lt h (show a-δ<a by linarith))
  have mem : b ∈ losingOrders := ⟨(max_lt_iff.mp l).1,xs,len,law,
    inc (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [(max_lt_iff.mp l).2])⟩
  exact (r.trans_le hi).not_ge (csInf_le losingLower mem)

theorem firstLossBoundary :
    3 < firstLoss ∧ firstLoss < order nHi ∧ firstLoss ∉ losingOrders ∧
      ∀ ε : ℝ, 0 < ε → ∃ a ∈ losingOrders, firstLoss < a ∧ a < firstLoss + ε := by
  have no : firstLoss ∉ losingOrders := by
    rintro ⟨h,xs,len,law,lt⟩
    exact lt.not_ge (uniformThroughFirstLoss h.le le_rfl xs len law)
  refine ⟨firstLossStrict,globalUpper.2.2.1,no,fun ε pos => ?_⟩
  obtain ⟨a,h,lt⟩ := exists_lt_of_csInf_lt globalUpper.1 (lt_add_of_pos_right firstLoss pos)
  exact ⟨a,h,(show firstLoss ≤ a from csInf_le losingLower h).lt_of_ne
    (by intro w; exact no (w.symm ▸ h)),lt⟩

#print axioms uniformThroughFirstLoss
#print axioms firstLossBoundary
end FourFive
end

noncomputable section
namespace FourFive
open Direct Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Q5 := Vec (Fin 5)
abbrev Z5 := Count (Fin 5)
def merged := (outcomes (Fin 5) 4).filter (fun z => z 0 = 0)
def pairKey (z : Z5) : ℕ × ℕ :=
  if z 0 = 0 ∧ z 1 ≠ 0 then (z 1,denom z) else (0,1)
def pairKeys : List (ℕ × ℕ) := [
  (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
  (0,1),(0,1),(0,1),(0,1),(0,1),(1,6),(1,2),(1,2),(1,6),(1,2),
  (1,1),(1,2),(1,2),(1,2),(1,6),(2,4),(2,2),(2,4),(2,2),(2,2),
  (2,4),(3,6),(3,6),(3,6),(4,24),(0,1),(0,1),(0,1),(0,1),(0,1),
  (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
  (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
  (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]

lemma pairHistogram (f : ℕ → ℕ → ℝ) (e : ∀ m, f 0 m = 0) :
    ∑ z ∈ merged, f (z 1) (denom z) =
      f 1 1 + 6*f 1 2 + 3*f 1 6 + 3*f 2 2 + 3*f 2 4 + 3*f 3 6 + f 4 24 := by
  have ck : (counts 5 4).map pairKey = pairKeys := by decide +kernel
  let g := fun t : ℕ × ℕ => f t.1 t.2
  have full : outcomes (Fin 5) 4 = (counts 5 4).toFinset := by
    ext z
    rw [memOut,List.mem_toFinset,countsMem]
    rfl
  have m : (∑ z ∈ merged, f (z 1) (denom z)) = ∑ z ∈ outcomes (Fin 5) 4, g (pairKey z) := by
    rw [merged,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases p : z 0 = 0 <;> by_cases q : z 1 = 0 <;> simp [pairKey,p,q,g,e]
  rw [m,full,List.sum_toFinset _ (countsNodup 5 4)]
  have v : (counts 5 4).map (fun z => g (pairKey z)) = pairKeys.map g := by
    rw [← ck,List.map_map]; rfl
  rw [v]
  simp only [pairKeys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,g,e]
  ring

def pairSlope (p : ℝ × Q5) :=
  ∑ z ∈ merged, (Cube.outside p.2 0 1 z 4 * p.2 0 ^ z 1) ^ p.1 *
    Window.slope (z 1) (p.1,p.2 1/p.2 0)

lemma atFair (a : ℝ) :
    pairSlope (a,fair (Fin 5)) =
    let w := fun m : ℕ => (24/625/(m:ℝ))^a
    w 1*(a-4) + w 2*(21*a-24) + w 4*(12*a-8) + w 6*(34*a-16) + w 24*(16*a-4) := by
  let w := fun m : ℕ => (24/625/(m:ℝ))^a
  let f := fun h m : ℕ => w m * Window.slope h (a,1)
  have m : pairSlope (a,fair (Fin 5)) = ∑ z ∈ merged, f (z 1) (denom z) := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    have t := (memOut ..).mp hz
    have v := Cube.pairFormula (i:=(0:Fin 5)) (j:=1) (by decide) (fair (Fin 5)) z 4 0 (Nat.zero_le _)
    have eq : Cube.changePair 0 1 z 0 (z 1-0) = z := by
      funext i
      by_cases u : i=0
      · subst i; simp [Cube.changePair,e]
      by_cases b : i=1 <;> simp [Cube.changePair,u,b]
    dsimp only at v
    rw [eq,Nat.choose_zero_right,Nat.cast_one,mul_one,pow_zero,mul_one,Nat.sub_zero] at v
    have fz : fac z = (denom z:ℝ) := by simp [fac,denom,Fin.prod_univ_succ]
    have p : mono (fair (Fin 5)) z = 1/625 := by
      unfold mono fair
      rw [prod_pow_eq_pow_sum,show ∑ i, z i = 4 from t]
      norm_num
    rw [show fair (Fin 5) 1 = fair (Fin 5) 0 from rfl] at v
    dsimp only [f,w]
    rw [← v,p,fz,show fair (Fin 5) 1 / fair (Fin 5) 0 = 1 by norm_num [fair]]
    norm_num [Nat.factorial]
  have e : ∀ m, f 0 m = 0 := by
    intro d
    simp [f,Window.slope,Cube.bal]
  rw [m,pairHistogram f e]
  have sy (n d k : ℕ) (en : 0<n) (ed : 0<d) (id : n*k=d) :
      w d * (n:ℝ)^a = w k := by
    unfold w
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    subst d
    have pk : 0<k := Nat.pos_of_ne_zero (by intro u; simp [u] at ed)
    push_cast
    field_simp
  have s1 : Window.slope 1 (a,1) = a-1 := by
    norm_num [Window.slope,Window.sec,Cube.bal,sum_range_succ,Nat.choose]; ring
  have s2 : Window.slope 2 (a,1) = 4*a-2-2^a := by
    norm_num [Window.slope,Window.sec,Cube.bal,sum_range_succ,Nat.choose]; ring
  have s3 : Window.slope 3 (a,1) = 9*a-3+(a-3)*3^a := by
    norm_num [Window.slope,Window.sec,Cube.bal,sum_range_succ,Nat.choose]; ring
  have s4 : Window.slope 4 (a,1) = 16*a-4+(4*a-4)*4^a-2*6^a := by
    norm_num [Window.slope,Window.sec,Cube.bal,sum_range_succ,Nat.choose]; ring
  dsimp only [f]
  rw [s1,s2,s3,s4]
  have v1 := sy 2 2 1 (by decide) (by decide) rfl
  have v2 := sy 2 4 2 (by decide) (by decide) rfl
  have v3 := sy 3 6 2 (by decide) (by decide) rfl
  have v4 := sy 4 24 6 (by decide) (by decide) rfl
  have v5 := sy 6 24 4 (by decide) (by decide) rfl
  norm_num only [Nat.cast_ofNat] at v1 v2 v3 v4 v5
  linear_combination -3*v1 -3*v2 + 3*(a-3)*v3 + (4*a-4)*v4 - 2*v5
end FourFive
end

noncomputable section
namespace FourFive
open Direct Finset Filter Topology
set_option maxHeartbeats 400000
set_option maxRecDepth 6000

theorem pairSlopePositive {a : ℝ} (ha : 3≤a) : 0 < pairSlope (a,fair (Fin 5)) := by
  rw [atFair]
  let w := fun m : ℕ => (24/625/(m:ℝ))^a
  have p (m : ℕ) (h : 0<m) : 0 < w m := Real.rpow_pos_of_pos (by positivity) _
  have s : 0 ≤ w 1*(a-4) + w 2*(21*a-24) := by
    rcases le_total 4 a with big|small
    · exact add_nonneg (mul_nonneg (p 1 (by decide)).le (by linarith))
        (mul_nonneg (p 2 (by decide)).le (by linarith))
    have v : w 1 ≤ 16*w 2 := by
      have u := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) small
      have e : w 1 = (2:ℝ)^a * w 2 := by
        unfold w
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num at u; exact u) (p 2 (by decide)).le
    nlinarith [p 1 (by decide),p 2 (by decide)]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos s (mul_pos (p 4 (by decide)) (by linarith)))
    (mul_nonneg (p 6 (by decide)).le (by linarith)))
    (mul_nonneg (p 24 (by decide)).le (by linarith))

open Cube Window in
lemma pairedIdentity {I : Type} [Fintype I] [DecidableEq I] {h : ℕ} {a : ℝ} {r : Vec I}
    (pr : Full r) {i j : I} (ne : i ≠ j) :
    (∑ z ∈ outcomes I h,
      ((h.factorial:ℝ)*mono r z/fac z)^a * Cube.diff r i j z) =
      (r i-r j) * ∑ z ∈ (outcomes I h).filter (fun z => z i=0),
        (outside r i j z h * r i ^ z j)^a * slope (z j) (a,r j/r i) := by
  let t := r j / r i
  have pt : 0<t := div_pos (pr j) (pr i)
  have div : r i*t = r j := mul_div_cancel₀ _ (pr i).ne'
  let A := fun z : Count I => outside r i j z h * r i ^ z j
  have pos (z : Count I) : 0 < A z := by
    unfold A outside
    exact mul_pos (div_pos (mul_pos (by positivity) (prod_pos fun u _ => pow_pos (pr u) _))
      (mul_pos (prod_pos fun _ _ => by positivity) (by positivity))) (pow_pos (pr i) _)
  rw [groupPair ne]
  have e : ∀ z : Count I,
      (∑ k ∈ range (z j+1), ((h.factorial:ℝ)*mono r (changePair i j z k (z j-k)) /
        fac (changePair i j z k (z j-k)))^a * Cube.diff r i j (changePair i j z k (z j-k))) =
        (A z ^ a * r i) * bias a t (z j) := by
    intro z
    unfold bias
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have p := Nat.le_of_lt_succ (mem_range.mp hk)
    have id : Cube.diff r i j (changePair i j z k (z j-k)) = r i * Cube.bal 1 t (z j) k := by
      simp [Cube.diff,changePair,ne.symm,Cube.bal,Nat.cast_sub p]
      linear_combination - (k:ℝ) * div
    have u := pairFormula ne r z h k p
    dsimp only at u
    have decomp : outside r i j z h * ((z j).choose k:ℝ)* (r i)^k*(r j)^(z j-k) =
        A z * (((z j).choose k:ℝ)*t^(z j-k)) := by
      unfold A
      rw [← div,mul_pow]
      have B : r i ^ z j = r i ^ k * r i ^ (z j-k) := by rw [← pow_add,Nat.add_sub_of_le p]
      rw [B]
      ring
    rw [id,u,decomp,Real.mul_rpow (pos z).le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pt.le _))]
    unfold Window.wt
    ring
  simp_rw [e]

  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← divide (z j) a pt.le]
  change _ = (r i-r j) * (A z ^ a * slope (z j) (a,t))
  linear_combination (A z ^ a * slope (z j) (a,t)) * (-div)

lemma slopeTerm {a : ℝ} (ha : 1<a) (u : Q5) (hp : 0 < u 0) (j : ℕ) :
    ContinuousAt (fun p : ℝ × Q5 => Window.slope j (p.1,p.2 1 / p.2 0)) (a,u) := by
  let g := fun p : ℝ × Q5 => (p.1,p.2 1 / p.2 0)
  have c (i : Fin 5) : ContinuousAt (fun p : ℝ × Q5 => p.2 i) (a,u) := by fun_prop
  have v : ContinuousAt g (a,u) := continuousAt_fst.prodMk ((c 1).div (c 0) hp.ne')
  have w : ContinuousAt (Window.slope j) (g (a,u)) := Window.cont j (t:=u 1/u 0) ha
  exact w.comp v

lemma weightTerm {a : ℝ} (ha : 1<a) (u : Q5) (z : Z5) :
    ContinuousAt (fun p : ℝ × Q5 => (Cube.outside p.2 0 1 z 4 * p.2 0 ^ z 1)^p.1) (a,u) := by
  have v : ContinuousAt (fun p : ℝ × Q5 => Cube.outside p.2 0 1 z 4 * p.2 0 ^ z 1) (a,u) := by
    unfold Cube.outside
    fun_prop
  exact v.rpow continuousAt_fst (Or.inr (zero_lt_one.trans ha))

lemma pairContinuous {a : ℝ} (ha : 1<a) (u : Q5) (hp : 0 < u 0) :
    ContinuousAt pairSlope (a,u) := by
  unfold pairSlope ContinuousAt
  apply tendsto_finsetSum
  intro z _
  exact (weightTerm ha u z).mul (slopeTerm ha u hp (z 1))

lemma pairedZero {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {n : ℕ} {a : ℝ} {r : Vec I} (ha : 1<a) (opt : finiteBest (n+1) a r) {i j : I} (ne : i≠j) :
    (r i-r j) * (∑ z ∈ (outcomes I (n+1)).filter (fun z => z i=0),
        (Cube.outside r i j z (n+1) * r i ^ z j)^a * Window.slope (z j) (a,r j/r i)) = 0 := by
  rw [← pairedIdentity (finiteBestFull ha opt) ne]
  have zero := congrArg₂ (fun u v : ℝ => r j * u - r i * v) (tiltedCenter ha opt i) (tiltedCenter ha opt j)
  rw [mul_zero,mul_zero,sub_zero,mul_sum,mul_sum,← sum_sub_distrib] at zero
  refine Eq.trans (sum_congr rfl ?_) zero
  intro z hz
  rw [iidMass _ _ _ ((memOut ..).mp hz)]
  unfold Cube.diff
  ring

theorem pairIsolation {a : ℝ} (ha : 3≤a) :
    ∀ᶠ p in 𝓝 (a,fair (Fin 5)), finiteBest 4 p.1 p.2 → p.2 0 = p.2 1 := by
  have h : 1<a := by linarith
  have ev : ∀ᶠ p in 𝓝 (a,fair (Fin 5)), 0 < pairSlope p :=
    (pairContinuous h (fair (Fin 5)) (by norm_num [fair])).eventually (lt_mem_nhds (pairSlopePositive (a:=a) ha))
  filter_upwards [ev,
    (continuousAt_fst (p:=(a,fair (Fin 5)))).eventually (lt_mem_nhds h)] with p pos hi opt
  have eq : (p.2 0-p.2 1)*pairSlope p = 0 :=
    pairedZero (n:=3) hi opt (show (0:Fin 5)≠1 by decide)
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right pos.ne')

#print axioms pairSlopePositive
#print axioms pairIsolation
end FourFive
end

noncomputable section
namespace FourFive
open Direct Finset Filter Topology
set_option maxHeartbeats 300000
set_option maxRecDepth 5000

/-- A single neighborhood in order and law excludes all nonuniform global optima. -/
theorem isolatedFair {a : ℝ} (ha : 3≤a) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℝ, |b-a| < δ → ∀ r : Q5, finiteBest 4 b r →
      r ≠ fair (Fin 5) → δ ≤ dist r (fair (Fin 5)) := by
  let u := fair (Fin 5)
  have ev (i : Fin 5) : ∀ᶠ p in 𝓝 (a,u), finiteBest 4 p.1 p.2 → p.2 0 = p.2 i := by
    by_cases e : i=0
    · subst i; exact Eventually.of_forall fun _ _ => rfl
    let σ := Equiv.swap (1:Fin 5) i
    let f := fun p : ℝ × Q5 => (p.1,p.2 ∘ σ)
    have cont : Continuous f := by
      unfold f
      apply continuous_fst.prodMk
      exact continuous_pi fun j => (continuous_apply (σ j)).comp continuous_snd
    have v : Tendsto f (𝓝 (a,u)) (𝓝 (a,u)) := cont.continuousAt
    filter_upwards [v.eventually (pairIsolation ha)] with p h opt
    have o : finiteBest 4 p.1 (p.2 ∘ σ) := by
      refine ⟨permLaw σ opt.1,fun q lq => ?_⟩
      rw [iidPerm]
      exact opt.2 q lq
    have z : p.2 (σ 0) = p.2 (σ 1) := h o
    simpa [σ,Equiv.swap_apply_of_ne_of_ne (show (0:Fin 5) ≠ 1 by decide) (Ne.symm e)] using z
  obtain ⟨δ,pos,sub⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr ev)
  refine ⟨δ,pos,fun b hb r opt ne => le_of_not_gt fun lt => ne ?_⟩
  have d : dist (b,r) (a,u) < δ := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact max_lt hb lt
  have eq : ∀ i, r 0 = r i := fun i => sub d i opt
  have z := opt.1.2
  have v : ∑ i, r i = ∑ _i : Fin 5, r 0 := sum_congr rfl fun i _ => (eq i).symm
  rw [v,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  norm_num at z
  funext i
  rw [← eq i]
  norm_num [fair]
  linarith

lemma jointPower {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) {a : ℝ} (ha : 1<a) (q : Vec I) :
    ContinuousAt (fun p : ℝ × Vec I => powerSum p.1 (List.replicate n p.2)) (a,q) := by
  simp only [powerSum,List.length_replicate]
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro z _
  have v : ContinuousAt (fun p : ℝ × Vec I => mass (List.replicate n p.2) z) (a,q) :=
    ((contMass n z).comp continuous_snd).continuousAt
  exact v.rpow continuousAt_fst
    (Or.inr (zero_lt_one.trans ha))

lemma stableExclusion {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) {a : ℝ} (ha : 1<a) {q : Vec I} (lq : Law q)
    (no : ¬ finiteBest n a q) :
    ∀ᶠ p in 𝓝 (a,q), ¬ finiteBest n p.1 p.2 := by
  unfold finiteBest at no
  push Not at no
  obtain ⟨r,lr,lt⟩ := no lq
  let g := fun p : ℝ × Vec I => (p.1,r)
  have c : ContinuousAt g (a,q) := continuousAt_fst.prodMk continuousAt_const
  have w : ContinuousAt (fun p : ℝ × Vec I => powerSum p.1 (List.replicate n p.2)) (g (a,q)) := jointPower n ha r
  have v : ContinuousAt (fun p : ℝ × Vec I => powerSum p.1 (List.replicate n r)) (a,q) :=
    w.comp c
  filter_upwards [v.eventually_lt (jointPower n ha q) lt] with p h opt
  exact h.not_ge (opt.2 r lr)

lemma bestBeatsAll {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℝ} (ha : 1<a) {n : ℕ} {q : Vec I} (hq : finiteBest n a q)
    {xs : List (Vec I)} (len : xs.length = n) (law : ∀ x ∈ xs, Law x) :
    renyiBits a xs ≤ renyiBits a (List.replicate n q) := by
  obtain ⟨r,lr,cmp⟩ := allFinite ha law
  rw [len] at cmp
  unfold renyiBits
  have v := Real.log_le_log (powerPos (repLaw n hq.1) a) ((hq.2 r lr).trans cmp)
  exact div_le_div_of_nonneg_right (neg_le_neg v)
    (mul_pos (sub_pos.mpr ha) (Real.log_pos (by norm_num : (1:ℝ)<2))).le

theorem lostHasBiased {a : ℝ} (ha : a ∈ losingOrders) :
    ∃ q : Q5, finiteBest 4 a q ∧ q ≠ fair (Fin 5) := by
  obtain ⟨h,xs,len,law,lt⟩ := ha
  have pos : 1<a := by linarith
  obtain ⟨q,hq⟩ := finiteAttained (I:=Fin 5) 4 pos
  refine ⟨q,hq,fun eq => ?_⟩
  rw [uniformFair,← eq] at lt
  exact lt.not_ge (bestBeatsAll pos hq len law)

#print axioms isolatedFair
end FourFive
end

noncomputable section
namespace FourFive
open Direct Finset Filter Topology
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

/-- The first loss is a genuine jump. A separated, full-support law ties
uniformity against all independent inputs at the critical order. -/
theorem discontinuousLoss :
    3 < firstLoss ∧ firstLoss < order nHi ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ b : ℝ, |b-firstLoss| < δ → ∀ r : Q5, finiteBest 4 b r →
        r ≠ fair (Fin 5) → δ ≤ dist r (fair (Fin 5))) ∧
      ∃ q : Q5, Law q ∧ Full q ∧ δ ≤ dist q (fair (Fin 5)) ∧
        finiteBest 4 firstLoss q ∧
        renyiBits firstLoss (List.replicate 4 q) = renyiBits firstLoss uniform ∧
        ∀ xs : List Q5, xs.length = 4 → (∀ r ∈ xs, Law r) →
          renyiBits firstLoss xs ≤ renyiBits firstLoss uniform := by
  have lo := firstLossStrict
  have ha : 1<firstLoss := by linarith
  obtain ⟨δ,pos,sep⟩ := isolatedFair lo.le
  refine ⟨lo,globalUpper.2.2.1,δ,pos,sep,?_⟩
  let u := fair (Fin 5)
  let K := {r : Q5 | Law r} \ Metric.ball u δ
  have compact : IsCompact K := compactLaw.diff Metric.isOpen_ball
  have ex : ∃ q ∈ K, finiteBest 4 firstLoss q := by
    by_contra! no
    let S := {p : ℝ × Q5 | ¬finiteBest 4 p.1 p.2}
    have tube : ({firstLoss} : Set ℝ) ×ˢ K ⊆ interior S := by
      rintro ⟨b,q⟩ ⟨hb,hq⟩
      change b=firstLoss at hb
      subst b
      exact mem_interior_iff_mem_nhds.mpr (stableExclusion 4 ha hq.1 (no q hq))
    obtain ⟨v,w,op,_,inV,inW,sub⟩ :=
      generalized_tube_lemma isCompact_singleton compact isOpen_interior tube
    obtain ⟨ε,pe,inc⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (inV (Set.mem_singleton firstLoss)))
    obtain ⟨a,mem,gt,lt⟩ := firstLossBoundary.2.2.2 (min δ ε) (lt_min pos pe)
    have d : |a-firstLoss| < min δ ε := by rw [abs_of_pos (sub_pos.mpr gt)]; linarith
    obtain ⟨r,opt,ne⟩ := lostHasBiased mem
    have k : r ∈ K := ⟨opt.1,fun h => (sep a (lt_min_iff.mp d).1 r opt ne).not_gt h⟩
    have b : a ∈ v := inc (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact (lt_min_iff.mp d).2))
    have z : (a,r) ∈ S := interior_subset (sub ⟨b,inW k⟩)
    exact z opt
  obtain ⟨q,hq,opt⟩ := ex
  have gl := uniformThroughFirstLoss lo.le (le_refl firstLoss)
  refine ⟨q,opt.1,finiteBestFull (n:=3) ha opt,le_of_not_gt hq.2,opt,?_,gl⟩
  apply (gl _ (List.length_replicate ..) (repLaw 4 opt.1)).antisymm
  exact bestBeatsAll ha opt (xs:=uniform) (by simp [uniform,draws]) genuineLaws.2.1

#print axioms discontinuousLoss
end FourFive
end

noncomputable section
namespace FourFive
open Direct Finset
set_option maxHeartbeats 450000

def rotateFive (i : Fin 5) : Equiv.Perm (Fin 5) where
  toFun x := x+i
  invFun x := x-i
  left_inv := fun x => add_sub_cancel_right x i
  right_inv := fun x => sub_add_cancel x i

lemma rotationsDistinct {q : Q5} (law : Law q) (ne : q ≠ fair (Fin 5)) :
    Function.Injective (fun i => q ∘ rotateFive i) := by
  intro i j eq
  by_contra diff
  let d := j-i
  have nz : d ≠ 0 := sub_ne_zero.mpr (Ne.symm diff)
  have step (k : Fin 5) : q k = q (k+d) := by
    have e : q (k-i+i) = q (k-i+j) := congrFun eq (k-i)
    rw [sub_add_cancel,show k-i+j = k+d by unfold d; abel] at e
    exact e
  have cycle : ∀ v : Fin 5, v ≠ 0 → ∀ k : Fin 5,
      k=0 ∨ k=v ∨ k=v+v ∨ k=v+v+v ∨ k=v+v+v+v := by decide +kernel
  have same (k : Fin 5) : q k = q 0 := by
    have a : q d = q 0 := by simpa using (step 0).symm
    have b := (step d).symm.trans a
    have c := (step (d+d)).symm.trans b
    have e := (step (d+d+d)).symm.trans c
    rcases cycle d nz k with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact a
    · exact b
    · exact c
    · exact e
  apply ne
  have z := law.2
  rw [show ∑ i, q i = ∑ _i : Fin 5, q 0 from sum_congr rfl fun i _ => same i,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  norm_num at z
  funext i
  rw [same i]
  norm_num [fair]
  linarith

/-- Five distinct biased laws in addition to uniformity. This lower
bound on the number of optimizers does not require the subdivision trees. -/
theorem atLeastSix :
    (∀ xs : List Q5, xs.length = 4 → (∀ r ∈ xs, Law r) →
      renyiBits firstLoss xs ≤ renyiBits firstLoss uniform) ∧
    ∃ b : Fin 5 → Q5, Function.Injective b ∧ ∀ i,
      Law (b i) ∧ Full (b i) ∧ b i ≠ fair (Fin 5) ∧
      renyiBits firstLoss (List.replicate 4 (b i)) = renyiBits firstLoss uniform := by
  obtain ⟨_,_,δ,pos,_,q,lq,fq,d,_,tie,all⟩ := discontinuousLoss
  have ne : q ≠ fair (Fin 5) := by
    intro e
    rw [e,dist_self] at d
    exact pos.not_ge d
  refine ⟨all,fun i => q ∘ rotateFive i,rotationsDistinct lq ne,fun i =>
    ⟨permLaw _ lq,fun j => fq (rotateFive i j),?_,?_⟩⟩
  · intro e
    apply ne
    funext j
    obtain ⟨k,rfl⟩ := (rotateFive i).surjective j
    exact congrFun e k
  · refine Eq.trans ?_ tie
    unfold renyiBits
    rw [iidPerm]

#print axioms atLeastSix
end FourFive
end

noncomputable section
namespace High
open Direct Finset Filter Topology
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {h : ℕ} {p r s : Vec I}

def atom (h : ℕ) (p : Vec I) := mass (List.replicate h p)
def top (h : ℕ) [Nonempty I] (p : Vec I) := peak (List.replicate h p)
def loss (h : ℕ) (r s : Vec I) (z : Count I) :=
  Real.log (atom h r z) - Real.log (atom h s z)

lemma lossEq (pr : Full r) (ps : Full s) {z : Count I} (hz : z ∈ outcomes I h) :
    loss h r s z = ∑ i, (z i:ℝ) * (Real.log (r i) - Real.log (s i)) := by
  have t := (memOut ..).mp hz
  unfold loss atom
  rw [repValue _ _ _ t,repValue _ _ _ t,(Rounding.log_mass _ _ _ pr).2,
    (Rounding.log_mass _ _ _ ps).2,add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma logUpper {x y : ℝ} (px : 0<x) (py : 0<y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  rw [← Real.log_div px.ne' py.ne',sub_div,div_self py.ne']
  exact Real.log_le_sub_one_of_pos (div_pos px py)

lemma upper (pr : Full r) (ps : Full s) {z : Count I} (hz : z ∈ outcomes I h) :
    loss h r s z ≤ ∑ i, (z i:ℝ) * ((r i-s i)/s i) := by
  rw [lossEq pr ps hz]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (logUpper (pr i) (ps i)) (Nat.cast_nonneg _)

variable [Nonempty I]

lemma below {z : Count I} (hz : z ∈ outcomes I h) (p : Vec I) : atom h p z ≤ top h p := by
  unfold top
  rw [repPeak]
  exact le_sup' _ hz

def Active (h : ℕ) (p : Vec I) (z : Count I) :=
  z ∈ outcomes I h ∧ atom h p z = top h p

/-- Isolation of the peak minimizer forces a rising active atom in every direction. -/
theorem rising (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p)
    {w : Vec I} (hw : ∑ i, w i = 0) (nw : ‖w‖ = 1) :
    ∃ z, Active h p z ∧ 0 < ∑ i, (z i:ℝ) * (w i / p i) := by
  by_contra! bad
  let _ : Fintype (Equiv.Perm I) := Fintype.ofInjective (fun (e : Equiv.Perm I) i => e i)
    (fun _ _ e => Equiv.ext (congrFun e))
  let q := fun t : ℝ => p + t • w
  have c : Continuous q := by unfold q; fun_prop
  have e : q 0 = p := by simp [q]
  have fp := bestFull hh hp
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), Full (q t) := by
    apply Filter.eventually_all.mpr
    intro i
    have f : Continuous (fun t => q t i) := (continuous_apply i).comp c
    exact f.continuousAt.eventually (lt_mem_nhds (show 0<q 0 i by rw [e]; exact fp i))
  have sep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ σ : Equiv.Perm I, q t = p ∘ σ → p = p ∘ σ := by
    apply Filter.eventually_all.mpr
    intro σ
    by_cases he : p = p ∘ σ
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [c.continuousAt.eventually (eventually_ne_nhds
      (show q 0 ≠ p ∘ σ by rwa [e]))] with _ h u using (h u).elim
  have lt : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ outcomes I h, atom h p z ≠ top h p →
      atom h (q t) z < top h p := by
    apply (Filter.eventually_all_finset _).mpr
    intro z hz
    by_cases b : atom h p z = top h p
    · exact Eventually.of_forall fun _ u => (u b).elim
    have l : atom h (q 0) z < top h p := by rw [e]; exact (below hz p).lt_of_ne b
    exact (((contMass h z).comp c).continuousAt.eventually (gt_mem_nhds l)).mono fun _ x _ => x
  have ev := ((pos.and sep).and lt).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  obtain ⟨t,⟨⟨pt,st⟩,lt'⟩,ht⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0<t at ht
  have law : Law (q t) := ⟨fun i => (pt i).le,by
    simp [q,sum_add_distrib,← mul_sum,hw,hp.1.2]⟩
  have low : top h (q t) ≤ top h p := by
    unfold top
    rw [repPeak]
    apply sup'_le
    intro z hz
    by_cases b : atom h p z = top h p
    · have l := upper pt fp hz
      have u := mul_nonpos_of_nonpos_of_nonneg (bad z ⟨hz,b⟩) ht.le
      rw [sum_mul] at u
      have v : loss h (q t) p z ≤ 0 := l.trans (le_trans (le_of_eq
        (sum_congr rfl fun i _ => by simp only [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)) u)
      exact (((Real.log_le_log_iff (iidPos pt _ _ hz) (iidPos fp _ _ hz)).mp
        (sub_nonpos.mp v))).trans_eq b
    exact (lt' z hz b).le
  obtain ⟨σ,eq⟩ := bestOrbit hh cn (show best h (q t) from ⟨law,fun x lx => low.trans (hp.2 x lx)⟩) hp
  have z : t • w = 0 := add_left_cancel (show p + t • w = p + 0 by rw [add_zero]; exact eq.trans (st σ eq).symm)
  have v := congrArg norm z
  rw [norm_smul,nw,mul_one,norm_zero,Real.norm_eq_abs,abs_of_pos ht] at v
  exact ht.ne' v
#print axioms rising


theorem cone (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p) :
    ∃ c : ℝ, 0<c ∧ ∀ r s : Vec I, dist r p < c → Law r → Full r → Law s → Full s →
      r ≠ s → ∃ z, Active h p z ∧ c * dist r s ≤ loss h r s z := by
  let K := Metric.sphere (0:Vec I) 1 ∩ {w : Vec I | ∑ i, w i = 0}
  have cp : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  let S := {v : (ℝ × Vec I) × Vec I | ∃ z, Active h p z ∧
    v.1.1 < ∑ i, (z i:ℝ) * (v.2 i / v.1.2 i)}
  have tube : ({((0:ℝ),p)} : Set (ℝ × Vec I)) ×ˢ K ⊆ interior S := by
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    change x=(0,p) at hx
    subst x
    obtain ⟨z,hz,u⟩ := rising hh cn hp hw.2 (by simpa [Metric.mem_sphere] using hw.1)
    have f : ContinuousAt (fun v : (ℝ × Vec I) × Vec I =>
        ∑ i, (z i:ℝ) * (v.2 i / v.1.2 i)) ((0,p),w) := by
      unfold ContinuousAt
      apply tendsto_finsetSum
      intro i _
      have p0 := (bestFull hh hp i).ne'
      exact continuousAt_const.mul
        ((show ContinuousAt (fun v : (ℝ × Vec I) × Vec I => v.2 i) ((0,p),w) by fun_prop).div
          (show ContinuousAt (fun v : (ℝ × Vec I) × Vec I => v.1.2 i) ((0,p),w) by fun_prop) p0)
    have g : ContinuousAt (fun v : (ℝ × Vec I) × Vec I => v.1.1) ((0,p),w) := by fun_prop
    apply mem_interior_iff_mem_nhds.mpr
    exact (g.eventually_lt f u).mono fun _ v => ⟨z,hz,v⟩
  obtain ⟨v,w,ov,_,iv,iw,sub⟩ :=
    generalized_tube_lemma isCompact_singleton cp isOpen_interior tube
  obtain ⟨δ,pd,inc⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (iv (Set.mem_singleton ((0:ℝ),p))))
  obtain ⟨c,pc,cd⟩ := exists_between pd
  refine ⟨c,pc,fun r s near lr fr ls fs ne => ?_⟩
  let d := dist r s
  have hd : 0<d := dist_pos.mpr ne
  let y := d⁻¹ • (r-s)
  have yk : y ∈ K := by
    constructor
    · rw [Metric.mem_sphere,dist_zero_right]
      unfold y
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← dist_eq_norm]
      exact inv_mul_cancel₀ hd.ne'
    · change ∑ i, y i = 0
      simp [y,← mul_sum,sum_sub_distrib,lr.2,ls.2]
  have rv : (c,r) ∈ v := inc (Metric.mem_ball.mpr (by
    rw [Prod.dist_eq,Real.dist_eq]
    exact max_lt (by simpa [abs_of_pos pc]) (near.trans cd)))
  obtain ⟨z,hz,lt⟩ := (show ((c,r),y) ∈ S from interior_subset (sub ⟨rv,iw yk⟩))
  refine ⟨z,hz,?_⟩
  have e := mul_le_mul_of_nonneg_right lt.le hd.le
  rw [sum_mul] at e
  refine e.trans ?_
  rw [lossEq fr fs hz.1]
  apply sum_le_sum
  intro i _
  have b := logUpper (fs i) (fr i)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change y i / r i * d ≤ _
  simp only [y,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [show d⁻¹ * (r i - s i) / r i * d = -((s i-r i)/r i) by
    have := fr i
    field_simp
    ring]
  linarith
#print axioms cone


def cost (h : ℕ) (a : ℝ) (p : Vec I) := powerSum a (List.replicate h p)

variable {a : ℝ}

lemma expected (ha : 1<a) (hh : 0<h) (hr : finiteBest h a r) (v : Vec I) :
    ∑ z ∈ outcomes I h, atom h r z ^ a * (∑ i, (z i:ℝ)*v i) =
      cost h a r * h * ∑ i, r i * v i := by
  cases h with
  | zero => omega
  | succ n =>
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have e := tiltedCenter ha hr i
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at e
    unfold cost powerSum atom
    rw [List.length_replicate]
    simp_rw [← mul_assoc]
    rw [← sum_mul,e]
    push_cast
    ring

omit [Nonempty I] in
lemma upperSymm {x y b d : ℝ} (pb : 0<b) (bx : b≤x) (by' : b≤y) (r : |x-y|≤d) :
    (x-y)*(Real.log x-Real.log y) ≤ d^2/b := by
  have px := pb.trans_le bx
  have py := pb.trans_le by'
  have t := sq_le_sq.mpr (r.trans (le_abs_self d))
  rcases le_total y x with le|le
  · refine (mul_le_mul_of_nonneg_left (logUpper px py) (sub_nonneg.mpr le)).trans ?_
    rw [← mul_div_assoc,← sq]
    exact (div_le_div_of_nonneg_right t py.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg d) pb by')
  rw [← neg_sub y x,← neg_sub (Real.log y) (Real.log x),neg_mul_neg]
  refine (mul_le_mul_of_nonneg_left (logUpper py px) (sub_nonneg.mpr le)).trans ?_
  rw [← mul_div_assoc,← sq,sub_sq_comm]
  exact (div_le_div_of_nonneg_right t px.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg d) pb bx)

def energy (h : ℕ) (a : ℝ) (r s : Vec I) (z : Count I) :=
  (atom h r z ^ a - atom h s z ^ a) * loss h r s z

lemma energyUpper (ha : 1<a) (hh : 0<h) (hr : finiteBest h a r) (hs : finiteBest h a s)
    {b : ℝ} (pb : 0<b) (br : ∀ i, b≤r i) (bs : ∀ i, b≤s i) :
    ∑ z ∈ outcomes I h, energy h a r s z ≤
      cost h a s * h * ((Fintype.card I:ℝ) * (dist r s ^ 2/b)) := by
  let v : Vec I := fun i => Real.log (r i) - Real.log (s i)
  have fr : Full r := fun i => pb.trans_le (br i)
  have fs : Full s := fun i => pb.trans_le (bs i)
  have eq : cost h a r = cost h a s := (hr.2 _ hs.1).antisymm (hs.2 _ hr.1)
  have e : (∑ z ∈ outcomes I h, energy h a r s z) =
      cost h a s * h * ∑ i, (r i-s i) * v i := by
    simp_rw [show ∀ i, (r i-s i)*v i = r i*v i-s i*v i from fun i => sub_mul ..]
    rw [sum_sub_distrib,mul_sub]
    rw [← eq] -- common objective
    have t := expected ha hh hs v
    rw [← eq] at t
    rw [← expected ha hh hr v,← t,← sum_sub_distrib]
    apply sum_congr rfl
    intro z hz
    rw [energy,lossEq fr fs hz,sub_mul]
  rw [e]
  have pos := powerPos (repLaw h hs.1) a
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg pos.le (Nat.cast_nonneg _))
  simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ
    (fun i => (r i-s i)*v i) (dist r s ^ 2/b)
    (fun i _ => upperSymm pb (br i) (bs i) (by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _))

omit [Nonempty I] in
lemma energyLower (a : ℝ) (fr : Full r) (fs : Full s) {z : Count I}
    (hz : z ∈ outcomes I h) (pos : 0 ≤ loss h r s z) :
    atom h s z ^ a * a * loss h r s z ^ 2 ≤ energy h a r s z := by
  let x := atom h r z
  let y := atom h s z
  have px : 0<x := iidPos fr _ _ hz
  have py : 0<y := iidPos fs _ _ hz
  have q := Real.rpow_pos_of_pos py a
  have l := logUpper (Real.rpow_pos_of_pos px a) q
  rw [Real.log_rpow px,Real.log_rpow py,← mul_sub,le_div_iff₀ q] at l
  change (a * loss h r s z) * y^a ≤ x^a - y^a at l
  unfold energy
  convert mul_le_mul_of_nonneg_right l pos using 1
  ring


omit [Nonempty I] in
lemma energySingle (ha : 0<a) (fr : Full r) (fs : Full s) {z : Count I} (hz : z ∈ outcomes I h) :
    energy h a r s z ≤ ∑ u ∈ outcomes I h, energy h a r s u := by
  refine single_le_sum (f:=energy h a r s) ?_ hz
  intro y hy
  have x : 0 < atom h r y := iidPos fr _ _ hy
  have w : 0 < atom h s y := iidPos fs _ _ hy
  unfold energy loss
  rcases le_total (atom h r y) (atom h s y) with v|v
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow x.le v ha.le))
      (sub_nonpos.mpr (Real.log_le_log x v))
  exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow w.le v ha.le))
    (sub_nonneg.mpr (Real.log_le_log w v))

lemma weight (ha : 1<a) (fp : Full p) (lp : Law p) (hs : finiteBest h a s)
    {b L : ℝ} (pb : 0<b) (bs : ∀ i, b≤s i) (rate : a * dist s p ≤ L)
    {z : Count I} (hz : Active h p z) :
    cost h a s ≤ ((outcomes I h).card:ℝ) * Real.exp (h*L/b) * atom h s z ^ a := by
  have fs : Full s := fun i => pb.trans_le (bs i)
  have w := upper fp fs hz.1
  have u : loss h p s z ≤ h * (dist s p/b) := by
    refine w.trans ?_
    have e : ∑ i, (z i:ℝ) = h := by exact_mod_cast (show ∑ i, z i = h from (memOut ..).mp hz.1)
    rw [← e,sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have d : p i - s i ≤ dist s p := by
      rw [dist_comm s p]
      exact (le_abs_self _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _)
    exact (div_le_div_of_nonneg_right d (fs i).le).trans (div_le_div_of_nonneg_left dist_nonneg pb (bs i))
  have v := mul_le_mul_of_nonneg_left u (show 0≤a by linarith)
  have bound : a * loss h p s z ≤ h*L/b :=
    v.trans (by rw [show a * (h * (dist s p / b)) = h * (a * dist s p) / b by ring]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _)) pb.le)
  have xp : 0<atom h p z := iidPos fp _ _ hz.1
  have xs : 0<atom h s z := iidPos fs _ _ hz.1
  have e : top h p ^ a ≤ Real.exp (h*L/b) * atom h s z ^ a := by
    rw [← hz.2,← Real.log_le_log_iff (Real.rpow_pos_of_pos xp _)
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos xs _)),
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos xs _).ne',Real.log_exp,
      Real.log_rpow xp,Real.log_rpow xs]
    unfold loss at bound
    linarith
  have m := (realPeakPower (repLaw h lp) (zero_lt_one.trans ha)).2
  rw [List.length_replicate] at m
  rw [mul_assoc]
  exact (hs.2 _ lp).trans (m.trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)))

theorem localRegime (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p) :
    ∃ δ L : ℝ, 0<δ ∧ 0<L ∧
      (∀ a : ℝ, 1<a → ∀ s : Vec I, finiteBest h a s → dist s p < δ → a*dist s p ≤ L) ∧
      ∀ᶠ a : ℝ in atTop, ∀ r s : Vec I, finiteBest h a r → finiteBest h a s →
        dist r p < δ → dist s p < δ → r = s := by
  have fp := bestFull hh hp
  obtain ⟨c,pc,rise⟩ := cone hh cn hp
  obtain ⟨i,_,mi⟩ := exists_min_image univ p univ_nonempty
  let b := p i/2
  have pb : 0<b := half_pos (fp i)
  let δ := min b c
  have pd : 0<δ := lt_min pb pc
  have floorP (r : Vec I) (near : dist r p < δ) (j : I) : b ≤ r j := by
    have v := (dist_pi_lt_iff pd).mp near j
    rw [Real.dist_eq,abs_lt] at v
    have t : δ ≤ b := min_le_left _ _
    unfold b at *
    linarith [mi j (mem_univ _)]
  let L := (|Real.log ((outcomes I h).card:ℝ)|+1)/c
  have pl : 0<L := div_pos (by positivity) pc
  have rate (a : ℝ) (ha : 1<a) (s : Vec I) (hs : finiteBest h a s)
      (ds : dist s p < δ) : a*dist s p ≤ L := by
    by_cases ne : s=p
    · subst s; simpa using pl.le
    have fs : Full s := fun i => pb.trans_le (floorP s ds i)
    obtain ⟨z,hz,lo⟩ := rise s p ((lt_min_iff.mp ds).2) hs.1 fs hp.1 fp ne
    have m := Real.log_le_log (show 0<atom h s z from iidPos fs _ _ hz.1) (below hz.1 s)
    have w := (le_div_iff₀ (zero_lt_one.trans ha)).mp (logPeakGap ha hp hs).2
    unfold loss at lo
    rw [hz.2] at lo
    unfold top at lo m
    apply (le_div_iff₀ pc).mpr
    have x := mul_le_mul_of_nonneg_right lo (zero_lt_one.trans ha).le
    have y := mul_le_mul_of_nonneg_right m (zero_lt_one.trans ha).le
    linarith [le_abs_self (Real.log ((outcomes I h).card:ℝ))]
  refine ⟨δ,L,pd,pl,rate,?_⟩
  let C := ((outcomes I h).card:ℝ) * Real.exp (h*L/b)
  let D := C * h * (Fintype.card I:ℝ) / b
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop (D/c^2)]
    with a ha big r s hr hs dr ds
  by_contra ne
  have fr : Full r := fun i => pb.trans_le (floorP r dr i)
  have fs : Full s := fun i => pb.trans_le (floorP s ds i)
  obtain ⟨z,hz,lo⟩ := rise r s ((lt_min_iff.mp dr).2) hr.1 fr hs.1 fs ne
  have pos := zero_lt_one.trans ha
  have eq := (energySingle pos fr fs hz.1).trans
    (energyUpper ha hh hr hs pb (floorP r dr) (floorP s ds))
  have wt : cost h a s ≤ C * atom h s z ^ a :=
    weight ha fp hp.1 hs pb (floorP s ds) (rate a ha s hs ds) hz
  have v : 0 < atom h s z ^ a := Real.rpow_pos_of_pos (iidPos fs _ _ hz.1) _
  have small := mul_nonneg pc.le (dist_nonneg (x:=r) (y:=s))
  have l := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ small lo 2) (mul_pos v pos).le).trans
    ((energyLower a fr fs hz.1 (small.trans lo)).trans eq)
  have u := l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right wt (Nat.cast_nonneg _)) (by positivity))
  have x := mul_lt_mul_of_pos_right ((div_lt_iff₀ (pow_pos pc 2)).mp big)
    (mul_pos v (pow_pos (dist_pos.mpr ne) 2))
  unfold D at x
  simp only [div_eq_mul_inv] at u x
  linarith only [u,x]
#print axioms localRegime


omit [Nonempty I] in
lemma rotate (hr : finiteBest h a r) (σ : Equiv.Perm I) : finiteBest h a (r ∘ σ) := by
  refine ⟨permLaw σ hr.1,fun q lq => ?_⟩
  rw [iidPerm]
  exact hr.2 q lq

omit [DecidableEq I] [Nonempty I] in
lemma noMerge (p : Vec I) :
    ∀ᶠ q in 𝓝 p, ∀ i j, q i = q j → p i = p j := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases e : p i = p j
  · exact Eventually.of_forall fun _ _ => e
  have v : ContinuousAt (fun q : Vec I => q i - q j) p := by fun_prop
  filter_upwards [v.eventually (eventually_ne_nhds (sub_ne_zero.mpr e))] with _ ne h
  exact (ne (sub_eq_zero.mpr h)).elim

/-- For large real orders, one orbit of minimizers, with exactly the
levels of the limiting law and a uniform inverse-order error bound. -/
theorem eventualOrbit (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p) :
    ∃ L : ℝ, 0<L ∧ ∀ᶠ a : ℝ in atTop, 1<a ∧ ∃ q : Vec I,
      finiteBest h a q ∧ dist q p ≤ L/a ∧
      (∀ i j, q i = q j ↔ p i = p j) ∧
      (∀ r : Vec I, finiteBest h a r ↔ ∃ σ : Equiv.Perm I, r = q ∘ σ) := by
  obtain ⟨δ,L,pd,pl,rate,loc⟩ := localRegime hh cn hp
  obtain ⟨ε,pe,distinct⟩ := Metric.eventually_nhds_iff.mp (noMerge p)
  let t := min δ ε
  have pt : 0<t := lt_min pd pe
  refine ⟨L,pl,?_⟩
  filter_upwards [loc,orbitLocalization hh cn hp pt,eventually_gt_atTop (1:ℝ)]
    with a uniq close ha
  have align (r : Vec I) (hr : finiteBest h a r) :
      ∃ σ : Equiv.Perm I, dist (r ∘ σ.symm) p < t := by
    obtain ⟨σ,z⟩ := close r hr
    refine ⟨σ,(dist_pi_lt_iff pt).mpr (fun i => ?_)⟩
    simpa using (dist_pi_lt_iff pt).mp z (σ.symm i)
  obtain ⟨s,hs⟩ := finiteAttained (I:=I) h ha
  obtain ⟨π,m⟩ := align s hs
  let q := s ∘ π.symm
  have bestQ : finiteBest h a q := rotate hs π.symm
  have near : dist q p < δ := (lt_min_iff.mp m).1
  refine ⟨ha,q,bestQ,(le_div_iff₀ (zero_lt_one.trans ha)).mpr (by
    rw [mul_comm]; exact rate a ha q bestQ near),?_,?_⟩
  · intro i j
    refine ⟨distinct (lt_min_iff.mp m).2 i j,fun eq => ?_⟩
    let σ := Equiv.swap i j
    have same : ∀ k, p (σ k) = p k := by
      intro k
      by_cases x : k=i
      · subst k; simpa [σ] using eq.symm
      by_cases y : k=j
      · subst k; simpa [σ] using eq
      simp [σ,Equiv.swap_apply_of_ne_of_ne x y]
    have d : dist (q ∘ σ) p < δ := by
      apply (dist_pi_lt_iff pd).mpr
      intro k
      have v := (dist_pi_lt_iff pd).mp near (σ k)
      rwa [same k] at v
    have w := uniq q (q ∘ σ) bestQ (rotate bestQ σ) near d
    simpa [σ] using congrFun w i
  intro r
  constructor
  · intro hr
    obtain ⟨σ,d⟩ := align r hr
    have eq := uniq (r ∘ σ.symm) q (rotate hr σ.symm) bestQ (lt_min_iff.mp d).1 near
    exact ⟨σ,funext fun i => by simpa using congrFun eq (σ i)⟩
  rintro ⟨σ,rfl⟩
  exact rotate bestQ σ
#print axioms eventualOrbit
end High
end
noncomputable section
namespace FourFive
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
lemma weightedBounds {x y n : ℕ} (hx : 0 < x) (hy : 0 < y) (hn : n < D)
    {rows : List Row} (h : ∀ r ∈ rows, 0 < r.2.1) :
    (approx n 0 x y rows:ℝ) ≤ (S:ℝ)^16 * score x y (order n) rows ∧
    (S:ℝ)^16 * score x y (order n) rows ≤ (approx n 1 x y rows:ℝ) := by
  have comp (r : Row) (hr : r ∈ rows) :=
    bounds (x:=baseNum x y r.1) (y:=baseDen x y r.2.1)
      (by unfold baseNum; positivity)
      (by have := h r hr; unfold baseDen; positivity)
      depth n (Nat.mul_mod_right D n) hn
  unfold approx score
  rw [← List.sum_map_mul_left]
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_pow]
  constructor
  · apply List.sum_le_sum
    intro r hr
    rw [scaleEq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (comp r hr).1 _) (by positivity)
  · apply List.sum_le_sum
    intro r hr
    rw [scaleEq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold valAt; positivity) (comp r hr).2 _) (by positivity)


def heavyRows := types.map fun r => (r.1,r.2.1,r.1*r.2.2)
def moment (a : ℝ) := score X Y a heavyRows
def residual (a : ℝ) := moment a / score X Y a - 4 * input X Y 0

lemma exactMoment (a : ℝ) :
    (∑ z ∈ Direct.outcomes (Fin 5) 4, Direct.mass witness z ^ a * (z 0:ℝ)) =
      (24/625:ℝ)^a * moment a := by
  have full : Direct.outcomes (Fin 5) 4 = (counts 5 4).toFinset := by
    ext z
    rw [Direct.memOut,List.mem_toFinset,countsMem]
    rfl
  let g := fun (j f : ℕ) => base X Y (j,f,1)^a * (j:ℝ)
  have aux (z : Direct.Count (Fin 5)) (hz : z ∈ Direct.outcomes (Fin 5) 4) :
      Direct.mass witness z ^ a * (z 0:ℝ) = (24/625:ℝ)^a * g (z 0) (denom z) := by
    unfold witness
    rw [exactMass z ((Direct.memOut z 4).mp hz),
      Real.mul_rpow (by norm_num) (by unfold base; positivity),mul_assoc]
  rw [sum_congr rfl aux,← mul_sum,full,List.sum_toFinset _ (countsNodup 5 4),histogram g]
  unfold moment score heavyRows
  simp only [List.map_map,Function.comp_def,g,Nat.cast_mul]
  congr 2
  apply List.map_congr_left
  intro r _
  unfold base
  ring

lemma scorePosAt (a : ℝ) :
    0 < score X Y a ∧ 0 < score 1 1 a := by
  have aux (x y : ℕ) (px : 0<x) (py : 0<y) : 0<score x y a := by
    have t : ∀ rows : List Row, 0 ≤ score x y a rows := by
      intro rows
      induction rows with
      | nil => simp [score]
      | cons r rs ih =>
        simp only [score,List.map_cons,List.sum_cons]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg (by unfold base; positivity) _)) ih
    have f (r : Row) (rows : List Row) (hr : 0<r.2.2) (d : 0<r.2.1) :
        0<score x y a (r::rows) := by
      simp only [score,List.map_cons,List.sum_cons]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (Nat.cast_pos.mpr hr) (Real.rpow_pos_of_pos (by unfold base baseNum baseDen; positivity) _))
        (t rows)
    exact f (0,24,4) types.tail (by decide) (by decide)
  exact ⟨aux X Y (by decide +kernel) (by decide +kernel),aux 1 1 (by decide) (by decide)⟩

lemma decreasingRows {rows : List Row} (ok : ∀ r ∈ rows, 0 < base X Y r ∧ base X Y r ≤ rho)
    {a b : ℝ} (le : a≤b) : score X Y b rows ≤ score X Y a rows := by
  apply List.sum_le_sum
  intro r hr
  obtain ⟨p,q⟩ := ok r hr
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge p (q.trans (by norm_num [rho])) le) (by positivity)

lemma bracketBounds {a : ℝ} (lo : order nLo ≤ a) (hi : a ≤ order nHi) :
    (approx nHi 0 X Y types:ℝ) ≤ (S:ℝ)^16 * score X Y a ∧
    (S:ℝ)^16 * score X Y a ≤ (approx nLo 1 X Y types:ℝ) ∧
    (firstMoment nHi 0:ℝ) ≤ (S:ℝ)^16 * moment a ∧
    (S:ℝ)^16 * moment a ≤ (firstMoment nLo 1:ℝ) := by
  have sm : nLo<D := by decide +kernel
  have bg : nHi<D := by decide +kernel
  have x : 0<X := by decide +kernel
  have y : 0<Y := by decide +kernel
  have u : ∀ r ∈ heavyRows, 0<r.2.1 := by decide +kernel
  have v : ∀ r ∈ heavyRows, 0 < base X Y r ∧ base X Y r ≤ rho := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact peakBound t ht
  have m : 0 ≤ (S:ℝ)^16 := by positivity
  exact ⟨(scoreBounds x y bg).1.trans (mul_le_mul_of_nonneg_left (decreasingRows peakBound hi) m),
    (mul_le_mul_of_nonneg_left (decreasingRows peakBound lo) m).trans (scoreBounds x y sm).2,
    (weightedBounds x y bg u).1.trans (mul_le_mul_of_nonneg_left (decreasingRows v hi) m),
    (mul_le_mul_of_nonneg_left (decreasingRows v lo) m).trans (weightedBounds x y sm u).2⟩


lemma intervalArithmetic {A B L U l u t j : ℝ}
    (pa : 0<A) (pb : 0<B) (pt : 0<t) (low : L≤t) (high : t≤U) (a : l≤j) (b : j≤u)
    (h : 10^19*(4*A*U)+B*U < 10^19*(B*l))
    (k : 10^19*(B*u) < 10^19*(4*A*L)+2*B*L) :
    1/10^19 < j/t-4*(A/B) ∧ j/t-4*(A/B) < 2/10^19 := by
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pt]
    field_simp
    linarith only [h,mul_le_mul_of_nonneg_left high pa.le,
      mul_le_mul_of_nonneg_left high pb.le,mul_le_mul_of_nonneg_left a pb.le]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ pt]
  field_simp
  linarith only [k,mul_le_mul_of_nonneg_left low pa.le,
    mul_le_mul_of_nonneg_left low pb.le,mul_le_mul_of_nonneg_left b pb.le]

theorem residualBounds {a : ℝ} (lo : order nLo ≤ a) (hi : a ≤ order nHi) :
    1/10^19 < residual a ∧ residual a < 2/10^19 := by
  obtain ⟨l,u,m,n⟩ := bracketBounds lo hi
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by decide +kernel)
  have yp : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by decide +kernel)
  have sp : 0<(S:ℝ) := by exact_mod_cast (show 0<S by decide +kernel)
  have sc := pow_pos sp 16
  have e := intervalArithmetic xp (show 0<(X:ℝ)+4*Y by positivity)
    (mul_pos sc (scorePosAt a).1) l u m n
    (by exact_mod_cast gradientIntegers.1) (by exact_mod_cast gradientIntegers.2)
  rw [mul_div_mul_left _ _ sc.ne'] at e
  unfold residual input
  rw [Fin.cons_zero]
  exact e

lemma gapArithmetic {x y t l u w : ℝ} (px : 0<x) (py : 0<y) (pt : 0<t)
    (g : 10^31*u+w < 10^31*l) (u1 : t*x≤u) (l1 : l≤t*y) (w1 : t*y≤w) :
    1/10^31 < Real.log y-Real.log x := by
  have r := Real.log_le_sub_one_of_pos (div_pos px py)
  rw [Real.log_div px.ne' py.ne'] at r
  have eq : x/y < 1-1/10^31 := by
    rw [div_lt_iff₀ py]
    apply lt_of_mul_lt_mul_left _ pt.le
    linarith
  linarith

theorem witnessLogGap :
    1/10^31 < Real.log (Direct.powerSum (order nLo) witness) -
      Real.log (Direct.powerSum (order nLo) uniform) := by
  have p := scorePosAt (order nLo)
  have sm : nLo<D := by decide +kernel
  have g := scoreBounds (x:=X) (y:=Y) (by decide +kernel) (by decide +kernel) sm
  have s : 0<(S:ℝ) := by exact_mod_cast (show 0<S by decide +kernel)
  have e := gapArithmetic p.2 p.1 (pow_pos s 16) (u:=(approx nLo 1 1 1 types:ℝ))
    (by exact_mod_cast gapIntegers) (scoreBounds (by decide) (by decide) sm).2 g.1 g.2
  unfold witness uniform
  rw [exactPower,exactPower,Real.log_mul (by positivity) p.1.ne',
      Real.log_mul (by positivity) p.2.ne',add_sub_add_left_eq_sub]
  exact e
#print axioms residualBounds
#print axioms witnessLogGap


open Direct in
lemma momentOptimal {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {n : ℕ} {r : Vec I} {a : ℝ} (ha : 1<a) (o : finiteBest (n+1) a r) (i : I) :
    (∑ z ∈ outcomes I (n+1), mass (List.replicate (n+1) r) z ^ a * (z i:ℝ)) =
      powerSum a (List.replicate (n+1) r) * (((n:ℝ)+1)*r i) := by
  have m := tiltedCenter ha o i
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at m
  rwa [powerSum,List.length_replicate]

theorem neverOptimal {a : ℝ} (lo : order nLo ≤ a) (hi : a ≤ order nHi) :
    ¬ Direct.finiteBest 4 a (input X Y) := by
  intro o
  have ha : 1<a := lt_of_lt_of_le (by norm_num [order,D,depth,nLo]) lo
  have eq : (∑ z ∈ Direct.outcomes (Fin 5) 4, Direct.mass witness z ^ a * (z 0:ℝ)) =
      Direct.powerSum a witness * (4*input X Y 0) := by
    have e := momentOptimal (n:=3) ha o 0
    norm_num only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] at e
    exact e
  rw [exactMoment, witness,exactPower,mul_assoc] at eq
  have m := mul_left_cancel₀ (show (24/625:ℝ)^a ≠ 0 by positivity) eq
  have v : residual a = 0 := by
    rw [residual,m,mul_div_cancel_left₀ _ (scorePosAt a).1.ne',sub_self]
  have l := (residualBounds lo hi).1
  rw [v] at l
  norm_num at l

open Direct in
lemma commonOfBits {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r : Vec I}
    {a : ℝ} (ha : 1<a) (lr : Law r)
    (all : ∀ xs : List (Vec I), xs.length=n → (∀ p ∈ xs, Law p) →
      renyiBits a xs ≤ renyiBits a (List.replicate n r)) : finiteBest n a r := by
  refine ⟨lr,fun s ls => le_of_not_gt fun gt => ?_⟩
  exact (bitsLess (powerPos (repLaw n ls) a) gt ha).not_ge
    (all _ (List.length_replicate ..) (repLaw n ls))

theorem strictlyEarlier :
    ∃ c : ℝ, order nLo < c ∧ c < order nHi ∧ firstLoss < c ∧
      Direct.renyiBits c uniform = Direct.renyiBits c witness ∧
      (∀ a : ℝ, 13 ≤ a → a < c → Direct.renyiBits a witness < Direct.renyiBits a uniform) ∧
      (∀ a : ℝ, c < a → Direct.renyiBits a uniform < Direct.renyiBits a witness) := by
  obtain ⟨c,lo,hi,tie,pre,post⟩ := witnessCrossing
  refine ⟨c,lo,hi,?_,tie,pre,post⟩
  by_contra! early
  have big : 3 ≤ c := le_trans (by norm_num [order,D,depth,nLo]) lo.le
  have law : Direct.Law (input X Y) :=
    genuineLaws.2.2.1 _ (by simp [witness,draws])
  refine neverOptimal lo.le hi.le (commonOfBits (by linarith) law ?_)
  intro xs len valid
  exact (uniformThroughFirstLoss big early xs len valid).trans_eq tie

#print axioms neverOptimal
#print axioms strictlyEarlier


/-- The squared norm for a symmetric log-coordinate gradient with
heavy component a times the residual and four equal light components. -/
theorem gradientBound {a : ℝ} (lo : order nLo ≤ a) (hi : a ≤ order nHi) :
    (5/4:ℝ) * (a*residual a)^2 < 1/10^35 := by
  have q : 0 < a := lt_of_lt_of_le (by norm_num [order,D,depth,nLo]) lo
  have p : a<14 := lt_of_le_of_lt hi (by norm_num [order,D,depth,nHi])
  obtain ⟨x,y⟩ := residualBounds lo hi
  have z : 0 < residual a := lt_trans (by norm_num) x
  have up := (mul_lt_mul_of_pos_right p z).trans (mul_lt_mul_of_pos_left y (by norm_num))
  have t := pow_lt_pow_left₀ up (mul_pos q z).le (show (2:ℕ)≠0 by decide)
  linarith only [t]

theorem excludeAtLeft {v g d : ℝ}
    (geom : g^2 ≤ (5/4:ℝ) * (order nLo * residual (order nLo))^2)
    (support : Real.log (Direct.powerSum (order nLo) witness) -
      Real.log (Direct.powerSum (order nLo) uniform) - g*d + d^2/2 ≤ v) : 0 < v :=
  quadraticExclusion witnessLogGap
    (geom.trans_lt (gradientBound le_rfl (by norm_num [order,D,depth,nLo,nHi]))) support

#print axioms gradientBound
#print axioms excludeAtLeft
end FourFive
end

noncomputable section
namespace Expansion
open Direct High Finset Filter Topology
set_option maxHeartbeats 900000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q x y : Vec I} {a B : ℝ} {h : ℕ}

def modes (h : ℕ) (p : Vec I) := (outcomes I h).filter (fun z => atom h p z = top h p)
def dir (h : ℕ) (p : Vec I) (z : Count I) (i : I) := (z i:ℝ) - h*p i
def lin (h : ℕ) (p : Vec I) (z : Count I) (x : Vec I) := ∑ i, dir h p z i * x i
def part (h : ℕ) (p x : Vec I) := ∑ z ∈ modes h p, Real.exp (lin h p z x)
def phi (h : ℕ) (p x : Vec I) := Real.log (part h p x)
def grad (h : ℕ) (p x : Vec I) : Vec I := fun i =>
  ∑ z ∈ modes h p, Real.exp (lin h p z x) * dir h p z i
def plane (I : Type) [Fintype I] := {w : Vec I | ∑ i, w i = 0}
def meanP (p x : Vec I) := ∑ i, p i*x i

omit [DecidableEq I] [Nonempty I] in
lemma coord (x : Vec I) (i : I) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

omit [DecidableEq I] [Nonempty I] in
lemma linSub (h : ℕ) (p x y : Vec I) (z : Count I) :
    lin h p z (x-y) = lin h p z x - lin h p z y := by
  simp only [lin,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [DecidableEq I] [Nonempty I] in
lemma linSmul (h : ℕ) (p x : Vec I) (z : Count I) (t : ℝ) :
    lin h p z (t • x) = t * lin h p z x := by
  unfold lin
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring

omit [Nonempty I] in
lemma linEq (p x : Vec I) {z : Count I} (hz : z ∈ outcomes I h) :
    lin h p z x = ∑ i, (z i:ℝ) * (x i - meanP p x) := by
  have t : ∑ i, (z i:ℝ) = h := by exact_mod_cast (show ∑ i, z i = h from (memOut ..).mp hz)
  simp only [lin,dir,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,t]
  rw [meanP,mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => by ring)

theorem spans (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p)
    (hx : x ∈ plane I) (ne : x ≠ 0) :
    ∃ z ∈ modes h p, 0 < lin h p z x := by
  let m := meanP p x
  let w : Vec I := fun i => p i * (x i-m)
  have fw := bestFull hh hp
  have sz : ∑ i, w i = 0 := by simp [w,mul_sub,sum_sub_distrib,← sum_mul,hp.1.2,m,meanP]
  have nz : w ≠ 0 := by
    intro e
    have eq (i : I) : x i=m := sub_eq_zero.mp ((mul_eq_zero.mp
      (show p i*(x i-m)=0 from congrFun e i)).resolve_left (fw i).ne')
    have u : ∑ _i : I, m = (0:ℝ) := (sum_congr rfl (fun i _ => (eq i).symm)).trans hx
    rw [sum_const,card_univ,nsmul_eq_mul] at u
    have pos : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    exact ne (funext fun i => (eq i).trans ((mul_eq_zero.mp u).resolve_left pos.ne'))
  have pw := norm_pos_iff.mpr nz
  have sw : ∑ i, (‖w‖⁻¹ • w) i = 0 := by simp [← mul_sum,sz]
  obtain ⟨z,hz,v⟩ := rising hh cn hp sw (by rw [norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr pw).le,inv_mul_cancel₀ pw.ne'])
  refine ⟨z,mem_filter.mpr hz,?_⟩
  apply pos_of_mul_pos_right _ (inv_pos.mpr pw).le
  rw [linEq p x hz.1,mul_sum]
  refine v.trans_eq (sum_congr rfl fun i _ => ?_)
  change (z i:ℝ) * (‖w‖⁻¹ * (p i * (x i-m)) / p i) = ‖w‖⁻¹ * (z i * (x i-m))
  have := fw i
  field_simp

lemma momentDot (h : ℕ) (p x y : Vec I) :
    ∑ i, grad h p x i * y i =
      ∑ z ∈ modes h p, Real.exp (lin h p z x) * lin h p z y := by
  unfold grad lin
  simp_rw [sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

lemma uniqPhi (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p)
    (hx : x ∈ plane I) (zero : grad h p x = 0)
    (hy : y ∈ plane I) (ne : y ≠ x) : phi h p x < phi h p y := by
  have t : y-x ∈ plane I := by
    change ∑ i, (y-x) i = 0
    simp only [Pi.sub_apply,sum_sub_distrib,show ∑ i, y i = 0 from hy,
      show ∑ i, x i = 0 from hx,sub_zero]
  obtain ⟨z,hz,l⟩ := spans hh cn hp t (sub_ne_zero.mpr ne)
  apply Real.log_lt_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨z,hz⟩)
  have e := momentDot h p x (y-x)
  rw [zero] at e
  simp only [Pi.zero_apply,zero_mul,sum_const_zero] at e
  unfold part
  rw [← add_zero (∑ u ∈ modes h p, Real.exp (lin h p u x)),e,← sum_add_distrib]
  have a (u : Count I) : Real.exp (lin h p u y) =
      Real.exp (lin h p u x) * Real.exp (lin h p u (y-x)) := by
    rw [← Real.exp_add,linSub,add_sub_cancel]
  have b (u : Count I) : Real.exp (lin h p u x) + Real.exp (lin h p u x) * lin h p u (y-x) =
      Real.exp (lin h p u x) * (lin h p u (y-x) + 1) := by ring
  apply sum_lt_sum
  · intro u _
    rw [b,a]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
  exact ⟨z,hz,by rw [b,a]; exact mul_lt_mul_of_pos_left (Real.add_one_lt_exp l.ne') (Real.exp_pos _)⟩
#print axioms uniqPhi


def box (I : Type) [Fintype I] (B : ℝ) := Metric.closedBall (0:Vec I) B ∩ plane I

omit [DecidableEq I] [Nonempty I] in
lemma compactBox (I : Type) [Fintype I] (B : ℝ) : IsCompact (box I B) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

lemma expSlope (s t : ℝ) :
    min (Real.exp s) (Real.exp t) * (s-t)^2 ≤ (Real.exp s-Real.exp t)*(s-t) := by
  have u (a b : ℝ) : Real.exp b * (a-b) ≤ Real.exp a - Real.exp b := by
    have l := Real.add_one_le_exp (a-b)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at l
    linarith
  rcases le_total t s with h|h
  · rw [min_eq_right (Real.exp_le_exp.mpr h),sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (u s t) (sub_nonneg.mpr h)
  rw [min_eq_left (Real.exp_le_exp.mpr h),sub_sq_comm,sq,← mul_assoc]
  convert mul_le_mul_of_nonneg_right (u t s) (sub_nonneg.mpr h) using 1
  ring

def curvature (h : ℕ) (p : Vec I) (v : (Vec I × Vec I) × Vec I) :=
  ∑ z ∈ modes h p, min (Real.exp (lin h p z v.1.1)) (Real.exp (lin h p z v.1.2)) *
    (lin h p z v.2)^2

lemma curvatureLower (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p) (B : ℝ) :
    ∃ c : ℝ, 0<c ∧ ∀ x ∈ box I B, ∀ y ∈ box I B, ∀ v ∈ plane I,
      ‖v‖ = 1 → c ≤ curvature h p ((x,y),v) := by
  let S := Metric.sphere (0:Vec I) 1 ∩ plane I
  let K := (box I B ×ˢ box I B) ×ˢ S
  have cs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have ck : IsCompact K := ((compactBox I B).prod (compactBox I B)).prod cs
  have cont : Continuous (curvature h p) := by unfold curvature lin; fun_prop
  suffices g : ∃ c : ℝ, 0<c ∧ ∀ v ∈ K, c ≤ curvature h p v by
    obtain ⟨c,hc,b⟩ := g
    exact ⟨c,hc,fun x hx y hy v hv n => b ((x,y),v)
      ⟨⟨hx,hy⟩,by simpa [Metric.mem_sphere] using n,hv⟩⟩
  by_cases ne : K.Nonempty
  · obtain ⟨v,hv,m⟩ := ck.exists_isMinOn ne cont.continuousOn
    have nz : v.2 ≠ 0 := by
      have n : ‖v.2‖ = 1 := by simpa [Metric.mem_sphere] using hv.2.1
      exact norm_ne_zero_iff.mp (by rw [n]; norm_num)
    obtain ⟨z,hz,pos⟩ := spans hh cn hp hv.2.2 nz
    refine ⟨curvature h p v,?_,fun _ h => m h⟩
    exact sum_pos' (fun _ _ => mul_nonneg (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
      (sq_nonneg _)) ⟨z,hz,mul_pos (lt_min (Real.exp_pos _) (Real.exp_pos _)) (pow_pos pos 2)⟩
  exact ⟨1,one_pos,fun v hv => (ne ⟨v,hv⟩).elim⟩

theorem inverseBound (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p) (B : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ x ∈ box I B, ∀ y ∈ box I B, grad h p y = 0 →
      ‖x-y‖ ≤ K * ‖grad h p x‖ := by
  obtain ⟨c,pc,m⟩ := curvatureLower hh cn hp B
  have pn : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card I:ℝ)/c,div_pos pn pc,fun x hx y hy e => ?_⟩
  let d := ‖x-y‖
  by_cases eq : x=y
  · rw [eq,sub_self,norm_zero]; positivity
  have pd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  let w := d⁻¹ • (x-y)
  have sw : w ∈ plane I := by
    change ∑ i, w i = 0
    simp [w,← mul_sum,sum_sub_distrib,show ∑ i, x i = 0 from hx.2,show ∑ i, y i = 0 from hy.2]
  have nw : ‖w‖=1 := by
    rw [show w=d⁻¹ • (x-y) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pd).le]
    exact inv_mul_cancel₀ pd.ne'
  have low := mul_le_mul_of_nonneg_right (m x hx y hy w sw nw) (sq_nonneg d)
  have le : c*d^2 ≤ ∑ i, grad h p x i * (x-y) i := by
    rw [momentDot]
    have v := momentDot h p y (x-y)
    simp only [e,Pi.zero_apply,zero_mul,sum_const_zero] at v
    rw [← sub_zero (∑ z ∈ modes h p, Real.exp (lin h p z x) * lin h p z (x-y)),v,
      ← sum_sub_distrib]
    refine low.trans ?_
    unfold curvature
    rw [sum_mul]
    apply sum_le_sum
    intro z _
    have u : lin h p z w * d = lin h p z (x-y) := by
      rw [show w=d⁻¹ • (x-y) from rfl,linSmul,mul_comm _ d,← mul_assoc,mul_inv_cancel₀ pd.ne',one_mul]
    dsimp only
    rw [mul_assoc,← mul_pow,u,← sub_mul,linSub]
    exact expSlope _ _
  have upper : ∑ i, grad h p x i * (x-y) i ≤ (Fintype.card I:ℝ)*(‖grad h p x‖*d) := by
    simp only [← card_univ,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (coord _ _) (coord _ _) (abs_nonneg _) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ pd
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ pc]
  change d * d * c ≤ _
  linarith only [le.trans upper]
#print axioms inverseBound


def avg (v : Vec I) := (∑ i, v i) / (Fintype.card I:ℝ)
def center (v : Vec I) : Vec I := fun i => v i - avg v
def theta (q : Vec I) := center (fun i => Real.log (q i))
def raw (a : ℝ) (p q : Vec I) : Vec I := fun i => a*(Real.log (q i)-Real.log (p i))
def scaled (a : ℝ) (p q : Vec I) := center (raw a p q)
def first (p y : Vec I) : Vec I := fun i => p i*(y i - meanP p y)

omit [DecidableEq I] [Nonempty I] in
lemma scaledEq (a : ℝ) (p q : Vec I) :
    scaled a p q = a • (theta q - theta p) := by
  funext i
  simp only [scaled,theta,center,avg,raw,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← mul_sum,sum_sub_distrib]
  ring

omit [DecidableEq I] in
lemma centered (v : Vec I) : center v ∈ plane I := by
  have pn : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  change ∑ i, center v i = 0
  rw [show center v = fun i => v i - avg v from rfl,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,avg,mul_div_cancel₀ _ pn.ne',sub_self]

omit [DecidableEq I] [Nonempty I] in
lemma meanCenter (lp : Law p) (v : Vec I) :
    meanP p (center v) = meanP p v - avg v := by
  simp only [meanP,center,mul_sub,sum_sub_distrib,← sum_mul,lp.2,one_mul]

def gap (h : ℕ) (p : Vec I) (z : Count I) := Real.log (top h p) - Real.log (atom h p z)
def taper (h : ℕ) (p : Vec I) (a : ℝ) (z : Count I) := Real.exp (-(a * gap h p z))

lemma factor (lp : Law p) (fp : Full p) (fq : Full q) {z : Count I} (hz : z ∈ outcomes I h)
    (a : ℝ) :
    Real.exp (lin h p z (scaled a p q)) * taper h p a z =
    Real.exp (-h * meanP p (raw a p q) - a*Real.log (top h p)) * atom h q z ^ a := by
  have e : lin h p z (scaled a p q) = a * loss h q p z - h * meanP p (raw a p q) := by
    rw [linEq p _ hz,scaled,meanCenter lp,lossEq fq fp hz,mul_sum]
    have t : ∑ i, (z i:ℝ) = h := by exact_mod_cast (show ∑ i, z i = h from (memOut ..).mp hz)
    rw [← t,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [center,raw]
    ring
  rw [taper,e,Real.rpow_def_of_pos (show 0 < atom h q z from iidPos fq _ _ hz),
    ← Real.exp_add,← Real.exp_add]
  unfold loss gap
  congr 1
  ring

lemma equilibrium (hh : 0<h) (lp : Law p) (fp : Full p)
    (ha : 1<a) (fq : Full q) (o : finiteBest h a q) (i : I) :
    ∑ z ∈ outcomes I h, Real.exp (lin h p z (scaled a p q)) *
        taper h p a z * dir h q z i = 0 := by
  let k := Real.exp (-(h:ℝ) * meanP p (raw a p q) - a*Real.log (top h p))
  have eq : ∑ z ∈ outcomes I h, atom h q z ^ a * dir h q z i = 0 := by
    cases h with
    | zero => omega
    | succ n =>
      unfold dir
      rw [Nat.cast_succ]
      exact tiltedCenter ha o i
  rw [← mul_zero k,← eq,mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [factor lp fp fq hz,mul_assoc]

lemma decay {a g : ℝ} (hg : 0<g) :
    a * Real.exp (-(a*g)) ≤ 1/g := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hg,one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

def budget (h : ℕ) (p : Vec I) (L : ℝ) (x : Vec I) : Vec I := fun i =>
  ∑ z ∈ outcomes I h, Real.exp (lin h p z x) * (h*L + |dir h p z i| / gap h p z)

lemma scalar {a g e v w t : ℝ} (pa : 0<a) (pg : 0≤g) (pe : 0≤e)
    (bound : a*|v-w| ≤ t) :
    |a*((if g=0 then e*v else 0) - e*Real.exp (-(a*g))*w)| ≤ e*(t+|v|/g) := by
  have pt := (mul_nonneg pa.le (abs_nonneg _)).trans bound
  rcases pg.eq_or_lt with eq|pos
  · subst g
    simp only [mul_zero,neg_zero,Real.exp_zero,mul_one,ite_true,div_zero,add_zero,← mul_sub,
      abs_mul,abs_of_pos pa,abs_of_nonneg pe]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left bound pe
  rw [ite_eq_right pos.ne',zero_sub,abs_mul,abs_neg,abs_mul,abs_mul,abs_of_pos pa,abs_of_nonneg pe,
    abs_of_pos (Real.exp_pos _)]
  have x := decay (a:=a) pos
  have y : Real.exp (-(a*g)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos pa pos).le)
  have d : |w| ≤ |v|+|v-w| := by
    simpa [abs_sub_comm w v] using (abs_add_le v (w-v))
  have m := mul_le_mul_of_nonneg_left d (mul_pos pa (Real.exp_pos (-(a*g)))).le
  have u := mul_le_mul_of_nonneg_right x (abs_nonneg v)
  have l := mul_le_mul_of_nonneg_right y (mul_nonneg pa.le (abs_nonneg (v-w)))
  rw [show a*(e*Real.exp (-(a*g))*|w|) = e*(a*Real.exp (-(a*g))*|w|) by ring]
  apply mul_le_mul_of_nonneg_left _ pe
  rw [div_eq_mul_inv]
  rw [one_div] at u
  linarith only [m,u,l,bound]

set_option maxHeartbeats 200000
lemma pointwise (lp : Law p) (fp : Full p) (ha : 1<a)
    {L : ℝ} (rate : a * dist q p ≤ L) (x : Vec I) (i : I)
    {z : Count I} (hz : z ∈ outcomes I h) :
    |a*((if atom h p z = top h p then Real.exp (lin h p z x)*dir h p z i else 0) -
    Real.exp (lin h p z x)*taper h p a z*dir h q z i)| ≤
      Real.exp (lin h p z x)*(h*L+|dir h p z i|/gap h p z) := by
  have pa := zero_lt_one.trans ha
  have m := below hz p
  have ap : 0<atom h p z := iidPos fp _ _ hz
  have tp : 0 < top h p := peakPos (repLaw h lp)
  have pg : 0≤gap h p z := sub_nonneg.mpr (Real.log_le_log ap m)
  have eq : atom h p z = top h p ↔ gap h p z = 0 := by
    rw [gap,sub_eq_zero]
    constructor
    · intro e; rw [e]
    intro e
    exact m.antisymm ((Real.log_le_log_iff tp ap).mp e.le)
  have b : a*|dir h p z i - dir h q z i| ≤ h*L := by
    have v : |q i-p i| ≤ dist q p := by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _
    rw [show dir h p z i - dir h q z i = h*(q i-p i) by unfold dir; ring,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg h),mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left v pa.le).trans rate)
      (Nat.cast_nonneg _)
  simp only [eq,taper]
  exact scalar pa pg (Real.exp_pos (lin h p z x)).le b

omit [DecidableEq I] [Nonempty I] in
lemma normBudget (a : ℝ) (v u : Vec I) (ha : 0<a) (le : ∀ i, |a*v i| ≤ u i) :
    a*‖v‖ ≤ ‖u‖ := by
  rw [← Real.norm_of_nonneg ha.le,← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (le i).trans ((le_abs_self _).trans (coord u i))

lemma residual (hh : 0<h) (lp : Law p) (fp : Full p)
    (ha : 1<a) (fq : Full q) (o : finiteBest h a q)
    {L : ℝ} (rate : a * dist q p ≤ L) :
    a * ‖grad h p (scaled a p q)‖ ≤ ‖budget h p L (scaled a p q)‖ := by
  apply normBudget _ _ _ (zero_lt_one.trans ha)
  intro i
  let x := scaled a p q
  have e : grad h p x i =
      ∑ z ∈ outcomes I h, ((if atom h p z = top h p then Real.exp (lin h p z x)*dir h p z i else 0)
      - Real.exp (lin h p z x)*taper h p a z*dir h q z i) := by
    rw [sum_sub_distrib,show (∑ z ∈ outcomes I h, Real.exp (lin h p z x)*taper h p a z*dir h q z i) = 0
      from equilibrium hh lp fp ha fq o i,sub_zero,grad,modes,sum_filter]
  change |a*grad h p x i| ≤ budget h p L x i
  rw [e,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => pointwise lp fp ha rate x i hz)
#print axioms residual
set_option maxHeartbeats 900000
omit [DecidableEq I] in
lemma avgBound (v : Vec I) : |avg v| ≤ ‖v‖ := by
  have pn : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg,abs_div,abs_of_pos pn,div_le_iff₀ pn,mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_univ,nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i => |v i|) ‖v‖ (fun i _ => coord v i)

lemma logBound {r s b d : ℝ} (pb : 0<b) (pr : b≤r) (ps : b≤s) (u : |r-s| ≤ d) :
    |Real.log r-Real.log s| ≤ d/b := by
  have dp := (abs_nonneg _).trans u
  have a := pb.trans_le pr
  have c := pb.trans_le ps
  rw [abs_le]
  have v := abs_le.mp u
  constructor
  · have z := (logUpper c a).trans ((div_le_div_of_nonneg_right
      (show s-r≤d by linarith) a.le).trans (div_le_div_of_nonneg_left dp pb pr))
    linarith
  exact (logUpper a c).trans ((div_le_div_of_nonneg_right v.2 c.le).trans
    (div_le_div_of_nonneg_left dp pb ps))

omit [DecidableEq I] in
lemma scaledBound {b L : ℝ} (pb : 0<b) (pl : 0<L) (pa : 0<a)
    (pr : ∀ i, b ≤ p i) (qr : ∀ i, b ≤ q i) (rate : a * dist q p ≤ L) :
    scaled a p q ∈ box I (2*(L/b)) := by
  have v : ‖raw a p q‖ ≤ L/b := by
    apply (pi_norm_le_iff_of_nonneg (div_pos pl pb).le).mpr
    intro i
    have u : |q i-p i| ≤ dist q p := by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _
    rw [Real.norm_eq_abs,raw,abs_mul,abs_of_pos pa]
    refine (mul_le_mul_of_nonneg_left (logBound pb (qr i) (pr i) u) pa.le).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right rate pb.le
  refine ⟨?_,centered _⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2*(L/b))).mpr
  intro i
  rw [Real.norm_eq_abs,scaled,center,two_mul]
  exact (abs_sub _ _).trans (add_le_add ((coord _ i).trans v) ((avgBound _).trans v))


def aligned (h : ℕ) (p : Vec I) (a : ℝ) (q : Vec I) :=
  finiteBest h a q ∧ (∀ i j, q i = q j ↔ p i = p j) ∧
    (∀ r : Vec I, finiteBest h a r ↔ ∃ σ : Equiv.Perm I, r = q ∘ σ)

theorem controlled (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p) :
    ∃ b L B C : ℝ, 0<b ∧ 0<L ∧ 0<C ∧ (∀ i, b≤p i) ∧
      ∀ᶠ a : ℝ in atTop, 1<a ∧ ∃ q : Vec I, aligned h p a q ∧
        (∀ i, b ≤ q i) ∧ a * dist q p ≤ L ∧ scaled a p q ∈ box I B ∧
          a * ‖grad h p (scaled a p q)‖ ≤ C := by
  obtain ⟨L,pl,ev⟩ := eventualOrbit hh cn hp
  obtain ⟨i,_,mi⟩ := exists_min_image univ p univ_nonempty
  have fp := bestFull hh hp
  let b := p i/2
  have pb : 0<b := half_pos (fp i)
  have bp (j : I) : b ≤ p j := by unfold b; linarith [fp i,mi j (mem_univ _)]
  let B := 2*(L/b)
  have cont : Continuous (budget h p L) := by
    apply continuous_pi
    intro j
    unfold budget lin
    apply continuous_finsetSum
    intro z _
    apply Continuous.mul _ continuous_const
    fun_prop
  obtain ⟨C,bound⟩ := (compactBox I B).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨b,L,B,|C|+1,pb,pl,by positivity,bp,?_⟩
  filter_upwards [ev,eventually_gt_atTop (L/b)] with a u big
  obtain ⟨ha,q,o,d,levels,uniq⟩ := u
  have pa := zero_lt_one.trans ha
  have ds : dist q p < b := d.trans_lt ((div_lt_iff₀ pa).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ pb).mp big))
  have bq (j : I) : b ≤ q j := by
    have t := (dist_pi_lt_iff pb).mp ds j
    rw [Real.dist_eq,abs_lt] at t
    unfold b at *
    linarith [mi j (mem_univ _)]
  have rate := (le_div_iff₀ pa).mp d
  rw [mul_comm] at rate
  have v := scaledBound pb pl pa bp bq rate
  exact ⟨ha,q,⟨o,levels,uniq⟩,bq,rate,v,
    (residual hh hp.1 fp ha (fun j => pb.trans_le (bq j)) o rate).trans
      ((bound _ v).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))⟩

lemma root {C : ℝ} (p : Vec I) (h : ℕ)
    (ev : ∀ᶠ a : ℝ in atTop, ∃ x ∈ box I B, a * ‖grad h p x‖ ≤ C) :
    ∃ y ∈ box I B, grad h p y = 0 := by
  obtain ⟨_,x,hx,_⟩ := ev.exists
  have cont : Continuous (grad h p) := by
    apply continuous_pi
    intro i
    unfold grad lin
    fun_prop
  obtain ⟨y,hy,low⟩ := (compactBox I B).exists_isMinOn ⟨x,hx⟩ cont.norm.continuousOn
  refine ⟨y,hy,?_⟩
  by_contra ne
  have v := norm_pos_iff.mpr ne
  obtain ⟨a,⟨⟨u,m,b⟩,pa⟩,big⟩ := ((ev.and (eventually_gt_atTop (0:ℝ))).and
    (eventually_gt_atTop (C/‖grad h p y‖))).exists
  exact ((div_lt_iff₀ v).mp big).not_ge ((mul_le_mul_of_nonneg_left (low m) pa.le).trans b)


lemma taylorCoord {a b L d r s : ℝ} (pa : 0<a) (pb : 0<b) (pr : b ≤ r) (ps : b ≤ s)
    (dr : |r-s| ≤ d) (rate : a*d ≤ L) :
    |a * (s * (a*(Real.log r-Real.log s)) - a*(r-s))| ≤ L^2 / b := by
  have p := pb.trans_le pr
  have t := pb.trans_le ps
  have u := (le_div_iff₀ t).mp (logUpper p t)
  have v := (le_div_iff₀ p).mp (logUpper t p)
  have dp := (abs_nonneg _).trans dr
  have le : s*(Real.log r-Real.log s) - (r-s) ≤ 0 := by linarith
  have lo : -(d^2/b) ≤ s*(Real.log r-Real.log s) - (r-s) := by
    have w := (le_abs_self _).trans (show |(r-s)*(Real.log r-Real.log s)| ≤ d*(d/b) by
      rw [abs_mul]
      exact mul_le_mul dr (logBound pb pr ps dr) (abs_nonneg _) dp)
    rw [← mul_div_assoc,← sq] at w
    linarith
  have m := mul_le_mul_of_nonneg_left lo (sq_nonneg a)
  have n := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) le
  have k := div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg pa.le dp) rate 2) pb.le
  rw [abs_of_nonpos (by linarith only [n])]
  rw [mul_pow] at k
  rw [mul_neg,← mul_div_assoc] at m
  linarith only [m,k]

omit [DecidableEq I] [Nonempty I] in
lemma coordOne (lp : Law p) (i : I) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun j _ => lp.1 j) (mem_univ i)).trans_eq lp.2

omit [DecidableEq I] [Nonempty I] in
lemma meanBound (lp : Law p) (v : Vec I) : |meanP p v| ≤ ‖v‖ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, p i*‖v‖ := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (lp.1 i)]
      exact mul_le_mul_of_nonneg_left (coord _ _) (lp.1 i)
    _ = _ := by rw [← sum_mul,lp.2,one_mul]

omit [DecidableEq I] [Nonempty I] in
lemma lipFirst (lp : Law p) (x y : Vec I) (i : I) :
    |first p x i - first p y i| ≤ 2*‖x-y‖ := by
  have e : meanP p (x-y) = meanP p x - meanP p y := by
    simp only [meanP,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [show first p x i - first p y i = p i*((x-y) i - meanP p (x-y)) by
    rw [e,Pi.sub_apply,first,first]; ring,abs_mul,abs_of_nonneg (lp.1 i),two_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coordOne lp i)).trans
    ((abs_sub _ _).trans (add_le_add (coord _ i) (meanBound lp _)))

omit [DecidableEq I] [Nonempty I] in
lemma adjust (lp : Law p) (lq : Law q) {b L : ℝ} (pa : 0<a) (pb : 0<b)
    (bp : ∀ i, b ≤ p i) (bq : ∀ i, b ≤ q i) (rate : a*dist q p ≤ L) (i : I) :
    |a*(first p (scaled a p q) i - a*(q i-p i))| ≤
      L^2/b + (Fintype.card I:ℝ)*(L^2/b) := by
  let e := fun j => a*(p j * raw a p q j - a*(q j-p j))
  have bnd (j : I) : |e j| ≤ L^2/b :=
    taylorCoord pa pb (bq j) (bp j) (by rw [← Real.dist_eq]; exact dist_le_pi_dist q p j) rate
  have t : ∑ j, e j = a * meanP p (raw a p q) := by
    simp [e,← mul_sum,sum_sub_distrib,lp.2,lq.2,meanP]
  have v : |∑ j, e j| ≤ (Fintype.card I:ℝ)*(L^2/b) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_univ,nsmul_eq_mul] using
      sum_le_card_nsmul univ (fun j => |e j|) (L^2/b) (fun j _ => bnd j)
  have eq : a*(first p (scaled a p q) i - a*(q i-p i)) = e i - p i*(∑ j, e j) := by
    rw [t,first,scaled,meanCenter lp,center]
    unfold e
    ring
  rw [eq]
  refine (abs_sub _ _).trans (add_le_add (bnd i) ?_)
  rw [abs_mul,abs_of_nonneg (lp.1 i)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coordOne lp i)).trans v


lemma divideTwice {v w M : ℝ} (pa : 0<a)
    (le : |a*(a*v-w)| ≤ M) : |v-w/a| ≤ M/a^2 := by
  apply (le_div_iff₀ (pow_pos pa _)).mpr
  rw [← abs_of_pos (pow_pos pa 2),← abs_mul]
  rwa [show (v-w/a)*a^2 = a*(a*v-w) by field_simp]

omit [DecidableEq I] [Nonempty I] in
lemma convertRates {b L D : ℝ} (lp : Law p) (lq : Law q) (pa : 0<a)
    (pb : 0<b) (bp : ∀ i, b ≤ p i) (bq : ∀ i, b ≤ q i)
    (rate : a*dist q p ≤ L) (close : a*‖scaled a p q - y‖ ≤ D) (i : I) :
    |theta q i - theta p i - y i/a| ≤ D/a^2 ∧
    |q i-p i-first p y i/a| ≤ (L^2/b + (Fintype.card I:ℝ)*(L^2/b) + 2*D)/a^2 := by
  constructor
  · apply divideTwice pa
    have w := mul_le_mul_of_nonneg_left (coord (scaled a p q-y) i) pa.le
    rw [abs_mul,abs_of_pos pa]
    have v := w.trans close
    rw [Pi.sub_apply,scaledEq,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at v
    exact v
  apply divideTwice pa
  let x := scaled a p q
  rw [show a*(a*(q i-p i)-first p y i) =
    -(a*(first p x i-a*(q i-p i))) + a*(first p x i-first p y i) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact adjust lp lq pa pb bp bq rate i
  rw [abs_mul,abs_of_pos pa]
  refine (mul_le_mul_of_nonneg_left (lipFirst lp x y i) pa.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left close (by norm_num)

/-- Theorem 9. The coefficient is the unique minimizer of the log partition
function on the zero-sum plane. Both bounds use one fixed constant. -/
theorem expansion (hh : 0<h) (cn : 1<Fintype.card I) (hp : best h p) :
    ∃ y : Vec I, y ∈ plane I ∧ grad h p y = 0 ∧
      (∀ x ∈ plane I, x ≠ y → phi h p y < phi h p x) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ a : ℝ in atTop, 1<a ∧ ∃ q : Vec I,
        aligned h p a q ∧ ∀ i,
          |theta q i - theta p i - y i/a| ≤ M/a^2 ∧
          |q i - p i - first p y i/a| ≤ M/a^2 := by
  obtain ⟨b,L,B,C,pb,pl,pc,bp,ev⟩ := controlled hh cn hp
  have seq : ∀ᶠ a : ℝ in atTop, ∃ x ∈ box I B, a * ‖grad h p x‖ ≤ C := by
    filter_upwards [ev] with a ha
    obtain ⟨q,_,_,_,u,v⟩ := ha.2
    exact ⟨_,u,v⟩
  obtain ⟨y,hy,zero⟩ := root p h seq
  obtain ⟨K,pk,inv⟩ := inverseBound hh cn hp B
  let D := K*C
  let W := L^2/b + (Fintype.card I:ℝ)*(L^2/b) + 2*D
  refine ⟨y,hy.2,zero,fun _ m ne => uniqPhi hh cn hp hy.2 zero m ne,
    max D W,lt_max_of_lt_left (mul_pos pk pc),?_⟩
  filter_upwards [ev] with a ha
  obtain ⟨pa,q,al,bq,rate,mem,bd⟩ := ha
  have pos := zero_lt_one.trans pa
  have close : a*‖scaled a p q - y‖ ≤ D := by
    apply (mul_le_mul_of_nonneg_left (inv _ mem y hy zero) pos.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left bd pk.le
  refine ⟨pa,q,al,fun i => ?_⟩
  obtain ⟨u,v⟩ := convertRates hp.1 al.1.1 pos pb bp bq rate close i
  exact ⟨u.trans (div_le_div_of_nonneg_right (le_max_left D W) (sq_nonneg _)),
    v.trans (div_le_div_of_nonneg_right (le_max_right D W) (sq_nonneg _))⟩
#print axioms expansion
end Expansion
end

noncomputable section
namespace Example45
open Direct Expansion Finset Filter Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def baseLaw := FourFive.input 2 1
def nums (i : Fin 5) := if i=0 then (2:ℕ) else 1

lemma inputAt : baseLaw = (fun i => if i=0 then (1/3:ℝ) else 1/6) := by
  funext i
  cases i using Fin.cases with
  | zero => norm_num [baseLaw,FourFive.input]
  | succ j => norm_num [baseLaw,FourFive.input]

lemma lowerScore (l : Count (Fin 5)) (pos : ∀ i, 0<l i)
    (cap : costs l ≤ 4+(Fintype.card (Fin 5):ℝ)) (bal : ∀ i j, l i ≤ l j+1) :
    (1/27:ℝ) ≤ Rounding.score l (costs l) 4 := by
  norm_num at cap
  have small (i : Fin 5) : l i ≤ 2 := by
    by_contra! big
    have m : ∑ _j : Fin 5, (2:ℝ) ≤ costs l := by
      apply sum_le_sum
      intro j _
      exact_mod_cast (show 2 ≤ l j by have := bal i j; omega)
    norm_num at m
    linarith
  have val (i : Fin 5) : Rounding.b (l i) = (2:ℝ)^(l i-1) := by
    rcases (show l i=1 ∨ l i=2 by have := pos i; have := small i; omega) with e|e <;>
      norm_num [Rounding.b,e,Nat.factorial]
  let k := ∑ i, (l i-1)
  have sum : costs l = (k:ℝ)+5 := by
    have v : ∑ i, l i = ∑ i, (l i-1+1) :=
      sum_congr rfl fun i _ => (Nat.sub_add_cancel (pos i)).symm
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin] at v
    unfold costs k
    simpa using congrArg (fun n : ℕ => (n:ℝ)) v
  have bound : k≤4 := by exact_mod_cast (show (k:ℝ)≤4 by linarith)
  unfold Rounding.score
  simp_rw [val]
  rw [prod_pow_eq_pow_sum,← show k = ∑ i, (l i-1) from rfl,sum]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with e|e|e|e|e <;>
    norm_num [e,Nat.factorial]

lemma optimum : best 4 baseLaw ∧ High.top 4 baseLaw = 1/27 := by
  obtain ⟨l,pos,_,cap,bal,_,_,global,_⟩ := globalFormula (I:=Fin 5) 4 (by decide)
  have low (s : Vec (Fin 5)) (ls : Law s) : (1/27:ℝ) ≤ High.top 4 s :=
    (lowerScore l pos cap bal).trans (global _ (List.length_replicate ..) (repLaw 4 ls))
  have law : Law baseLaw := FourFive.inputLaw (by decide) (by decide)
  have up : High.top 4 baseLaw ≤ 1/27 := by
    have e : baseLaw = fun i => (nums i:ℝ)/6 := by
      rw [inputAt]
      funext i
      by_cases b : i=0 <;> norm_num [nums,b]
    rw [e]
    apply (Direct.peakBound (n:=4) nums 6 (by norm_num)).trans
    norm_num [Rounding.score,Rounding.b,nums,Fin.prod_univ_succ,Nat.factorial]
  exact ⟨⟨law,fun s ls => up.trans (low s ls)⟩,up.antisymm (low baseLaw law)⟩

lemma levelCoefficient {I : Type} [Fintype I] [DecidableEq I]
    {h : ℕ} {p y : Vec I} {M : ℝ}
    (ev : ∀ᶠ a : ℝ in atTop, 1<a ∧ ∃ q : Vec I, aligned h p a q ∧ ∀ i,
      |theta q i - theta p i - y i/a| ≤ M/a^2 ∧ |q i-p i-first p y i/a| ≤ M/a^2)
    {i j : I} (same : p i=p j) : y i=y j := by
  by_contra ne
  have u : 0 < |y i-y j| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨a,⟨ha,q,al,b⟩,big⟩ := (ev.and (eventually_gt_atTop (2*M/|y i-y j|))).exists
  have pa := zero_lt_one.trans ha
  have e : theta q i - theta p i = theta q j - theta p j := by
    simp only [theta,Expansion.center,(al.2.1 i j).mpr same,same]
  have v := (b i).1
  rw [e] at v
  have w := (b j).1
  have s := abs_sub_le (y i/a) (theta q j-theta p j) (y j/a)
  rw [← sub_div,abs_div,abs_of_pos pa,abs_sub_comm (y i/a)] at s
  have z := s.trans (add_le_add v w)
  field_simp at z
  linarith only [z,(div_lt_iff₀ u).mp big]


lemma lin45 (y : Vec (Fin 5)) (light : ∀ j : Fin 4, y j.succ=y 1)
    {z : Count (Fin 5)} (hz : z ∈ outcomes (Fin 5) 4) :
    lin 4 baseLaw z y = ((z 0:ℝ)-4/3)*(y 0-y 1) := by
  have s : ∑ i, (z i:ℝ) = 4 := by
    exact_mod_cast (show ∑ i, z i = 4 from (memOut ..).mp hz)
  rw [Fin.sum_univ_succ] at s
  unfold lin dir
  rw [Fin.sum_univ_succ,inputAt]
  simp only [light,Fin.succ_ne_zero,ite_false,ite_true,Nat.cast_ofNat,← sum_mul,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination y 1 * s

open FourFive in
lemma grouped (f : ℕ → ℝ) :
    ∑ z ∈ modes 4 baseLaw, f (z 0) = 4*f 1 + 6*f 2 := by
  let g := fun (j k : ℕ) =>
    if (24/625:ℝ)*base 2 1 (j,k,1) = 1/27 then f j else 0
  have full : outcomes (Fin 5) 4 = (counts 5 4).toFinset := by
    ext z
    rw [memOut,List.mem_toFinset,countsMem]
    rfl
  have v : ∑ z ∈ modes 4 baseLaw, f (z 0) =
      ∑ z ∈ outcomes (Fin 5) 4, g (z 0) (FourFive.denom z) := by
    rw [modes,sum_filter,optimum.2]
    apply sum_congr rfl
    intro z hz
    have eq : High.atom 4 baseLaw z = (24/625:ℝ)*base 2 1 (z 0,FourFive.denom z,1) :=
      exactMass z ((memOut ..).mp hz)
    rw [eq]
  rw [v,full,List.sum_toFinset _ (countsNodup 5 4),histogram g]
  norm_num [types,g,base,baseNum,baseDen]

lemma coefficient (y : Vec (Fin 5)) (light : ∀ j : Fin 4, y j.succ=y 1)
    (zero : grad 4 baseLaw y = 0) :
    first baseLaw y 0 = -(2*Real.log 3)/9 := by
  let d := y 0-y 1
  let f := fun j : ℕ => Real.exp (((j:ℝ)-4/3)*d) * (j-4/3:ℝ)
  have eq : grad 4 baseLaw y 0 = ∑ z ∈ modes 4 baseLaw, f (z 0) := by
    apply sum_congr rfl
    intro z hz
    rw [lin45 y light (mem_filter.mp hz).1]
    unfold dir
    rw [inputAt]
    norm_num [d,f]
  rw [grouped,zero,Pi.zero_apply] at eq
  norm_num [f] at eq
  have e : Real.exp d = 1/3 := by
    apply mul_right_cancel₀ (Real.exp_pos ((1-4/3)*d)).ne'
    rw [← Real.exp_add,show d+(1-4/3)*d=(2-4/3)*d by ring]
    norm_num
    linarith
  have logd : d = - Real.log 3 := by
    rw [← Real.log_exp d,e,one_div,Real.log_inv]
  unfold first meanP
  rw [Fin.sum_univ_succ,inputAt]
  simp only [light,Fin.succ_ne_zero,ite_false,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold d at logd
  linarith

/-- The explicit coefficient of the heavy probability for four draws on five symbols. -/
theorem heavyExpansion :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a : ℝ in atTop, 1<a ∧ ∃ q : Vec (Fin 5),
      aligned 4 baseLaw a q ∧ (∀ j : Fin 4, q j.succ=(1-q 0)/4) ∧
      |q 0 - (1/3 - 2*Real.log 3/(9*a))| ≤ M/a^2 := by
  obtain ⟨y,_,eq,_,M,pos,ev⟩ := expansion (by decide)
    (by simp) optimum.1
  have l (j : Fin 4) : baseLaw j.succ = baseLaw 1 := by simp [inputAt]
  have coeff := coefficient y (fun j => levelCoefficient ev (l j)) eq
  refine ⟨M,pos,?_⟩
  filter_upwards [ev] with a ha
  obtain ⟨pa,q,al,b⟩ := ha
  refine ⟨pa,q,al,?_,?_⟩
  · have s := al.1.1.2
    have w (j : Fin 4) : q j.succ = q 1 := (al.2.1 _ _).mpr (l j)
    rw [Fin.sum_univ_succ] at s
    simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at s
    intro j
    rw [w]
    linarith
  have v := (b 0).2
  rw [coeff,show baseLaw 0 = 1/3 by simp [inputAt]] at v
  rwa [show q 0 - (1/3 - 2*Real.log 3/(9*a)) = q 0 - 1/3 - -(2*Real.log 3)/9/a by
    rw [← div_div]; ring]
#print axioms optimum
#print axioms heavyExpansion
end Example45
end
 
noncomputable section
namespace Transition
open Direct FourFive Finset
set_option maxHeartbeats 240000
set_option maxRecDepth 5000

/-- The four-letter peak bound needed on the boundary of the five-letter simplex. -/
lemma lowerScore (l : Count (Fin 4)) (pos : ∀ i, 0<l i)
    (cap : costs l ≤ 4+(Fintype.card (Fin 4):ℝ)) (bal : ∀ i j, l i ≤ l j+1) :
    (2/27:ℝ) ≤ Rounding.score l (costs l) 4 := by
  norm_num at cap
  have small (i : Fin 4) : l i ≤ 2 := by
    by_contra! big
    have m : ∑ _j : Fin 4, (2:ℝ) < costs l := by
      apply sum_lt_sum
      · intro j _
        exact_mod_cast (show 2 ≤ l j by have := bal i j; omega)
      · exact ⟨i,mem_univ _,by exact_mod_cast big⟩
    norm_num at m
    linarith
  have val (i : Fin 4) : Rounding.b (l i) = (2:ℝ)^(l i-1) := by
    rcases (show l i=1 ∨ l i=2 by have := pos i; have := small i; omega) with e|e <;>
      norm_num [Rounding.b,e,Nat.factorial]
  let k := ∑ i, (l i-1)
  have sum : costs l = (k:ℝ)+4 := by
    have v : ∑ i, l i = ∑ i, (l i-1+1) :=
      sum_congr rfl fun i _ => (Nat.sub_add_cancel (pos i)).symm
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin] at v
    unfold costs k
    simpa using congrArg (fun n : ℕ => (n:ℝ)) v
  have bound : k≤4 := by exact_mod_cast (show (k:ℝ)≤4 by linarith)
  unfold Rounding.score
  simp_rw [val]
  rw [prod_pow_eq_pow_sum,← show k = ∑ i, (l i-1) from rfl,sum]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with e|e|e|e|e <;>
    norm_num [e,Nat.factorial]

lemma fourPeak {p : Vec (Fin 4)} (lp : Law p) :
    ∃ z : Count (Fin 4), total z = 4 ∧ 2/27 ≤ mass (List.replicate 4 p) z := by
  obtain ⟨l,pos,_,cap,bal,_,_,global,_⟩ := globalFormula (I:=Fin 4) 4 (by decide)
  have bd := (lowerScore l pos cap bal).trans (global _ (List.length_replicate ..) (repLaw 4 lp))
  rw [repPeak] at bd
  obtain ⟨z,hz,e⟩ := exists_mem_eq_sup' (nonemptyOut (I:=Fin 4) 4) (mass (List.replicate 4 p))
  exact ⟨z,(memOut _ _).mp hz,bd.trans_eq e⟩

lemma tailPeak {p : Q5} (lp : Law p) (small : p 0 ≤ 1/32) :
    (31/32:ℝ)^4 * (2/27) ≤ peak (List.replicate 4 p) := by
  let t := 1-p 0
  have ht : 31/32 ≤ t := by unfold t; linarith
  have pt : 0<t := lt_of_lt_of_le (by norm_num) ht
  let q : Vec (Fin 4) := fun i => p i.succ / t
  have lq : Law q := by
    refine ⟨fun i => div_nonneg (lp.1 _) pt.le,?_⟩
    have h := lp.2
    rw [Fin.sum_univ_succ] at h
    unfold q
    rw [← sum_div,div_eq_iff pt.ne']
    unfold t
    linarith
  obtain ⟨z,hz,ge⟩ := fourPeak lq
  let w : Z5 := Fin.cons 0 z
  have hw : total w = 4 := by
    simpa [total,w,Fin.sum_univ_succ] using hz
  have e : mass (List.replicate 4 p) w = t^4 * mass (List.replicate 4 q) z := by
    rw [iidMass _ _ _ hw,iidMass _ _ _ hz]
    have m : mono p w = t^4 * mono q z := by
      unfold mono w
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,pow_zero,one_mul]
      have eq (i : Fin 4) : p i.succ = t * q i := (mul_div_cancel₀ _ pt.ne').symm
      simp_rw [eq,mul_pow]
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,show ∑ i, z i = 4 from hz]
    have f : fac w = fac z := by
      unfold fac w
      rw [Fin.prod_univ_succ]
      simp
    rw [f,m]
    ring
  rw [repPeak]
  refine le_trans ?_ (le_sup' (mass (List.replicate 4 p)) ((memOut w 4).mpr hw))
  rw [e]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) ht 4) ge (by norm_num) (by positivity)

def m : ℝ := 24/625

lemma scoreFour {a : ℝ} (ha : 4 ≤ a) : score 1 1 a < (5/3:ℝ)^a := by
  have h {x : ℝ} (p : 0<x) (u : x≤1) : x^a ≤ x^(4:ℕ) := by
    exact (Real.rpow_le_rpow_of_exponent_ge p u (show (↑(4:ℕ):ℝ)≤a by simpa)).trans_eq
      (Real.rpow_natCast ..)
  have gt := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5/3) ha
  rw [uniformScore]
  apply lt_of_lt_of_le _ gt
  have e : (5/3:ℝ)^(4:ℝ) = (5/3:ℝ)^(4:ℕ) := by norm_num
  rw [e]
  linarith only [h (x:=1/2) (by norm_num) (by norm_num),
    h (x:=1/4) (by norm_num) (by norm_num),h (x:=1/6) (by norm_num) (by norm_num),
    h (x:=1/24) (by norm_num) (by norm_num)]


lemma fromScore {a x v : ℝ} (ha : 4≤a) (low : m*(5/3) ≤ x) (hp : x ^ a ≤ v) :
    m^a * score 1 1 a < v := by
  have w := Real.rpow_le_rpow (by norm_num [m] : 0 ≤ m*(5/3)) low (by linarith : 0≤a)
  rw [Real.mul_rpow (by norm_num [m]) (by norm_num)] at w
  exact (mul_lt_mul_of_pos_left (scoreFour ha) (Real.rpow_pos_of_pos (by norm_num [m] : 0<m) a)).trans_le
    (w.trans hp)

lemma peakUpper {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ} {p q : Vec I}
    {a : ℝ} (ha : 0<a) (o : finiteBest n a p) (lq : Law q) :
    peak (List.replicate n p) ^ a ≤ powerSum a (List.replicate n q) :=
  (realPeakPower (repLaw n o.1) ha).1.trans (o.2 _ lq)

lemma permBest {p : Q5} {a : ℝ} (opt : finiteBest 4 a p) (σ : Equiv.Perm (Fin 5)) :
    finiteBest 4 a (p ∘ σ) := by
  refine ⟨permLaw _ opt.1,fun q lq => ?_⟩
  rw [iidPerm]
  exact opt.2 q lq

abbrev u := input 1 1
abbrev r := input 1384 779

lemma lu : Law u := inputLaw (by decide) (by decide)

/-- Any global minimizer, including one on a tie, lies strictly inside the cutoff. -/
theorem cutoff {a : ℝ} (ha : 4≤a) {p : Q5} (opt : finiteBest 4 a p) (i : Fin 5) :
    1/32 < p i := by
  by_contra! h
  have o := permBest opt (Equiv.swap 0 i)
  have small : (p ∘ Equiv.swap 0 i) 0 ≤ 1/32 := by rwa [Function.comp_apply,Equiv.swap_apply_left]
  have bd := (show m*(5/3) ≤ (31/32:ℝ)^4*(2/27) by norm_num [m]).trans (tailPeak o.1 small)
  have hp := peakUpper (by linarith : 0<a) o lu
  have e : powerSum a (List.replicate 4 u) = m^a * score 1 1 a := exactPower 1 1 a
  exact (fromScore ha bd (hp.trans_eq e)).false

#print axioms cutoff

def priority (p : Q5) : ℝ := p 1 + 2*p 2 + 3*p 3 + 4*p 4

lemma sorted (p : Q5) : ∃ σ : Equiv.Perm (Fin 5),
    p (σ 1) ≤ p (σ 0) ∧ p (σ 2) ≤ p (σ 1) ∧ p (σ 3) ≤ p (σ 2) ∧ p (σ 4) ≤ p (σ 3) := by
  let _ : Fintype (Equiv.Perm (Fin 5)) := Fintype.ofInjective (fun (e : Equiv.Perm (Fin 5)) i => e i)
    (fun _ _ h => Equiv.ext (congrFun h))
  obtain ⟨σ,_,hs⟩ := exists_min_image univ (fun σ : Equiv.Perm (Fin 5) => priority (p ∘ σ))
    univ_nonempty
  have b (i j : Fin 5) := hs ((Equiv.swap i j).trans σ) (mem_univ _)
  refine ⟨σ,?_,?_,?_,?_⟩
  · have h := b 0 1
    norm_num [priority,Equiv.swap_apply_def] at h
    linarith
  · have h := b 1 2
    norm_num [priority,Equiv.swap_apply_def] at h
    linarith
  · have h := b 2 3
    norm_num [priority,Equiv.swap_apply_def] at h
    linarith
  · have h := b 3 4
    norm_num [priority,Equiv.swap_apply_def] at h
    linarith

theorem locate {C : Set Q5} {l h a : ℝ}
    (tree : Cell.Certified 4 u C Cell.root l h)
    (ha : 4≤a) (lo : l≤a) (hi : a≤h) {p : Q5} (opt : finiteBest 4 a p) :
    ∃ σ : Equiv.Perm (Fin 5), p ∘ σ ∈ C := by
  obtain ⟨σ,s,t,v,w⟩ := sorted p
  have o := permBest opt σ
  have gt : 1<a := by linarith
  exact ⟨σ,Cell.localized tree gt lo hi o.1.2 s t v w (cutoff ha o 4).le
    (bestBeatsAll gt o (List.length_replicate ..) (repLaw 4 lu))⟩
#print axioms locate

attribute [local irreducible] Direct.powerSum
set_option maxHeartbeats 115000

abbrev P (a : ℝ) (q : Q5) := powerSum a (List.replicate 4 q)
def F (a : ℝ) (q : Q5) := Real.log (P a q)
def deriv (n : ℕ) (a : ℝ) (q : Q5) (i : Fin 5) :=
  a * (∑ z ∈ outcomes (Fin 5) (n+1), mass (List.replicate (n+1) q) z ^ a *
    ((z i:ℝ)-((n:ℝ)+1)*q i)) / powerSum a (List.replicate (n+1) q)
abbrev grad := deriv 3

structure Tangents (a : ℝ) (b : Q5) : Prop where
  support : ∀ p q : Q5, Law p → Full p → Law q → Full q → p ∈ Cell.ball b → q ∈ Cell.ball b →
    p ≠ q → F a p + ∑ i, grad a p i * (Real.log (q i) - Real.log (p i)) < F a q

lemma zeroDeriv {n : ℕ} {a : ℝ} (ha : 1<a) {q : Q5} (o : finiteBest (n+1) a q) (i : Fin 5) :
    deriv n a q i = 0 := by
  unfold deriv
  rw [tiltedCenter ha o i,mul_zero,zero_div]

lemma flat {a : ℝ} (ha : 1<a) {q : Q5} (o : finiteBest 4 a q) (i : Fin 5) :
    grad a q i = 0 := zeroDeriv (n:=3) ha o i

lemma logBestN {n : ℕ} {a : ℝ} {p : Q5} (o : finiteBest n a p) {q : Q5} (lq : Law q) :
    Real.log (powerSum a (List.replicate n p)) ≤ Real.log (powerSum a (List.replicate n q)) :=
  Real.log_le_log (powerPos (repLaw n o.1) a) (o.2 _ lq)

lemma logBest {a : ℝ} {p : Q5} (o : finiteBest 4 a p) {q : Q5} (lq : Law q) : F a p ≤ F a q :=
  logBestN o lq

lemma oneInBall {a : ℝ} (ha : 1<a) {b p q : Q5} (t : Tangents a b)
    (op : finiteBest 4 a p) (oq : finiteBest 4 a q) (hp : p ∈ Cell.ball b)
    (hq : q ∈ Cell.ball b) : p = q := by
  by_contra ne
  have h := t.support p q op.1 (finiteBestFull (n:=3) ha op) oq.1 (finiteBestFull (n:=3) ha oq) hp hq ne
  have g : ∑ i, grad a p i * (Real.log (q i) - Real.log (p i)) = 0 :=
    sum_eq_zero (fun i _ => by rw [flat ha op,zero_mul])
  rw [g,add_zero] at h
  exact h.not_ge (logBest oq op.1)

lemma same {a : ℝ} (ha : 1<a) {b p : Q5} (t : Tangents a b)
    (op : finiteBest 4 a p) (hp : p ∈ Cell.ball b) (i j : Fin 5) (e : b i = b j) :
    p i = p j := by
  let σ := Equiv.swap i j
  have eq (k : Fin 5) : b (σ k) = b k := by
    by_cases hi : k=i
    · rw [hi,Equiv.swap_apply_left,e]
    by_cases hj : k=j
    · rw [hj,Equiv.swap_apply_right,e]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hx : p ∘ σ ∈ Cell.ball b := by
    intro k l
    have h := hp (σ k) (σ l)
    rw [eq,eq] at h
    exact h
  have h := congrFun (oneInBall ha t op (permBest op σ) hp hx) i
  rwa [Function.comp_apply,Equiv.swap_apply_left] at h

lemma uniformOnly {a : ℝ} (ha : 1<a) {p : Q5} (t : Tangents a u)
    (op : finiteBest 4 a p) (hp : p ∈ Cell.ball u) : p = u := by
  have eq (i : Fin 5) := same ha t op hp i 0 (by unfold u; rw [uniformInput])
  have h := op.1.2
  have e : p = fun _ => p 0 := funext eq
  rw [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  rw [e,u,uniformInput]
  funext
  linarith

def spike (x : ℝ) (i : Fin 5) : Q5 := fun j => if j=i then x else (1-x)/4

lemma refAt (i : Fin 5) (hi : i ≠ 0) : r i = 779/4500 := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ j => norm_num [r,input]

lemma refZero : r 0 = 1384/4500 := by norm_num [r,input]

theorem biasedShape {a : ℝ} (ha : 1<a) {p : Q5} (t : Tangents a r)
    (op : finiteBest 4 a p) (hp : p ∈ Cell.ball r) :
    1/5 < p 0 ∧ p 0 < 1 ∧ p = spike (p 0) 0 := by
  have light (i : Fin 5) (hi : i ≠ 0) := same ha t op hp i 1
    (by rw [refAt i hi,refAt 1 (by decide)])
  have h := op.1.2
  rw [Fin.sum_univ_succ] at h
  have b : (fun i : Fin 4 => p i.succ) = fun _ => p 1 :=
    funext (fun i => light _ (Fin.succ_ne_zero i))
  rw [b,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  have k := hp 1 0
  rw [refAt 1 (by decide),refZero] at k
  have z := finiteBestFull (n:=3) ha op 1
  refine ⟨by linarith,by linarith,?_⟩
  funext i
  unfold spike
  split
  · subst i; rfl
  · rename_i ne
    rw [light i ne]
    linarith

#print axioms biasedShape


def left : ℝ := 13.62064664
def right : ℝ := 13.62064665
def Window (a : ℝ) := left ≤ a ∧ a ≤ right

/-- Inputs on the two ordered simplices and on the small neighborhoods. -/
structure Regions : Prop where
  smoothing : ∀ (a : ℝ), 3≤a → a≤4.45 → ∀ p : Q5, Law p → Full p → p ≠ u →
    ∃ q : Q5, Law q ∧ P a q < P a p
  lower : Cell.Certified 4 u (Cell.ball u) Cell.root 4.45 left
  window : Cell.Certified 4 u (Cell.ball u ∪ Cell.ball r) Cell.root left right
  flatSide : ∀ a : ℝ, 4.45 ≤ a → a ≤ right → Tangents a u
  heavySide : ∀ a : ℝ, Window a → Tangents a r

lemma windowHigh {a : ℝ} (w : Window a) : 13 ≤ a := le_trans (by norm_num [left]) w.1
lemma win {a : ℝ} (w : Window a) : 1<a := lt_of_lt_of_le (by norm_num) (windowHigh w)

lemma unperm {p : Q5} {σ : Equiv.Perm (Fin 5)} (eq : p ∘ σ = u) : p = u := by
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [show p (σ j) = u j from congrFun eq j,u,uniformInput]

lemma below (d : Regions) {a : ℝ} (lo : 3≤a) (hi : a≤left) {p : Q5} (o : finiteBest 4 a p) :
    p = u := by
  have ha : 1<a := by linarith
  by_cases h : a≤4.45
  · by_contra ne
    obtain ⟨q,lq,lt⟩ := d.smoothing a lo h p o.1 (finiteBestFull (n:=3) ha o) ne
    exact lt.not_ge (o.2 q lq)
  obtain ⟨σ,hp⟩ := locate d.lower (by linarith) (le_of_not_ge h) hi o
  exact unperm (uniformOnly ha (d.flatSide a (le_of_not_ge h) (hi.trans (by norm_num [left,right])))
    (permBest o σ) hp)

lemma localizeBias (d : Regions) {a : ℝ} (w : Window a) {p : Q5}
    (o : finiteBest 4 a p) (ne : p ≠ u) : ∃ σ : Equiv.Perm (Fin 5), p ∘ σ ∈ Cell.ball r := by
  have gt := windowHigh w
  obtain ⟨σ,hp⟩ := locate d.window (by linarith) w.1 w.2 o
  rcases hp with h|h
  · exact False.elim (ne (unperm (uniformOnly (win w) (d.flatSide a (by linarith) w.2)
      (permBest o σ) h)))
  exact ⟨σ,h⟩

lemma moved {p : Q5} (σ : Equiv.Perm (Fin 5)) {x : ℝ}
    (e : p ∘ σ = spike x 0) : p = spike x (σ 0) := by
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [show p (σ j) = spike x 0 j from congrFun e j]
  simp [spike]

lemma spikeNe {x : ℝ} (h : 1/5 < x) (i : Fin 5) : spike x i ≠ u := by
  intro e
  have f := congrFun e i
  norm_num [spike,u,uniformInput] at f
  exact h.ne' f

lemma spikeInj {x : ℝ} (h : 1/5 < x) : Function.Injective (spike x) := by
  intro i j e
  by_contra ne
  have f := congrFun e i
  simp [spike,ne] at f
  linarith


/-- The comparison includes every independent tuple, with no identical-law restriction. -/
def Optimal (a : ℝ) (xs : List Q5) : Prop :=
  xs.length = 4 ∧ (∀ p ∈ xs, Law p) ∧
  ∀ ys : List Q5, ys.length = 4 → (∀ p ∈ ys, Law p) → renyiBits a ys ≤ renyiBits a xs

lemma common {a : ℝ} (ha : 1<a) {xs : List Q5} :
    Optimal a xs ↔ ∃ p : Q5, finiteBest 4 a p ∧ xs = List.replicate 4 p := by
  constructor
  · rintro ⟨len,law,opt⟩
    have b := allFiniteMaximizers xs ha (by omega) law
    rw [len] at b
    have h : ∀ ys : List Q5, ys.length = 4 → (∀ p ∈ ys, Law p) → powerSum a xs ≤ powerSum a ys := by
      intro ys hn ly
      exact le_of_not_gt fun gt => (bitsLess (powerPos ly a) gt ha).not_ge (opt ys hn ly)
    obtain ⟨p,op,_,eq⟩ := b.mp h
    exact ⟨p,op,eq⟩
  rintro ⟨p,op,rfl⟩
  exact ⟨List.length_replicate ..,repLaw 4 op.1,fun _ hn ly => bestBeatsAll ha op hn ly⟩

lemma orbit {a : ℝ} (d : Regions) (w : Window a) {q : Q5}
    (oq : finiteBest 4 a q) (hq : q ∈ Cell.ball r) :
    ∀ p : Q5, (finiteBest 4 a p ∧ p ≠ u) ↔ ∃ i, p = spike (q 0) i := by
  have ht := d.heavySide a w
  obtain ⟨gt,_,eq⟩ := biasedShape (win w) ht oq hq
  intro p
  constructor
  · rintro ⟨op,ne⟩
    obtain ⟨σ,hσ⟩ := localizeBias d w op ne
    exact ⟨σ 0,moved σ ((oneInBall (win w) ht (permBest op σ) oq hσ hq).trans eq)⟩
  rintro ⟨i,rfl⟩
  have e : q ∘ Equiv.swap 0 i = spike (q 0) i := by
    funext j
    rw [Function.comp_apply,show q (Equiv.swap 0 i j) = spike (q 0) 0 (Equiv.swap 0 i j) from congrFun eq _]
    have iff : Equiv.swap 0 i j = 0 ↔ j = i := by
      rw [← (Equiv.swap 0 i).injective.eq_iff (a:=j) (b:=i),Equiv.swap_apply_right]
    simp only [spike,iff]
  exact ⟨e ▸ permBest oq (Equiv.swap 0 i),spikeNe gt i⟩

lemma coexist : ∃ p : Q5, finiteBest 4 firstLoss p ∧ p ≠ u := by
  obtain ⟨_,_,δ,hd,_,p,_,_,sep,o,_⟩ := discontinuousLoss
  refine ⟨p,o,fun h => ?_⟩
  have eq : u = fair (Fin 5) := by
    rw [u,uniformInput]; funext i; norm_num [fair,one_div]
  rw [h,eq,dist_self] at sep
  exact hd.not_ge sep

theorem criticalWindow (d : Regions) :
    left < firstLoss ∧ firstLoss < right ∧
    ∃ q : Q5, finiteBest 4 firstLoss q ∧ q ∈ Cell.ball r := by
  obtain ⟨p,o,ne⟩ := coexist
  have lo := firstLossBoundary.1
  have low : left < firstLoss := lt_of_not_ge fun h => ne (below d lo.le h o)
  have high : firstLoss < right :=
    firstLossBoundary.2.1.trans (by norm_num [right,order,FourFive.D,depth,nHi])
  obtain ⟨σ,h⟩ := localizeBias d ⟨low.le,high.le⟩ o ne
  exact ⟨low,high,_,permBest o σ,h⟩

def six (x : ℝ) (i : Option (Fin 5)) : List Q5 :=
  List.replicate 4 (i.elim u (spike x))

lemma sixInj {x : ℝ} (gt : 1/5 < x) : Function.Injective (six x) := by
  intro i j hij
  have eq : i.elim u (spike x) = j.elim u (spike x) :=
    congrArg (fun xs : List Q5 => xs.headD u) hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => exact False.elim (spikeNe gt k eq.symm)
  | some k =>
    cases j with
    | none => exact False.elim (spikeNe gt k eq)
    | some l => exact congrArg some (spikeInj gt (show spike x k = spike x l from eq))

theorem exactlySix (d : Regions) :
    ∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (six x) ∧
      ∀ xs : List Q5, Optimal firstLoss xs ↔ ∃ i : Option (Fin 5), xs = six x i := by
  obtain ⟨lo,hi,q,o,hq⟩ := criticalWindow d
  have w : Window firstLoss := ⟨lo.le,hi.le⟩
  obtain ⟨gt,lt,_⟩ := biasedShape (win w) (d.heavySide _ w) o hq
  have iff := orbit d w o hq
  refine ⟨q 0,gt,lt,sixInj gt,fun xs => ?_⟩
  rw [common (win w)]
  constructor
  · rintro ⟨p,op,rfl⟩
    by_cases e : p = u
    · exact ⟨none,congrArg (List.replicate 4) e⟩
    obtain ⟨i,rfl⟩ := (iff p).mp ⟨op,e⟩
    exact ⟨some i,rfl⟩
  rintro ⟨_|i,rfl⟩
  · exact ⟨u,commonOfBits (n:=4) (win w) lu
      (uniformThroughFirstLoss firstLossBoundary.1.le le_rfl),rfl⟩
  exact ⟨_,((iff _).mpr ⟨i,rfl⟩).1,rfl⟩

#print axioms exactlySix


set_option maxHeartbeats 900000
def dLo : ℕ := 1079138805543288501915330092836
def dHi : ℕ := 1079138806335570127057973468772

/-- A separate, wider enclosure controls the witness gradient throughout the window. -/
theorem broadIntegers :
    let L := approx dHi 0 X Y types
    let U := approx dLo 1 X Y types
    let B := X + 4*Y
    10^6 * (4*X*U) < 10^6 * (B*firstMoment dHi 0) + B*L ∧
    10^6 * (B*firstMoment dLo 1) < 10^6 * (4*X*L) + B*L := by decide +kernel

lemma broadBounds {a : ℝ} (lo : order dLo ≤ a) (hi : a ≤ order dHi) :
    (approx dHi 0 X Y types:ℝ) ≤ (S:ℝ)^16 * score X Y a ∧
    (S:ℝ)^16 * score X Y a ≤ (approx dLo 1 X Y types:ℝ) ∧
    (firstMoment dHi 0:ℝ) ≤ (S:ℝ)^16 * moment a ∧
    (S:ℝ)^16 * moment a ≤ (firstMoment dLo 1:ℝ) := by
  have sm : dLo<FourFive.D := by decide +kernel
  have bg : dHi<FourFive.D := by decide +kernel
  have x : 0<X := by decide +kernel
  have y : 0<Y := by decide +kernel
  have u : ∀ r ∈ heavyRows, 0<r.2.1 := by decide +kernel
  have v : ∀ r ∈ heavyRows, 0 < base X Y r ∧ base X Y r ≤ rho := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact peakBound t ht
  have m : 0 ≤ (S:ℝ)^16 := by positivity
  exact ⟨(scoreBounds x y bg).1.trans (mul_le_mul_of_nonneg_left (decreasingRows peakBound hi) m),
    (mul_le_mul_of_nonneg_left (decreasingRows peakBound lo) m).trans (scoreBounds x y sm).2,
    (weightedBounds x y bg u).1.trans (mul_le_mul_of_nonneg_left (decreasingRows v hi) m),
    (mul_le_mul_of_nonneg_left (decreasingRows v lo) m).trans (weightedBounds x y sm u).2⟩


lemma broadArithmetic {A B L U l u t j : ℝ}
    (pa : 0<A) (pb : 0<B) (pt : 0<t) (low : L≤t) (high : t≤U) (a : l≤j) (b : j≤u)
    (h : 10^6*(4*A*U) < 10^6*(B*l)+B*L)
    (k : 10^6*(B*u) < 10^6*(4*A*L)+B*L) :
    -1/10^6 < j/t-4*(A/B) ∧ j/t-4*(A/B) < 1/10^6 := by
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pt]
    field_simp
    linarith only [h,mul_le_mul_of_nonneg_left high pa.le,
      mul_le_mul_of_nonneg_left low pb.le,mul_le_mul_of_nonneg_left a pb.le]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ pt]
  field_simp
  linarith only [k,mul_le_mul_of_nonneg_left low pa.le,
    mul_le_mul_of_nonneg_left low pb.le,mul_le_mul_of_nonneg_left b pb.le]

theorem broadResidual {a : ℝ} (lo : order dLo ≤ a) (hi : a ≤ order dHi) :
    -1/10^6 < residual a ∧ residual a < 1/10^6 := by
  obtain ⟨l,u,m,n⟩ := broadBounds lo hi
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by decide +kernel)
  have yp : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by decide +kernel)
  have sp : 0<(S:ℝ) := by exact_mod_cast (show 0<S by decide +kernel)
  have sc := pow_pos sp 16
  have e := broadArithmetic xp (show 0<(X:ℝ)+4*Y by positivity)
    (mul_pos sc (scorePosAt a).1) l u m n
    (by exact_mod_cast broadIntegers.1) (by exact_mod_cast broadIntegers.2)
  rw [mul_div_mul_left _ _ sc.ne'] at e
  unfold FourFive.residual input
  rw [Fin.cons_zero]
  exact e


lemma broadGradient {a : ℝ} (ha : Window a) :
    |a*FourFive.residual a| ≤ 1/50000 := by
  have hi : a ≤ 14 := ha.2.trans (by norm_num [right])
  have lo := windowHigh ha
  obtain ⟨l,h⟩ := broadResidual
    (le_trans (by norm_num [left,dLo,order,FourFive.D,depth]) ha.1)
    (ha.2.trans (by norm_num [right,dHi,order,FourFive.D,depth]))
  rw [abs_mul,abs_of_pos (by linarith : 0<a)]
  exact (mul_le_mul hi (abs_le.mpr ⟨by linarith only [l],h.le⟩) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

#print axioms broadGradient


abbrev v := input X Y
lemma lv : Law v := inputLaw (by decide +kernel) (by decide +kernel)
lemma fv : Full v := by
  intro i
  cases i using Fin.cases with
  | zero => norm_num [v,input,X,Y]
  | succ j => norm_num [v,input,X,Y]

def shift (q : Q5) (i : Fin 5) := Real.log (q i) - Real.log (v i)
def delta (q : Q5) := shift q 0 - shift q 1

/-- Restriction of the lower Hessian bound to the line with four equal light
coordinates. The squared norm in centered log coordinates is 4/5 times delta². -/
def Support : Prop := ∀ a : ℝ, Window a → ∀ q : Q5,
    Law q → Full q → q ∈ Cell.ball r → q = spike (q 0) 0 →
    F a v + (a*FourFive.residual a)*delta q + (2/5)*(delta q)^2 ≤ F a q

lemma narrow {D G V W : ℝ} (bd : |G| ≤ 1/50000)
    (h : V+G*D+(2/5)*D^2 ≤ W) (k : W≤V) : |D|≤1/10000 := by
  have e : (2/5)*D^2 ≤ 1/50000 * |D| := by
    calc
      _ ≤ -(G*D) := by linarith only [h,k]
      _ ≤ |G*D| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right bd (abs_nonneg _)
  rw [← sq_abs D] at e
  by_contra! gt
  nlinarith only [e,gt]

lemma shiftBound {q : Q5} (symm : q = spike (q 0) 0)
    (small : |delta q| ≤ 1/10000) (i j : Fin 5) :
    shift q i - shift q j ≤ 1/10000 := by
  have l (k : Fin 5) (hk : k ≠ 0) : shift q k = shift q 1 := by
    have e : q k = q 1 := by
      calc
        _ = spike (q 0) 0 k := congrFun symm k
        _ = spike (q 0) 0 1 := by simp [spike,hk]
        _ = _ := (congrFun symm 1).symm
    have f : v k = v 1 := by
      cases k using Fin.cases with
      | zero => contradiction
      | succ n => rfl
    rw [shift,shift,e,f]
  obtain ⟨low,high⟩ := abs_le.mp small
  unfold delta at low high
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j; norm_num
    rwa [l j hj]
  rw [l i hi]
  by_cases hj : j=0
  · subst j; linarith only [low]
  rw [l j hj]
  norm_num

def stretch : ℝ := 5001/5000

lemma boundRatio {q : Q5} (fq : Full q) (i j : Fin 5)
    (bound : shift q i - shift q j ≤ 1/10000) :
    q i * v j ≤ stretch * v i * q j := by
  have h : Real.log (q i * v j / (v i * q j)) ≤ 1/10000 := by
    rw [Real.log_div (mul_pos (fq i) (fv j)).ne' (mul_pos (fv i) (fq j)).ne',
      Real.log_mul (fq i).ne' (fv j).ne',Real.log_mul (fv i).ne' (fq j).ne']
    unfold shift at bound
    linarith only [bound]
  have e := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos (mul_pos (fq i) (fv j)) (mul_pos (fv i) (fq j)))] at e
  rw [mul_assoc,← div_le_iff₀ (mul_pos (fv i) (fq j))]
  exact e.trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    (by norm_num [stretch]))

lemma closeToWitness (d : Regions) (t : Support) {a : ℝ} (w : Window a)
    {q : Q5} (o : finiteBest 4 a q) (hq : q ∈ Cell.ball r) (i : Fin 5) :
    q i ≤ stretch * v i := by
  have f := finiteBestFull (n:=3) (win w) o
  have s := (biasedShape (win w) (d.heavySide _ w) o hq).2.2
  have small := narrow (broadGradient w) (t a w q o.1 f hq s) (logBest o lv)
  have e := sum_le_sum (s:=univ) (fun j _ => boundRatio f i j (shiftBound s small i j))
  rw [← mul_sum,← mul_sum,lv.2,o.1.2,mul_one,mul_one] at e
  exact e


lemma pointwiseMass {p q : Q5} (lp : Law p) (cmp : ∀ i, p i ≤ stretch * q i)
    {z : Z5} (hz : total z = 4) :
    mass (List.replicate 4 p) z ≤ stretch^4 * mass (List.replicate 4 q) z := by
  have h : mono p z ≤ stretch^4 * mono q z := by
    have hprod (s : Finset (Fin 5)) :
        ∏ i ∈ s, (p i)^(z i) ≤ ∏ i ∈ s, (stretch*q i)^(z i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s ni ih =>
        rw [prod_insert ni,prod_insert ni]
        exact mul_le_mul (pow_le_pow_left₀ (lp.1 i) (cmp i) _) ih
          (prod_nonneg (fun j _ => pow_nonneg (lp.1 j) _))
          (pow_nonneg ((lp.1 i).trans (cmp i)) _)
    have e := hprod univ
    simp_rw [mul_pow] at e
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,show ∑ i, z i = 4 from hz] at e
    exact e
  rw [iidMass _ _ _ hz,iidMass _ _ _ hz,← mul_div_assoc,mul_left_comm (stretch^4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (by unfold fac; positivity)

lemma peakSlack {z : Z5} (hz : total z = 4) :
    stretch^4 * mass (List.replicate 4 v) z ≤ m * rho := by
  have ok : ∀ t ∈ keys, 0 < baseDen X Y t.2 ∧
      5001^4 * baseNum X Y t.1 * 500 ≤ 499 * (5000^4 * baseDen X Y t.2) := by decide +kernel
  have mem : key z ∈ keys := by
    rw [← keysCheck]
    exact List.mem_map_of_mem ((countsMem _).mpr hz)
  obtain ⟨p,c⟩ := ok (key z) mem
  change 0 < baseDen X Y (denom z) at p
  change 5001^4 * baseNum X Y (z 0) * 500 ≤ 499 * (5000^4 * baseDen X Y (denom z)) at c
  have bd : stretch^4 * base X Y (z 0,denom z,1) ≤ rho := by
    unfold stretch base rho
    rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by dsimp; positivity) (by norm_num)]
    exact_mod_cast c
  change stretch^4 * mass (draws X Y) z ≤ _
  rw [exactMass z hz,mul_left_comm]
  exact mul_le_mul_of_nonneg_left bd (by norm_num)

def SmallPeak (q : Q5) := ∀ z ∈ outcomes (Fin 5) 4,
    mass (List.replicate 4 q) z ≤ m*rho

theorem branchPeak (d : Regions) (t : Support) {a : ℝ} (w : Window a)
    {q : Q5} (o : finiteBest 4 a q) (hq : q ∈ Cell.ball r) : SmallPeak q := by
  intro z hz
  have h := (memOut z 4).mp hz
  exact (pointwiseMass o.1 (closeToWitness d t w o hq) h).trans (peakSlack h)

#print axioms branchPeak


lemma growth {a h : ℝ} (pos : 0<h) {q : Q5} (fq : Full q) (p : SmallPeak q) :
    P (a+h) q ≤ (m*rho)^h * P a q := by
  unfold P powerSum
  rw [List.length_replicate,mul_sum]
  apply sum_le_sum
  intro z hz
  have f := iidPos fq 4 z hz
  rw [Real.rpow_add f,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow f.le (p z hz) pos.le)
    (Real.rpow_nonneg f.le a)

lemma uniformGrowth {a h : ℝ} (ha : 13≤a) (pos : 0<h) :
    (m*rho)^h * P a u < P (a+h) u := by
  have e (x : ℝ) : P x u = m^x * score 1 1 x := exactPower 1 1 x
  have pm : 0<m := by norm_num [m]
  rw [e,e,Real.mul_rpow pm.le rhoPos.le,Real.rpow_add pm]
  calc
    _ = (m^a * m^h) * (rho^h * score 1 1 a) := by ring
    _ < _ := mul_lt_mul_of_pos_left (uniformSlope ha pos) (by positivity)

theorem persists {a b : ℝ} (ha : 13≤a) (lt : a<b) {q : Q5}
    (fq : Full q) (p : SmallPeak q) (comp : P a q ≤ P a u) : P b q < P b u := by
  have pos := sub_pos.mpr lt
  have h := (growth (a:=a) pos fq p).trans_lt
    ((mul_le_mul_of_nonneg_left comp (Real.rpow_nonneg
      (mul_nonneg (by norm_num [m] : 0≤m) rhoPos.le) (b-a))).trans_lt (uniformGrowth ha pos))
  rwa [add_sub_cancel] at h

#print axioms persists


lemma strictGap {G D V U W : ℝ} (gap : 1/10^31 < V-U)
    (small : (5/4:ℝ)*G^2 < 1/10^35)
    (bound : V + G*D + (2/5)*D^2 ≤ W) : U < W := by
  linarith only [gap,small,bound,sq_nonneg (D+(5/4)*G)]

lemma atLeft (t : Support) {q : Q5} (lq : Law q) (fq : Full q)
    (hq : q ∈ Cell.ball r) (symm : q = spike (q 0) 0) :
    F (order nLo) u < F (order nLo) q := by
  have lo : Window (order nLo) := by
    norm_num [Window,left,right,order,nLo,FourFive.D,depth]
  have grad := gradientBound (a:=order nLo) le_rfl (by norm_num [order,nLo,nHi,FourFive.D,depth])
  have gap : 1/10^31 < F (order nLo) v - F (order nLo) u := witnessLogGap
  exact strictGap gap grad (t _ lo q lq fq hq symm)

theorem globalBracket (d : Regions) (t : Support) :
    left < order nLo ∧ order nLo < firstLoss ∧ firstLoss < order nHi ∧ order nHi < right := by
  refine ⟨by norm_num [left,order,nLo,FourFive.D,depth],?_,firstLossBoundary.2.1,
    by norm_num [right,order,nHi,FourFive.D,depth]⟩
  obtain ⟨lo,hi,q,o,hq⟩ := criticalWindow d
  have w : Window firstLoss := ⟨lo.le,hi.le⟩
  have fq := finiteBestFull (n:=3) (win w) o
  have symm := (biasedShape (win w) (d.heavySide _ w) o hq).2.2
  have gt := atLeft t o.1 fq hq symm
  by_contra! early
  have comp : P firstLoss q ≤ P firstLoss u := o.2 u lu
  have b : P (order nLo) q ≤ P (order nLo) u := by
    rcases early.eq_or_lt with e|lt
    · rwa [← e]
    exact (persists (windowHigh w) lt fq (branchPeak d t w o hq) comp).le
  exact gt.not_ge (Real.log_le_log (powerPos (repLaw 4 o.1) _) b)

#print axioms globalBracket


lemma uBest {a : ℝ} (lo : 3≤a) (hi : a≤firstLoss) : finiteBest 4 a u :=
  commonOfBits (n:=4) (by linarith : 1<a) lu (uniformThroughFirstLoss lo hi)

theorem before (d : Regions) (t : Support) {a : ℝ} (lo : 3≤a) (hi : a<firstLoss)
    (xs : List Q5) : Optimal a xs ↔ xs = uniform := by
  rw [common (by linarith : 1<a)]
  constructor
  · rintro ⟨p,o,rfl⟩
    suffices p = u from congrArg (List.replicate 4) this
    by_cases h : a≤left
    · exact below d lo h o
    have w : Window a := ⟨le_of_not_ge h,(hi.trans (criticalWindow d).2.1).le⟩
    by_contra ne
    obtain ⟨σ,hq⟩ := localizeBias d w o ne
    have oq := permBest o σ
    have m := persists (windowHigh w) hi (finiteBestFull (n:=3) (win w) oq)
      (branchPeak d t w oq hq) (oq.2 u lu)
    exact m.not_ge ((uBest firstLossBoundary.1.le le_rfl).2 _ oq.1)
  intro e
  exact ⟨u,uBest lo hi.le,e⟩

lemma noUniform (d : Regions) (t : Support) {a : ℝ} (hi : firstLoss<a) :
    ¬finiteBest 4 a u := by
  obtain ⟨l,h,q,o,hq⟩ := criticalWindow d
  have w : Window firstLoss := ⟨l.le,h.le⟩
  have m := persists (windowHigh w) hi (finiteBestFull (n:=3) (win w) o)
    (branchPeak d t w o hq) (o.2 u lu)
  exact fun ou => m.not_ge (ou.2 _ o.1)

theorem after (d : Regions) (t : Support) {a : ℝ} (lo : firstLoss<a) (hi : a≤right) :
    ∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (spike x) ∧
      ∀ xs : List Q5, Optimal a xs ↔ ∃ i : Fin 5, xs = List.replicate 4 (spike x i) := by
  have w : Window a := ⟨((criticalWindow d).1.trans lo).le,hi⟩
  obtain ⟨p,o⟩ := finiteAttained (I:=Fin 5) 4 (win w)
  have ne {y : Q5} (op : finiteBest 4 a y) : y ≠ u :=
    fun e => noUniform d t lo (e ▸ op)
  obtain ⟨σ,hq⟩ := localizeBias d w o (ne o)
  have oq := permBest o σ
  obtain ⟨gt,lt,_⟩ := biasedShape (win w) (d.heavySide a w) oq hq
  have eq := orbit d w oq hq
  refine ⟨_,gt,lt,spikeInj gt,fun xs => ?_⟩
  rw [common (win w)]
  constructor
  · rintro ⟨q,op,rfl⟩
    obtain ⟨i,e⟩ := (eq q).mp ⟨op,ne op⟩
    exact ⟨i,congrArg (List.replicate 4) e⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,((eq _).mpr ⟨i,rfl⟩).1,rfl⟩

#print axioms before
#print axioms after

/-- The two equations written directly in count masses. On the symmetric
line the heavy score alone suffices, since the five scores sum to zero. -/
def Contact (a : ℝ) (q : Q5) : Prop :=
  Window a ∧ Law q ∧ Full q ∧ q ∈ Cell.ball r ∧ q = spike (q 0) 0 ∧
    F a q = F a u ∧ grad a q 0 = 0

lemma sumGrad {p : Q5} (lp : Law p) (a : ℝ) : ∑ i, grad a p i = 0 := by
  have eq : ∑ i, ∑ z ∈ outcomes (Fin 5) (3+1),
      mass (List.replicate (3+1) p) z ^ a * ((z i:ℝ)-((↑(3:ℕ):ℝ)+1)*p i) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro z hz
    have t : ∑ j, z j = 3+1 := (memOut ..).mp hz
    rw [← mul_sum,sum_sub_distrib,← mul_sum,lp.2,← Nat.cast_sum,t]
    norm_num
  unfold grad deriv
  rw [← sum_div,← mul_sum,eq,mul_zero,zero_div]

lemma axisZero {a : ℝ} {p q : Q5} (lp : Law p) (sp : p = spike (p 0) 0)
    (sq : q = spike (q 0) 0) (zero : grad a p 0 = 0) :
    ∑ i, grad a p i * (Real.log (q i) - Real.log (p i)) = 0 := by
  have light {b : Q5} (s : b = spike (b 0) 0) (i : Fin 5) (hi : i≠0) : b i = b 1 := by
    calc
      _ = spike (b 0) 0 i := congrFun s i
      _ = spike (b 0) 0 1 := by simp [spike,hi]
      _ = _ := (congrFun s 1).symm
  calc
    _ = ∑ i, grad a p i * (Real.log (q 1) - Real.log (p 1)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i=0
      · rw [h,zero,zero_mul,zero_mul]
      rw [light sq i h,light sp i h]
    _ = _ := by rw [← sum_mul,sumGrad lp,zero_mul]

lemma contactWins (d : Regions) {a : ℝ} {p : Q5} (c : Contact a p) :
    finiteBest 4 a p ∧ finiteBest 4 a u := by
  obtain ⟨w,lp,fp,hp,sp,tie,g⟩ := c
  obtain ⟨x,ox⟩ := finiteAttained (I:=Fin 5) 4 (win w)
  have bestLog : F a p ≤ F a x := by
    by_cases e : x = u
    · rw [e,tie]
    obtain ⟨σ,hq⟩ := localizeBias d w ox e
    have oq := permBest ox σ
    have sq := (biasedShape (win w) (d.heavySide _ w) oq hq).2.2
    have le := logBest oq ox.1
    by_cases same : p = x ∘ σ
    · rwa [same]
    have gt := (d.heavySide _ w).support p _ lp fp oq.1 (finiteBestFull (n:=3) (win w) oq)
      hp hq same
    rw [axisZero lp sp sq g,add_zero] at gt
    exact gt.le.trans le
  have get {q : Q5} (lq : Law q) (h : F a q ≤ F a x) : finiteBest 4 a q := by
    have cmp : P a q ≤ P a x :=
      (Real.log_le_log_iff (powerPos (repLaw 4 lq) a) (powerPos (repLaw 4 ox.1) a)).mp h
    exact ⟨lq,fun s ls => cmp.trans (ox.2 s ls)⟩
  exact ⟨get lp bestLog,get lu (tie.symm.trans_le bestLog)⟩

theorem uniqueContact (d : Regions) (t : Support) :
    ∃ q : Q5, Contact firstLoss q ∧
      ∀ (a : ℝ) (p : Q5), Contact a p → a = firstLoss ∧ p = q := by
  obtain ⟨lo,hi,q,o,hq⟩ := criticalWindow d
  have w : Window firstLoss := ⟨lo.le,hi.le⟩
  have eq := (logBest o lu).antisymm (logBest (uBest firstLossBoundary.1.le le_rfl) o.1)
  refine ⟨q,⟨w,o.1,finiteBestFull (n:=3) (win w) o,hq,
    (biasedShape (win w) (d.heavySide _ w) o hq).2.2,eq,flat (win w) o 0⟩,?_⟩
  intro a p hp
  obtain ⟨op,ou⟩ := contactWins d hp
  have winp := hp.1
  have loc := hp.2.2.2.1
  have same : a = firstLoss := by
    apply le_antisymm (le_of_not_gt fun h => noUniform d t h ou)
    by_contra! early
    have f := finiteBestFull (n:=3) (win winp) op
    exact (persists (windowHigh winp) early f (branchPeak d t winp op loc) (op.2 u lu)).not_ge
      ((uBest firstLossBoundary.1.le le_rfl).2 _ op.1)
  subst a
  exact ⟨rfl,oneInBall (win w) (d.heavySide _ w) op o loc hq⟩

#print axioms uniqueContact
end Transition
end

noncomputable section
namespace LowFive
open Real Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def sh (z : ℝ) := exp z - exp (-z)

lemma second {z d : ℝ} (pz : 0<z) (pd : 0<d) : 2*sh z < sh (z+d)+sh (z-d) := by
  have a : exp d + exp (-d) > 2 := by
    have eq : exp d * exp (-d) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    have t := exp_lt_exp.mpr pd
    rw [exp_zero] at t
    apply lt_of_mul_lt_mul_left _ (exp_pos d).le
    linarith only [eq,sq_pos_of_pos (sub_pos.mpr t)]
  have b := mul_pos (sub_pos.mpr (exp_lt_exp.mpr (show -z<z by linarith))) (sub_pos.mpr a)
  unfold sh
  rw [sub_eq_add_neg z d,neg_add,neg_add,neg_neg,exp_add,exp_add,exp_add,exp_add]
  linarith only [b]

lemma shBound {z c : ℝ} (pz : 0<z) (hc : 1≤c) : c * sh z ≤ sh (c*z) := by
  let y := c*z
  have hy : z ≤ y := le_mul_of_one_le_left pz.le hc
  let f := fun v => y * sh v - v * sh y
  have cont : Continuous f := by unfold f sh; fun_prop
  obtain ⟨w,hw,top⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc 0 y).Nonempty from ⟨z,pz.le,hy⟩) cont.continuousOn
  have cert : f w ≤ 0 := by
    by_contra! pos
    have l : 0<w := hw.1.lt_of_ne (by rintro e; rw [← e] at pos; simp [f,sh] at pos)
    have r : w<y := hw.2.lt_of_ne (by rintro e; rw [e] at pos; simp [f] at pos)
    let d := min w (y-w)
    have pd : 0<d := lt_min l (sub_pos.mpr r)
    have hd : d ≤ w := min_le_left .. 
    have hd' : d ≤ y-w := min_le_right ..
    have u : f (w+d) ≤ f w := top (show w+d ∈ Set.Icc 0 y from ⟨by linarith,by linarith⟩)
    have v : f (w-d) ≤ f w := top (show w-d ∈ Set.Icc 0 y from ⟨by linarith,by linarith⟩)
    unfold f at u v
    linarith only [u,v,mul_lt_mul_of_pos_left (second l pd) (pz.trans_le hy)]
  have e := (top (show z ∈ Set.Icc 0 y from ⟨pz.le,hy⟩)).trans cert
  apply le_of_mul_le_mul_left _ pz
  unfold f y at e
  linarith only [e]

lemma rootBound {t a : ℝ} (pt : 0<t) (lt : t<1) (ha : 3≤a) :
    (a-1)*t^(a/2)*(1-t) ≤ t-t^a := by
  let z := -log t/2
  have pz : 0<z := by unfold z; linarith [Real.log_neg pt lt]
  have h := mul_le_mul_of_nonneg_left (shBound (c:=a-1) pz (by linarith))
    (exp_pos (log t*((a+1)/2))).le
  unfold sh z at h
  rw [mul_left_comm _ (a-1),mul_sub,mul_sub (exp _) _ _,← exp_add,← exp_add,← exp_add,← exp_add] at h
  rw [show log t*((a+1)/2) + -log t/2 = log t*(a/2) by ring,
      show log t*((a+1)/2) + -(-log t/2) = log t*(a/2)+log t by ring,
      show log t*((a+1)/2) + (a-1)*(-log t/2) = log t by ring,
      show log t*((a+1)/2) + -((a-1)*(-log t/2)) = log t*a by ring,
      exp_add,exp_log pt] at h
  rw [Real.rpow_def_of_pos pt,Real.rpow_def_of_pos pt]
  linarith only [h]


lemma interpolate {a b k n : ℝ} (ha : 3≤a) (hi : a≤4.45) (p : 0<b)
    (l : b^(3/n) ≤ k*2) (h : b^(4.45/n) ≤ k*3.45) :
    b^(a/n) ≤ k*(a-1) := by
  let t := (a-3)/1.45
  have t0 : 0≤t := by unfold t; norm_num at hi ⊢; linarith
  have t1 : 0≤1-t := by unfold t; norm_num at hi ⊢; linarith
  have g := Real.geom_mean_le_arith_mean2_weighted t1 t0
    (Real.rpow_pos_of_pos p (3/n)).le (Real.rpow_pos_of_pos p (4.45/n)).le (by ring)
  rw [← Real.rpow_mul p.le,← Real.rpow_mul p.le,← Real.rpow_add p,
    show 3/n*(1-t)+4.45/n*t=a/n by unfold t; ring] at g
  exact g.trans ((add_le_add (mul_le_mul_of_nonneg_left l t1)
    (mul_le_mul_of_nonneg_left h t0)).trans_eq (by unfold t; ring))

lemma evalBound {b c x : ℝ} (p : 0<b) (q : 0<c) {n m : ℕ} (pm : 0<m)
    (e : x*m = (n:ℝ)) (h : b^n ≤ c^m) : b^x ≤ c := by
  have s : (b^x)^m ≤ c^m := by
    rw [← Real.rpow_mul_natCast p.le,e,Real.rpow_natCast]
    exact h
  exact le_of_not_gt fun gt => (pow_lt_pow_left₀ gt q.le pm.ne').not_ge s

theorem constants {a : ℝ} (ha : 3≤a) (hi : a≤4.45) :
    8 ≤ (2:ℝ)^a ∧ (2:ℝ)^a ≤ 13/2*(a-1) ∧ 3 ≤ (3:ℝ)^a ∧
    (3:ℝ)^a ≤ 45/4*(a-1)^2 ∧ (3:ℝ)^a ≤ 9/5*(a-1)*2^a := by
  have A := interpolate (k:=13/2) (b:=2) (n:=1) ha hi (by norm_num)
    (evalBound (n:=3) (m:=1) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
    (evalBound (n:=89) (m:=20) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have B := interpolate (k:=67/20) (b:=3) (n:=2) ha hi (by norm_num)
    (evalBound (n:=3) (m:=2) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
    (evalBound (n:=89) (m:=40) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have C := interpolate (k:=9/5) (b:=3/2) (n:=1) ha hi (by norm_num)
    (evalBound (n:=3) (m:=1) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
    (evalBound (n:=89) (m:=20) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  rw [div_one] at A C
  rw [Real.div_rpow (by norm_num) (by norm_num),div_le_iff₀ (by positivity)] at C
  have b := pow_le_pow_left₀ (by positivity) B 2
  rw [← Real.rpow_mul_natCast (by norm_num),show a/2 * (↑(2:ℕ):ℝ)=a by norm_num] at b
  refine ⟨?_,A,?_,by linarith only [b,sq_nonneg (a-1)],C⟩
  · exact le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha)
  exact le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) ha)


def tri (j z : ℝ) := 3+j*(z^2-z)

lemma triPos {j z : ℝ} (pj : 0≤j) (hj : j≤45/4) : 0 < tri j z := by
  unfold tri
  linarith only [hj,mul_nonneg pj (sq_nonneg (z-1/2))]

lemma quartic {j z : ℝ} (pj : 0≤j) (hj : j≤45/4) (pz : 0≤z) (hz : z≤2) :
    1/25 + z*(2*z-1-z^2) + 3*z^2*tri j z > 0 := by
  unfold tri
  by_cases h : z≤1
  · have m := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonpos_right hj (by nlinarith : z^2-z ≤ 0)) (sq_nonneg z)
    linarith only [m,sq_nonneg (z^2-139/270*z+4/139),sq_nonneg z]
  have m := mul_nonneg (sq_nonneg z) (mul_nonneg pj (by nlinarith : 0≤z^2-z))
  linarith only [m,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz),
    show 0≤z^2-z by nlinarith,sq_nonneg z]

lemma core {A B c R x : ℝ} (pc : 2≤c) (hc : c≤3.45)
    (pa : 8≤A) (ha : A≤13/2*c) (pb : 3≤B) (hb : B≤45/4*c^2)
    (rat : B ≤ 9/5*c*A) (px : 0<x) (r : c*x ≤ R) :
    0 ≤ 2*(R*(1+x^2)+x^2)-A*x^2 + A/3*x^2*R ∧
    0 < 3*(R*(1+x^2+x^4)+x^2+x^4)+B*x^2*(R-1-x^2) ∧
    0 < 4*(R*(1+x^2+x^4+x^6)+x^2+x^4+x^6)+
      A^2*x^2*(2*R*(1+x^2)+2*x^2-1-x^4)-2*A*B*x^4 +
      3*A^2*x^2*(3*(R*(1+x^2+x^4)+x^2+x^4)+B*x^2*(R-1-x^2)) := by
  have cp : 0<c := by linarith
  have ap : 0<A := by linarith
  have bp : 0<B := by linarith
  have rp : 0<R := (by positivity : 0<c*x).trans_le r
  have q : A-2≤6*c := by norm_num at hc; linarith
  constructor
  · have t : 0 ≤ 2-6*x+14/3*x^2 := by nlinarith [sq_nonneg (x-9/14)]
    linarith only [mul_le_mul_of_nonneg_right r
        (by positivity : 0≤2*(1+x^2)+A/3*x^2),
      mul_le_mul_of_nonneg_right q (sq_nonneg x),mul_le_mul_of_nonneg_right pa
        (by positivity : 0≤c*x^3),mul_nonneg (mul_pos cp px).le t]
  let s := 1+x^2
  let z := c*x/s
  let j := (B-3)/c^2
  have ps : 0<s := by unfold s; positivity
  have pj : 0≤j := div_nonneg (sub_nonneg.mpr pb) (by positivity)
  have hj : j≤45/4 := (div_le_iff₀ (by positivity : 0<c^2)).mpr (by linarith)
  have pz : 0≤z := by unfold z; positivity
  have hz : z≤2 := by
    rw [show z = c*x/s from rfl,div_le_iff₀ ps]
    unfold s
    norm_num at hc
    nlinarith [sq_nonneg (x-1)]
  have lower :
      c*x*s^2*tri j z ≤ 3*(R*(1+x^2+x^4)+x^2+x^4)+B*x^2*(R-1-x^2) := by
    have eq : c*x*s^2*tri j z = 3*c*x*s^2 + (B-3)*x^2*(c*x-s) := by
      unfold tri j z
      field_simp
    rw [eq]
    unfold s
    linarith only [mul_le_mul_of_nonneg_right r
      (by positivity : 0≤3*(1+x^2+x^4)+B*x^2),show 0<x^4 by positivity]
  refine ⟨lt_of_lt_of_le (mul_pos (by positivity) (triPos pj hj)) lower,?_⟩
  have sq : A^2 ≤ 50*c^2 := by
    linarith only [pow_le_pow_left₀ ap.le ha 2,sq_nonneg c]
  have base : 2*c*x*s^3 + A^2*x^2*(2*c*x*s-s^2-c^2*x^2) +
      3*A^2*x^2*(c*x*s*tri j z) > 0 := by
    have e : A^2*x*s^3/c*(1/25+z*(2*z-1-z^2)+3*z^2*tri j z) =
        A^2*x*s^3/(25*c) + A^2*x^2*(2*c*x*s-s^2-c^2*x^2) +
          3*A^2*x^2*(c*x*s*tri j z) := by
      generalize tri j z = w
      unfold z
      field_simp
    have good := mul_pos (by positivity : 0<A^2*x*s^3/c) (quartic pj hj pz hz)
    rw [e] at good
    have le : A^2*x*s^3/(25*c) ≤ 2*c*x*s^3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right sq (by positivity : 0≤x*s^3)]
    linarith only [good,le]
  have bd : 2*B ≤ (4+c^2)*A := by
    linarith only [rat,mul_nonneg ap.le (sq_nonneg (c-2)),mul_pos cp ap]
  have more : c*x*s*tri j z ≤ c*x*s^2*tri j z := by
    apply mul_le_mul_of_nonneg_right _ (triPos pj hj).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold s; nlinarith [sq_nonneg (x^2)]
  have aux := mul_le_mul_of_nonneg_left (more.trans lower) (by positivity : 0≤3*A^2*x^2)
  unfold s at aux base
  linarith only [aux,base,mul_le_mul_of_nonneg_left bd (by positivity : 0≤A*x^4),
    mul_le_mul_of_nonneg_right r (by positivity : 0≤4*(1+x^2+x^4+x^6)+2*A^2*x^2*(1+x^2)),
    mul_nonneg (by positivity : 0≤c*x*(1+x^2)) (sq_nonneg (1-x^2)),
    show 0≤x^2+x^4+x^6 by positivity]
#print axioms core


open Window

lemma evalTerm {t : ℝ} (pt : 0<t) (a : ℝ) {h k : ℕ} (hk : k≤h) :
    wt a t h k = (h.choose k:ℝ)^a * (t^a)^(h-k) := by
  have p : 0 < (h.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [wt,Real.mul_rpow p.le (by positivity),← Real.rpow_natCast_mul pt.le,
    mul_comm (↑(h-k):ℝ),Real.rpow_mul_natCast pt.le]

lemma fourSlopes {t a : ℝ} (pt : 0<t) (ht : t<1) (ha : 3≤a) (hi : a≤4.45) :
    let s := fun n => slope n (a,t)
    0 < s 1 ∧ 0 ≤ s 2 + (2:ℝ)^a/3*t^a*s 1 ∧ 0 < s 3 ∧
      0 < s 4+3*((2:ℝ)^a)^2*t^a*s 3 := by
  let x := t^(a/2)
  let A := (2:ℝ)^a
  let B := (3:ℝ)^a
  let R := (t-t^a)/(1-t)
  have px : 0<x := Real.rpow_pos_of_pos pt _
  have r : (a-1)*x ≤ R := (le_div_iff₀ (sub_pos.mpr ht)).mpr (rootBound pt ht ha)
  have id : x^2 = t^a := by
    unfold x
    rw [← Real.rpow_mul_natCast pt.le,show a/2*(↑(2:ℕ):ℝ)=a by norm_num]
  have e : (1-t)*R = t-x^2 := by rw [id]; exact mul_div_cancel₀ _ (sub_pos.mpr ht).ne'
  have h4 : (4:ℝ)^a = A^2 := by
    unfold A
    rw [show (4:ℝ)=2^2 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
      mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have h6 : (6:ℝ)^a = A*B := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
  have s1 : slope 1 (a,t) = R := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    rw [divide _ _ pt.le,e,id]
    norm_num [bias,Finset.sum_range_succ,wt,Cube.bal]
    ring
  have s2 : slope 2 (a,t) = 2*(R*(1+x^2)+x^2)-A*x^2 := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    rw [divide _ _ pt.le]
    norm_num [bias,Finset.sum_range_succ,evalTerm pt a (by decide : 0≤2),
      evalTerm pt a (by decide : 1≤2),evalTerm pt a (by decide : 2≤2),Cube.bal,← id,A]
    linear_combination -2*(1+x^2)*e
  have s3 : slope 3 (a,t) = 3*(R*(1+x^2+x^4)+x^2+x^4)+B*x^2*(R-1-x^2) := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    rw [divide _ _ pt.le]
    norm_num [bias,Finset.sum_range_succ,evalTerm pt a (by decide : 0≤3),
      evalTerm pt a (by decide : 1≤3),evalTerm pt a (by decide : 2≤3),
      evalTerm pt a (by decide : 3≤3),Cube.bal,← id,B,Nat.choose]
    linear_combination -(3*(1+x^2+x^4)+3^a*x^2)*e
  have s4 : slope 4 (a,t) = 4*(R*(1+x^2+x^4+x^6)+x^2+x^4+x^6)+
      A^2*x^2*(2*R*(1+x^2)+2*x^2-1-x^4)-2*A*B*x^4 := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    rw [divide _ _ pt.le]
    norm_num [bias,Finset.sum_range_succ,evalTerm pt a (by decide : 0≤4),
      evalTerm pt a (by decide : 1≤4),evalTerm pt a (by decide : 2≤4),
      evalTerm pt a (by decide : 3≤4),evalTerm pt a (by decide : 4≤4),Cube.bal,← id,Nat.choose,h4,h6]
    linear_combination -(4*(1+x^2+x^4+x^6)+2*A^2*x^2*(1+x^2))*e
  obtain ⟨p,q,b,d,f⟩ := constants ha hi
  have aux := core (by linarith : 2≤a-1) (by norm_num at hi ⊢; linarith) p q b d f px r
  dsimp only
  rw [s1,s2,s3,s4,← id]
  exact ⟨(mul_pos (by linarith : 0<a-1) px).trans_le r,aux⟩

#print axioms fourSlopes


open Direct FourFive
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def tag (z : Z5) : Quad :=
  if z 0 = 0 ∧ z 1 ≠ 0 then (z 1,z 2,z 3,z 4) else (0,0,0,0)

def tags : List Quad := [
  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),
  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),
  (0,0,0,0),  (1,0,0,3),  (1,0,1,2),  (1,0,2,1),  (1,0,3,0),  (1,1,0,2),  (1,1,1,1),
  (1,1,2,0),  (1,2,0,1),  (1,2,1,0),  (1,3,0,0),  (2,0,0,2),  (2,0,1,1),  (2,0,2,0),
  (2,1,0,1),  (2,1,1,0),  (2,2,0,0),  (3,0,0,1),  (3,0,1,0),  (3,1,0,0),  (4,0,0,0),
  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),
  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),
  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),
  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),
  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0),  (0,0,0,0)]

lemma tagged : (counts 5 4).map tag = tags := by decide +kernel

def combine (A B d x y z : ℝ) (s : ℕ → ℝ) :=
  d^4*s 4 + A^2*d^3*(x+y+z)*s 3 +
    A*B*d^2*(x^2+y^2+z^2+A*(x*y+x*z+y*z))*s 2 +
    A^2*d*(x^3+y^3+z^3+B*(x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y)+A*B*x*y*z)*s 1

def termQ (a d x y z : ℝ) (s : ℕ → ℝ) (m : Quad) :=
  ((24:ℝ)/(m.1.factorial * (m.2.1.factorial *
    (m.2.2.1.factorial * m.2.2.2.factorial)):ℕ))^a *
    d^m.1*x^m.2.1*y^m.2.2.1*z^m.2.2.2 * s m.1

lemma groupTags (a d x y z : ℝ) (s : ℕ → ℝ) (e : s 0 = 0) :
    (tags.map (termQ a d x y z s)).sum = combine (2^a) (3^a) d x y z s := by
  have p : (4:ℝ)^a = ((2:ℝ)^a)^2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),sq]
  have q : (6:ℝ)^a = (2:ℝ)^a*3^a := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
  have b : (12:ℝ)^a = ((2:ℝ)^a)^2*3^a := by
    rw [show (12:ℝ)=4*3 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),p]
  have c : (24:ℝ)^a = ((2:ℝ)^a)^2*(2^a*3^a) := by
    rw [show (24:ℝ)=4*6 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),p,q]
  norm_num [tags,termQ,combine,Nat.factorial,e,p,q,b,c]
  ring

lemma mulExp {x : ℝ} (hx : 0<x) (n : ℕ) (a : ℝ) : (x^n)^a = (x^a)^n := by
  rw [← Real.rpow_natCast_mul hx.le,mul_comm,Real.rpow_mul_natCast hx.le]

lemma groupPair {p : Q5} (fp : Full p) (a : ℝ) (s : ℕ → ℝ) (e : s 0 = 0) :
    (∑ z ∈ merged, (Cube.outside p 0 1 z 4 * p 0 ^ z 1)^a * s (z 1)) =
    combine (2^a) (3^a) (p 0^a) (p 2^a) (p 3^a) (p 4^a) s := by
  let g := termQ a (p 0^a) (p 2^a) (p 3^a) (p 4^a) s
  have id : (∑ z ∈ merged, (Cube.outside p 0 1 z 4 * p 0 ^ z 1)^a * s (z 1)) =
      ∑ z ∈ outcomes (Fin 5) 4, g (tag z) := by
    rw [merged,sum_filter]
    apply sum_congr rfl
    intro z _
    unfold tag
    by_cases h : z 0 = 0
    · rw [ite_eq_left h]
      by_cases j : z 1 = 0
      · simp [g,termQ,j,e]
      rw [ite_eq_left ⟨h,j⟩]
      have indices : ((univ : Finset (Fin 5)).erase 0).erase 1 = {2,3,4} := by decide
      let K := (z 1).factorial * ((z 2).factorial * ((z 3).factorial * (z 4).factorial))
      have eq : Cube.outside p 0 1 z 4 * p 0 ^ z 1 =
          (24/(K:ℝ)) * p 0 ^ z 1 * p 2 ^ z 2 * p 3 ^ z 3 * p 4 ^ z 4 := by
        norm_num [Cube.outside,indices,K,Nat.factorial]
        ring
      rw [eq]
      have a0 := fp 0
      have a2 := fp 2
      have a3 := fp 3
      have a4 := fp 4
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),mulExp a0,mulExp a2,mulExp a3,mulExp a4]
      rfl
    simp [g,termQ,h,e]
  have full : outcomes (Fin 5) 4 = (counts 5 4).toFinset := by
    ext z
    rw [memOut,List.mem_toFinset,countsMem]
    rfl
  have seq : (counts 5 4).map (fun z => g (tag z)) = tags.map g := by
    rw [← tagged,List.map_map]; rfl
  rw [id,full,List.sum_toFinset _ (countsNodup 5 4),seq]
  exact groupTags _ _ _ _ _ _ e


lemma combinedPos {A B d b x y z : ℝ} {s : ℕ → ℝ}
    (pa : 0<A) (pb : 0<B) (pd : 0<d) (p : 0<b)
    (bx : b≤x) (by' : b≤y) (bz : b≤z)
    (h1 : 0<s 1) (h2 : 0≤s 2 + A/3*(b/d)*s 1) (h3 : 0<s 3)
    (h4 : 0<s 4 + 3*A^2*(b/d)*s 3) :
    0 < combine A B d x y z s := by
  have px := p.trans_le bx
  have py := p.trans_le by'
  have pz := p.trans_le bz
  let T := x^2+y^2+z^2+A*(x*y+x*z+y*z)
  let U := x^3+y^3+z^3+B*(x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y)+A*B*x*y*z
  have cross : b*(x*y+x*z+y*z) ≤ 3*x*y*z := by
    linarith only [mul_le_mul_of_nonneg_right bx (mul_pos py pz).le,
      mul_le_mul_of_nonneg_right by' (mul_pos px pz).le,mul_le_mul_of_nonneg_right bz (mul_pos px py).le]
  have mixed : b*(x^2+y^2+z^2) ≤ 3*(x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y) := by
    linarith only [mul_le_mul_of_nonneg_right by' (sq_nonneg x),
      mul_le_mul_of_nonneg_right bz (sq_nonneg y),mul_le_mul_of_nonneg_right bx (sq_nonneg z),
      show 0<x^2*z+y^2*x+z^2*y by positivity,show 0<x^2*y+y^2*z+z^2*x by positivity]
  have le : B/3*b*T ≤ U := by
    unfold T U
    linarith only [mul_le_mul_of_nonneg_left mixed pb.le,
      mul_le_mul_of_nonneg_left cross (mul_pos pa pb).le,show 0<x^3+y^3+z^3 by positivity]
  have hi := mul_le_mul_of_nonneg_left le (by positivity : 0≤A^2*d*s 1)
  have k : 0 ≤ A*B*d^2*T*s 2 + A^2*d*U*s 1 := by
    have tp : 0<T := by unfold T; positivity
    have g : 0 ≤ s 2*d + A/3*b*s 1 := by
      field_simp at h2
      linarith only [h2]
    linarith only [hi,mul_nonneg (by positivity : 0≤A*B*d*T) g]
  have j : 0<s 4*d + 3*A^2*b*s 3 := by
    field_simp at h4
    linarith only [h4]
  have gt := mul_pos (pow_pos pd 3) j
  have u := mul_le_mul_of_nonneg_left (show 3*b≤x+y+z by linarith only [bx,by',bz])
    (by positivity : 0≤A^2*d^3*s 3)
  unfold T U at k
  unfold combine
  linarith only [k,gt,u]

theorem minPair {p : Q5} (fp : Full p) (lt : p 1 < p 0)
    (small : ∀ i, p 1 ≤ p i) {a : ℝ} (ha : 3≤a) (hi : a≤4.45) :
    0 < pairSlope (a,p) := by
  let t := p 1 / p 0
  have pt : 0<t := div_pos (fp _) (fp _)
  have ht : t<1 := (div_lt_one (fp _)).mpr lt
  have e : slope 0 (a,t) = 0 := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    rw [Window.divide _ _ pt.le,mul_zero]
    simp [bias,Cube.bal]
  have bb (i : Fin 5) := Real.rpow_le_rpow (fp 1).le (small i) (by linarith : 0≤a)
  have h := fourSlopes pt ht ha hi
  dsimp only at h
  have u : t^a = (p 1)^a/(p 0)^a := Real.div_rpow (fp 1).le (fp 0).le a
  rw [u] at h
  rw [pairSlope]
  change 0 < ∑ z ∈ merged, (Cube.outside p 0 1 z 4 * p 0 ^ z 1) ^ a * slope (z 1) (a,t)
  rw [groupPair fp a (fun n => slope n (a,t)) e]
  exact combinedPos (by positivity) (by positivity) (Real.rpow_pos_of_pos (fp 0) a)
    (Real.rpow_pos_of_pos (fp 1) a) (bb 2) (bb 3) (bb 4) h.1 h.2.1 h.2.2.1 h.2.2.2
#print axioms minPair


open Transition
attribute [local irreducible] Direct.powerSum

/-- For five letters it suffices to compare one letter to a least likely letter.
No uniform sign of the two-trial binomial derivative is needed. -/
theorem uniformOnlyFive {a : ℝ} (ha : 3≤a) (hi : a≤4.45)
    {p : Q5} (o : finiteBest 4 a p) : p = u := by
  obtain ⟨m,_,hm⟩ := exists_min_image univ p univ_nonempty
  let σ := Equiv.swap 1 m
  let q := p ∘ σ
  have oq := permBest o σ
  have least (i : Fin 5) : q 1 ≤ q i := by
    unfold q σ
    rw [Function.comp_apply,Equiv.swap_apply_left]
    exact hm _ (mem_univ _)
  have gt : 1<a := by linarith
  have same (i : Fin 5) : q i = q 1 := by
    by_cases e : i = 1
    · rw [e]
    let τ := Equiv.swap 0 i
    have h0 : τ 0 = i := Equiv.swap_apply_left ..
    have h1 : τ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm e)
    have b := permBest oq τ
    by_contra ne
    have lt : (q ∘ τ) 1 < (q ∘ τ) 0 := by
      rw [Function.comp_apply,Function.comp_apply,h0,h1]
      exact (least i).lt_of_ne (Ne.symm ne)
    have small (k : Fin 5) : (q ∘ τ) 1 ≤ (q ∘ τ) k := by
      rw [Function.comp_apply,h1]
      exact least _
    have s : 0<pairSlope (a,q ∘ τ) :=
      minPair (finiteBestFull (n:=3) gt b) lt small ha hi
    exact (mul_pos (sub_pos.mpr lt) s).ne'
      (pairedZero (n:=3) (i:=(0:Fin 5)) (j:=1) gt b (by decide))
  have eq : p = fun _ => q 1 := by
    funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact same j
  have h := o.1.2
  rw [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  rw [eq,u,uniformInput]
  funext i
  linarith

theorem smoothing (a : ℝ) (ha : 3≤a) (hi : a≤4.45) (p : Q5) (lp : Law p) (ne : p≠u) :
    ∃ q : Q5, Law q ∧ powerSum a (List.replicate 4 q) < powerSum a (List.replicate 4 p) := by
  by_contra! h
  exact ne (uniformOnlyFive ha hi ⟨lp,h⟩)
#print axioms uniformOnlyFive
#print axioms smoothing
end LowFive
end

noncomputable section
namespace LowFive
open Direct FourFive Transition

theorem uniqueLists {a : ℝ} (ha : 3≤a) (hi : a≤4.45) (xs : List Q5) :
    Optimal a xs ↔ xs = uniform := by
  have g : 1<a := by linarith
  rw [common g]
  constructor
  · rintro ⟨p,o,rfl⟩
    exact congrArg (List.replicate 4) (uniformOnlyFive ha hi o)
  intro eq
  obtain ⟨p,o⟩ := finiteAttained (I:=Fin 5) 4 g
  exact ⟨p,o,eq.trans (congrArg (List.replicate 4) (uniformOnlyFive ha hi o)).symm⟩

theorem firstLossLower : 4.45 < firstLoss := by
  obtain ⟨p,o,ne⟩ := coexist
  exact lt_of_not_ge fun h => ne (uniformOnlyFive firstLossBoundary.1.le h o)
#print axioms uniqueLists
#print axioms firstLossLower
end LowFive
end


namespace Replay
inductive Split where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | time

inductive Plan where
  | W | L | B
  | cut (op : Split) (l r : Plan)

def tally (w l b : Nat) : Plan → Nat
  | .W => w
  | .L => l
  | .B => b
  | .cut _ x y => tally w l b x + tally w l b y

def nodes : Plan → Nat
  | .W | .L | .B => 1
  | .cut _ x y => nodes x + nodes y + 1

end Replay


namespace Replay.Lower
open Plan Split
def p1 : Plan := cut d1 W W
def p2 : Plan := cut d2 W W
def p3 : Plan := cut d8 W p2
def p4 : Plan := cut d1 p3 W
def p5 : Plan := cut d9 W p4
def p9 : Plan := cut d0 W W
def p10 : Plan := cut time p9 p9
def p11 : Plan := cut time p2 p2
def p13 : Plan := cut d6 W W
def p14 : Plan := cut d8 p13 W
def p15 : Plan := cut d3 p14 W
def p16 : Plan := cut d3 W W
def p17 : Plan := cut d6 p16 W
def p18 : Plan := cut d5 W p17
def p19 : Plan := cut d8 p18 W
def p20 : Plan := cut d2 p19 p15
def p21 : Plan := cut d9 W W
def p22 : Plan := cut time p21 p21
def p23 : Plan := cut d6 p22 W
def p24 : Plan := cut d9 p13 W
def p25 : Plan := cut time p24 p24
def p26 : Plan := cut d5 p25 p23
def p27 : Plan := cut d3 p26 W
def p28 : Plan := cut d8 p27 W
def p29 : Plan := cut d1 p28 p20
def p31 : Plan := cut d8 p16 W
def p32 : Plan := cut d6 p31 W
def p33 : Plan := cut d3 p13 W
def p34 : Plan := cut d2 p13 p33
def p35 : Plan := cut d8 p34 W
def p36 : Plan := cut d5 p35 p32
def p37 : Plan := cut d8 W W
def p38 : Plan := cut d9 p37 W
def p39 : Plan := cut time p38 p38
def p40 : Plan := cut d3 p39 W
def p41 : Plan := cut d3 p37 W
def p42 : Plan := cut d9 p41 W
def p43 : Plan := cut time p42 p42
def p44 : Plan := cut d2 p43 p40
def p45 : Plan := cut d6 p44 W
def p46 : Plan := cut d8 p45 W
def p48 : Plan := cut time p21 p38
def p49 : Plan := cut d3 p48 W
def p50 : Plan := cut d9 p16 W
def p51 : Plan := cut time p50 p42
def p52 : Plan := cut d2 p51 p49
def p53 : Plan := cut d6 p52 W
def p54 : Plan := cut d8 p53 W
def p58 : Plan := cut d3 W p1
def p59 : Plan := cut d0 W p58
def p60 : Plan := cut d0 W p16
def p61 : Plan := cut time p60 p59
def p62 : Plan := cut d2 W p1
def p63 : Plan := cut time p62 p62
def p64 : Plan := cut time p58 p58
def p65 : Plan := cut d9 p64 p63
def p69 : Plan := cut time p60 p60
def p74 : Plan := cut d1 W p16
def p75 : Plan := cut d9 p74 p1
def p78 : Plan := cut d6 p74 p1
def p79 : Plan := cut time p78 p78
def p80 : Plan := cut d7 W p79
def p82 : Plan := cut d6 p21 W
def p83 : Plan := cut d7 p21 p13
def p84 : Plan := cut d2 p83 p13
def p85 : Plan := cut d5 p84 p82
def p93 : Plan := cut time p1 p1
def p94 : Plan := cut d5 p93 W
def p95 : Plan := cut d6 p37 W
def p96 : Plan := cut time p95 p95
def p97 : Plan := cut time p37 p37
def p100 : Plan := cut time p41 p41
def p101 : Plan := cut d6 p100 W
def p102 : Plan := cut time p15 p15
def p103 : Plan := cut d4 p102 p101
def p104 : Plan := cut d2 p97 p100
def p105 : Plan := cut d5 p104 p103
def p107 : Plan := cut time p13 p13
def p108 : Plan := cut time W p37
def p113 : Plan := cut d8 p24 W
def p114 : Plan := cut d3 p113 W
def p115 : Plan := cut d5 p22 p13
def p116 : Plan := cut d3 p115 W
def p117 : Plan := cut d8 p116 W
def p120 : Plan := cut d8 p21 W
def p121 : Plan := cut d3 p120 W
def p123 : Plan := cut time W p21
def p124 : Plan := cut d6 p123 W
def p125 : Plan := cut time p21 p24
def p135 : Plan := cut d3 p23 W
def p136 : Plan := cut time p50 p50
def p137 : Plan := cut d6 p136 W
def p141 : Plan := cut d3 p22 W
def p142 : Plan := cut d2 p136 p141
def p143 : Plan := cut d6 p142 W
def p144 : Plan := cut d8 p143 W
def p146 : Plan := cut d3 p21 W
def p147 : Plan := cut d8 p146 W
def p148 : Plan := cut d6 p147 W
def p149 : Plan := cut d3 p124 W
def p155 : Plan := cut d0 (cut time (cut d4 p144 (cut d5 (cut d8 (cut d2 p23 p149) W) p148)) (cut d4 p144 (cut d5 (cut d8 (cut d2 p137 p135) W) (cut d6 (cut d8 (cut d3 (cut d9 p107 W) W) W) W)))) (cut time (cut d1 (cut d8 (cut d3 (cut d5 p125 p124) W) W) (cut d2 p117 p121)) (cut d1 p28 (cut d2 p117 p114)))
def p156 : Plan := cut d4 p58 p60
def p158 : Plan := cut d2 W p74
def p159 : Plan := cut time p62 p158
def p160 : Plan := cut d9 p64 p159
def p164 : Plan := cut d4 p16 p9
def p166 : Plan := cut time p16 p58
def p172 : Plan := cut d0 W p1
def p173 : Plan := cut time p172 p172
def p174 : Plan := cut time p74 p74
def p175 : Plan := cut d2 W p58
def p176 : Plan := cut time p175 p175
def p177 : Plan := cut d7 p176 p174
def p179 : Plan := cut time p9 p172
def p183 : Plan := cut d2 W p16
def p184 : Plan := cut time p183 p183
def p185 : Plan := cut d7 p184 p174
def p191 : Plan := cut time p1 p74
def p192 : Plan := cut d0 W p191
def p193 : Plan := cut d1 W p9
def p194 : Plan := cut time p193 p193
def p195 : Plan := cut d2 W p60
def p196 : Plan := cut time p195 p195
def p200 : Plan := cut d0 W p93
def p201 : Plan := cut d2 W p9
def p202 : Plan := cut time p201 p201
def p207 : Plan := cut d5 p37 p95
def p208 : Plan := cut d4 p37 p207
def p213 : Plan := cut d5 W p172
def p214 : Plan := cut d4 p1 p213
def p215 : Plan := cut time W p214
def p219 : Plan := cut time p16 p41
def p220 : Plan := cut d8 p50 W
def p221 : Plan := cut d6 p220 W
def p222 : Plan := cut d8 p17 W
def p223 : Plan := cut d5 p222 p221
def p224 : Plan := cut d4 p222 p223
def p225 : Plan := cut d6 p120 W
def p230 : Plan := cut d1 W p2
def p231 : Plan := cut d0 p13 p230
def p238 : Plan := cut d4 W W
def p239 : Plan := cut d6 p50 p238
def p241 : Plan := cut d0 p13 W
def p244 : Plan := cut d5 W W
def p246 : Plan := cut d9 W p244
def p247 : Plan := cut d8 p246 p244
def p248 : Plan := cut time W p247
def p249 : Plan := cut d2 p248 W
def p250 : Plan := cut d5 p249 p238
def p252 : Plan := cut d0 p244 W
def p254 : Plan := cut d9 p14 W
def p256 : Plan := cut d6 p108 W
def p262 : Plan := cut time W p38
def p263 : Plan := cut d6 p262 W
def p264 : Plan := cut d9 p95 W
def p265 : Plan := cut time W p264
def p266 : Plan := cut d5 p265 p263
def p267 : Plan := cut d3 p266 W
def p268 : Plan := cut d8 p267 W
def p276 : Plan := cut time W p95
def p286 : Plan := cut d3 p262 W
def p287 : Plan := cut time W p42
def p288 : Plan := cut d2 p287 p286
def p289 : Plan := cut d6 p288 W
def p290 : Plan := cut d8 p289 W
def p291 : Plan := cut d9 p290 W
def p301 : Plan := cut d4 (cut d8 (cut d6 (cut d3 (cut time p38 p291) W) W) W) (cut d5 (cut d8 (cut d6 (cut d3 (cut time p21 p291) W) W) W) (cut d6 (cut d8 (cut d9 (cut d3 (cut time p95 (cut d6 (cut d8 (cut d9 (cut d3 p276 W) W) W) W)) W) W) W) W))
def p304 : Plan := cut time W p59
def p305 : Plan := cut d2 W p304
def p306 : Plan := cut d1 W p305
def p313 : Plan := cut time W p175
def p314 : Plan := cut d0 W p313
def p320 : Plan := cut d3 W p62
def p321 : Plan := cut time W p320
def p322 : Plan := cut d0 W p321
def p326 : Plan := cut d3 W p2
def p331 : Plan := cut d5 (cut d1 W (cut d9 (cut d0 W (cut time p326 (cut d3 W (cut d2 W (cut d1 W p322))))) (cut d0 W (cut time p183 (cut d2 W (cut d3 W (cut d1 W p314))))))) (cut d0 p13 (cut d1 W (cut d2 W (cut time p60 (cut d0 W (cut d3 W p306))))))
def p332 : Plan := cut time W p158
def p333 : Plan := cut d0 W p332
def p334 : Plan := cut d3 W p333
def p335 : Plan := cut d1 W p334
def p336 : Plan := cut d2 W p335
def p337 : Plan := cut time p62 p336
def p338 : Plan := cut d3 W p230
def p339 : Plan := cut time W p338
def p340 : Plan := cut d0 W p339
def p341 : Plan := cut d2 W p340
def p342 : Plan := cut d1 W p341
def p343 : Plan := cut d3 W p342
def p349 : Plan := cut d0 W p230
def p350 : Plan := cut d9 p9 p9
def p351 : Plan := cut d1 W p350
def p355 : Plan := cut d0 W p74
def p356 : Plan := cut time W p355
def p357 : Plan := cut d2 W p356
def p358 : Plan := cut d3 W p357
def p362 : Plan := cut d3 W p9
def p363 : Plan := cut d1 W p362
def p364 : Plan := cut time W p363
def p366 : Plan := cut d7 p21 W
def p367 : Plan := cut d2 p366 W
def p368 : Plan := cut d3 W p367
def p369 : Plan := cut d1 W p368
def p370 : Plan := cut time W p369
def p372 : Plan := cut d4 W p13
def p373 : Plan := cut time W p372
def p376 : Plan := cut d4 W p9
def p377 : Plan := cut time W p376
def p386 : Plan := cut time W p230
def p387 : Plan := cut d0 W p386
def p388 : Plan := cut d3 W p387
def p395 : Plan := cut time W p74
def p399 : Plan := cut d6 W p9
def p405 : Plan := cut d5 (cut d9 (cut d0 W (cut time p1 (cut d1 W (cut d3 p399 (cut d2 p13 (cut d6 p364 (cut d0 W p395))))))) (cut d7 (cut d0 W p337) (cut d0 W (cut time p230 (cut d1 W (cut d2 W p388)))))) (cut d0 p239 (cut d2 p24 (cut d6 (cut time p1 (cut d1 W (cut d3 (cut d9 W (cut d2 W p377)) (cut d0 (cut d9 p373 W) (cut d9 p370 (cut d2 W p364)))))) (cut time p172 (cut d0 W (cut d1 W p358))))))
def p411 : Plan := cut time W p349
def p417 : Plan := cut time W p120
def p419 : Plan := cut d5 p21 W
def p426 : Plan := cut time W p9
def p433 : Plan := cut d5 (cut time p1 (cut d1 W (cut d2 (cut d7 (cut d9 p426 (cut d5 W p426)) (cut time W (cut d4 p16 p60))) (cut d0 (cut time W (cut d4 (cut d8 p21 p244) p419)) (cut d3 p417 p386))))) (cut time p172 (cut d0 W (cut d1 W (cut d2 W (cut d3 W p411)))))
def p438 : Plan := cut d0 p244 p16
def p440 : Plan := cut time W p41
def p441 : Plan := cut d5 p31 p148
def p442 : Plan := cut d4 p14 p441
def p443 : Plan := cut time W p442
def p448 : Plan := cut d9 W p2
def p455 : Plan := cut time W p16
def p456 : Plan := cut d6 p455 W
def p457 : Plan := cut d9 p456 W
def p458 : Plan := cut d8 p457 W
def p459 : Plan := cut d3 p458 W
def p461 : Plan := cut d9 p31 W
def p462 : Plan := cut time W p461
def p463 : Plan := cut d6 p462 W
def p464 : Plan := cut d9 p32 W
def p465 : Plan := cut time W p464
def p466 : Plan := cut d5 p465 p463
def p467 : Plan := cut d3 p466 W
def p468 : Plan := cut d8 p467 W
def p476 : Plan := cut time W p254
def p477 : Plan := cut d3 p476 W
def p478 : Plan := cut d9 p15 W
def p479 : Plan := cut time W p478
def p480 : Plan := cut d2 p479 p477
def p481 : Plan := cut d6 p480 W
def p482 : Plan := cut d8 p481 W
def p487 : Plan := cut d0 W p338
def p488 : Plan := cut time W p487
def p489 : Plan := cut d2 W p488
def p490 : Plan := cut d1 W p489
def p492 : Plan := cut d3 W p193
def p493 : Plan := cut d2 W p492
def p494 : Plan := cut time W p493
def p495 : Plan := cut d2 W p193
def p496 : Plan := cut d3 W p495
def p497 : Plan := cut time W p496
def p498 : Plan := cut d9 p497 p494
def p499 : Plan := cut d0 W p498
def p500 : Plan := cut d1 W p499
def p502 : Plan := cut d2 W p363
def p503 : Plan := cut time W p502
def p504 : Plan := cut d1 W p201
def p505 : Plan := cut d3 W p504
def p506 : Plan := cut time W p505
def p507 : Plan := cut d9 p506 p503
def p508 : Plan := cut d0 W p507
def p509 : Plan := cut d1 W p508
def p512 : Plan := cut d1 W p326
def p513 : Plan := cut d0 W p512
def p514 : Plan := cut time W p513
def p519 : Plan := cut d0 p95 p37
def p520 : Plan := cut time W p519
def p524 : Plan := cut d0 W p2
def p527 : Plan := cut time W p172
def p535 : Plan := cut time W p13
def p536 : Plan := cut d3 p535 W
def p537 : Plan := cut d9 p536 W
def p538 : Plan := cut d6 p537 p238
def p540 : Plan := cut d2 p13 W
def p541 : Plan := cut d9 p535 W
def p545 : Plan := cut time W p1
def p546 : Plan := cut d2 W p545
def p547 : Plan := cut d0 W p546
def p548 : Plan := cut d2 W p426
def p549 : Plan := cut d1 W p548
def p556 : Plan := cut time W p2
def p557 : Plan := cut d1 W p556
def p558 : Plan := cut d9 p455 p556
def p566 : Plan := cut d5 (cut d0 p13 (cut d7 (cut d9 (cut time W (cut d3 (cut d6 (cut d8 p558 p557) p172) (cut d1 p95 p540))) p503) (cut time W (cut d3 (cut d6 (cut d9 p1 p230) (cut d4 p549 p547)) (cut d1 (cut d4 (cut d8 p541 W) p82) p540))))) (cut d0 p538 (cut d2 p24 (cut d6 (cut time W (cut d3 (cut d9 p1 (cut d7 (cut d2 W p527) (cut d1 W (cut time W p524)))) (cut d1 (cut d7 (cut d9 p520 W) (cut d8 (cut time W (cut d0 p82 p21)) W)) (cut d0 p21 W)))) p514)))
def p568 : Plan := cut d1 W p183
def p569 : Plan := cut d0 W p568
def p570 : Plan := cut time W p569
def p571 : Plan := cut d4 W p244
def p574 : Plan := cut d0 p419 p21
def p575 : Plan := cut time W p574
def p576 : Plan := cut d7 p575 W
def p585 : Plan := cut d2 p123 W
def p595 : Plan := cut time W p225
def p596 : Plan := cut d9 p595 W
def p597 : Plan := cut d3 p596 W
def p598 : Plan := cut d8 p597 W
def p599 : Plan := cut d6 p598 W
def p600 : Plan := cut d8 p82 W
def p609 : Plan := cut d6 p479 W
def p614 : Plan := cut d0 (cut time W (cut d5 (cut d8 (cut d2 p609 (cut d3 (cut d6 p476 W) W)) W) (cut d4 (cut d8 (cut d6 (cut d3 (cut d9 (cut time W p600) W) W) W) W) p599))) (cut time W (cut d2 p268 (cut d1 (cut d8 (cut d3 (cut d9 p256 W) W) W) p459)))
def p627 : Plan := cut d3 W p201
def p628 : Plan := cut d1 W p627
def p629 : Plan := cut time W p628
def p630 : Plan := cut d0 W p629
def p633 : Plan := cut time W p568
def p634 : Plan := cut d0 W p633
def p641 : Plan := cut d7 p2 W
def p647 : Plan := cut d4 p21 p82
def p655 : Plan := cut d2 W p59
def p659 : Plan := cut d0 W p557
def p666 : Plan := cut d5 (cut d7 (cut d9 (cut time W (cut d3 (cut d8 (cut d0 W p558) p659) (cut d0 p95 (cut d2 p37 p1)))) (cut time W p655)) (cut time W (cut d1 W (cut d3 (cut d9 (cut d8 p9 W) (cut d4 p2 p524)) (cut d0 p647 p2))))) (cut d0 p373 (cut time W (cut d1 W (cut d3 (cut d8 p2 p641) (cut d2 (cut d7 p541 W) W)))))
def p668 : Plan := cut d1 p37 p16
def p707 : Plan := cut d2 p37 p16
def p708 : Plan := cut d1 p31 p707
def p720 : Plan := cut d7 p24 W
def p721 : Plan := cut d2 p720 W
def p723 : Plan := cut d7 p201 W
def p729 : Plan := cut d2 (cut d8 (cut d5 (cut d3 (cut time W (cut d9 p95 p723)) (cut time W p721)) (cut d6 p477 W)) W) (cut d3 (cut d8 (cut d6 (cut d9 (cut time W (cut d3 (cut d8 W p426) (cut d0 p535 W))) W) p426) p527) (cut d0 p443 (cut time W p708)))
def p732 : Plan := cut d6 p461 W
def p733 : Plan := cut d9 p222 W
def p734 : Plan := cut d4 p733 p732
def p735 : Plan := cut time W p734
def p736 : Plan := cut d3 p735 W
def p737 : Plan := cut d8 p535 W
def p738 : Plan := cut d9 p737 W
def p739 : Plan := cut d3 p738 W
def p740 : Plan := cut d6 p739 W
def p743 : Plan := cut d8 p124 W
def p744 : Plan := cut d3 p743 W
def p745 : Plan := cut d9 p744 W
def p746 : Plan := cut time W p745
def p753 : Plan := cut d1 W p426
def p759 : Plan := cut d0 W p556
def p760 : Plan := cut d3 W p759
def p761 : Plan := cut d1 W p760
def p762 : Plan := cut d2 W p761
def p765 : Plan := cut d0 W p175
def p766 : Plan := cut d2 W p362
def p767 : Plan := cut d1 W p766
def p768 : Plan := cut d4 p767 p765
def p769 : Plan := cut d1 W p455
def p770 : Plan := cut d2 W p769
def p771 : Plan := cut d0 W p770
def p772 : Plan := cut d3 W p771
def p779 : Plan := cut d3 W p546
def p780 : Plan := cut d0 W p779
def p781 : Plan := cut d1 W p780
def p782 : Plan := cut time W p781
def p786 : Plan := cut d1 W p759
def p787 : Plan := cut d3 W p786
def p788 : Plan := cut d2 W p787
def p789 : Plan := cut time W p788
def p792 : Plan := cut d3 W p545
def p793 : Plan := cut d2 W p792
def p794 : Plan := cut d0 W p793
def p795 : Plan := cut d1 W p794
def p801 : Plan := cut d0 W p506
def p802 : Plan := cut d3 W p557
def p803 : Plan := cut d0 W p802
def p804 : Plan := cut d2 W p803
def p805 : Plan := cut time W p804
def p807 : Plan := cut d1 W p524
def p808 : Plan := cut d3 W p807
def p809 : Plan := cut time W p808
def p813 : Plan := cut time W p334
def p816 : Plan := cut d8 (cut d6 (cut d9 p813 (cut time W (cut d5 (cut d9 p809 (cut d7 p805 p782)) p801))) (cut time W (cut d0 p244 (cut d9 (cut d3 W (cut time W p795)) (cut d7 (cut d5 p789 (cut time W (cut d0 W (cut d3 W p549)))) p782))))) (cut time W (cut d0 W (cut d1 W (cut d9 (cut time W (cut d8 p772 p768)) (cut d5 (cut time W p762) (cut time W (cut d4 p628 (cut d0 W (cut d3 W (cut d2 W p753))))))))))
def p819 : Plan := cut d6 (cut time W (cut d3 p816 (cut d0 (cut time W (cut d6 (cut d8 (cut d2 (cut d5 p746 (cut time W (cut d4 p459 p740))) p736) W) p571)) (cut time W (cut d1 p468 p729))))) (cut time W (cut d0 p250 (cut d3 (cut d5 p417 W) (cut d5 p386 p411))))
def p821 : Plan := cut d8 (cut d9 p819 (cut time W (cut d5 (cut d9 (cut d6 p364 (cut d0 W (cut time W p512))) (cut d7 p333 p634)) (cut d0 p538 (cut d9 (cut d6 p370 p411) p357))))) (cut time W (cut d4 (cut d1 W (cut d0 W (cut d9 p339 p332))) (cut d5 (cut d1 W (cut d9 p322 p314)) (cut d0 p95 p306))))
def p823 : Plan := cut d7 W W
def p826 : Plan := cut d4 p823 W
def p831 : Plan := cut time W p50
def p836 : Plan := cut d6 p440 W
def p837 : Plan := cut d9 p836 W
def p842 : Plan := cut d2 W p455
def p843 : Plan := cut d0 p238 p842
def p845 : Plan := cut d8 p426 W
def p846 : Plan := cut d2 W p845
def p852 : Plan := cut d0 W p455
def p853 : Plan := cut d6 p455 p852
def p854 : Plan := cut d8 p853 p9
def p855 : Plan := cut time W p58
def p856 : Plan := cut d0 W p855
def p857 : Plan := cut time W p362
def p858 : Plan := cut d6 p857 p856
def p859 : Plan := cut d2 W p858
def p860 : Plan := cut d7 p859 p854
def p861 : Plan := cut d5 p556 p759
def p862 : Plan := cut d7 p861 p9
def p863 : Plan := cut d6 p37 p862
def p864 : Plan := cut d9 p863 p860
def p865 : Plan := cut time W p864
def p867 : Plan := cut d3 (cut d5 p865 (cut d6 (cut time W (cut d9 (cut d8 (cut d6 W p426) W) p846)) (cut time W p843))) (cut d5 (cut time W (cut d2 (cut d7 p837 (cut d6 p769 p238)) (cut d0 (cut d6 (cut d7 p831 W) p238) p58))) (cut time W (cut d0 (cut d6 (cut d3 p541 W) p826) (cut d2 (cut d6 p21 p823) p33))))
def p870 : Plan := cut d4 W p524
def p871 : Plan := cut time W p870
def p872 : Plan := cut d6 p462 p871
def p873 : Plan := cut d9 p32 p2
def p874 : Plan := cut time W p873
def p878 : Plan := cut d1 (cut d8 (cut d3 (cut d5 p874 p872) W) W) (cut d2 (cut d8 p867 W) (cut d3 p821 (cut d0 (cut time W (cut d4 (cut d8 (cut d6 p286 W) W) (cut d5 (cut d8 (cut d3 p263 W) W) p599))) (cut time W (cut d3 (cut d8 (cut d6 (cut d2 p262 (cut time W p668)) W) W) W)))))
def p880 : Plan := cut time W p148
def p885 : Plan := cut d8 p33 W
def p886 : Plan := cut d9 p885 W
def p887 : Plan := cut time W p886
def p893 : Plan := cut time W p733
def p894 : Plan := cut d3 p893 W
def p905 : Plan := cut d2 W p514
def p906 : Plan := cut d3 W p905
def p916 : Plan := cut d3 W p524
def p917 : Plan := cut d1 W p916
def p918 : Plan := cut time W p917
def p924 : Plan := cut d3 W p349
def p925 : Plan := cut time W p924
def p933 : Plan := cut d6 (cut d9 (cut time W (cut d3 W p340)) (cut time W (cut d5 (cut d7 (cut d9 p925 (cut time W (cut d2 W (cut d0 W (cut d1 W (cut d3 W p556)))))) p918) p630))) (cut time W (cut d5 (cut d9 (cut d3 W (cut d0 W (cut time W p767))) (cut d0 W (cut d7 p494 p629))) (cut d0 W p906)))
def p935 : Plan := cut d3 (cut d8 p933 (cut time W (cut d4 p509 (cut d5 p500 (cut d0 W p490))))) (cut d0 (cut time W (cut d4 (cut d8 (cut d6 (cut d2 p746 p894) W) W) (cut d5 (cut d8 (cut d2 p609 (cut d3 (cut d6 p887 W) W)) W) (cut d6 (cut d8 (cut d3 (cut d9 p880 W) W) W) W)))) (cut time W p878))
def p939 : Plan := cut d8 (cut d6 (cut d9 (cut time W p935) (cut time W p666)) (cut time W (cut d5 (cut d9 (cut d3 W p634) (cut d7 (cut d0 W p494) p630)) (cut d0 p238 p358)))) (cut time W (cut d5 (cut d1 W (cut d9 p340 (cut d0 W p503))) (cut d0 (cut d4 W p95) (cut d1 W (cut d2 W (cut time W (cut d4 p492 p487)))))))
def p941 : Plan := cut time W p244
def p957 : Plan := cut d1 (cut d8 (cut d3 (cut d6 (cut d9 (cut time W (cut d8 (cut d3 (cut d6 p21 p941) (cut time W (cut d0 p244 p823))) p576)) (cut time W (cut d7 W (cut d8 (cut d5 p123 p520) W)))) p941) W) (cut d7 p941 W)) (cut d3 p939 p614)
def p958 : Plan := cut d3 p123 W
def p959 : Plan := cut d9 p455 W
def p974 : Plan := cut d6 p831 W
def p984 : Plan := cut d8 p455 W
def p997 : Plan := cut d3 (cut time W (cut d9 (cut d6 (cut d8 W p769) p193) (cut d7 (cut d2 W (cut d0 W p769)) p807))) (cut time W (cut d2 (cut d7 (cut d9 (cut d6 p984 W) W) (cut d1 (cut d8 (cut d6 p959 W) W) (cut d6 (cut d9 p440 W) W))) (cut d1 (cut d7 p263 (cut d8 p974 W)) (cut d0 p974 p958))))
def p1000 : Plan := cut d2 (cut d8 (cut d5 p997 (cut d6 (cut d3 (cut time W (cut d9 (cut d8 (cut d6 p16 p527) p753) p549)) (cut time W (cut d1 (cut d8 (cut d0 p541 p959) W) (cut d0 (cut d4 (cut d9 p108 W) p541) (cut d2 p959 p958))))) p426)) p1) p957
def p1010 : Plan := cut d0 W p320
def p1014 : Plan := cut d0 W p62
def p1015 : Plan := cut d3 W p1014
def p1022 : Plan := cut d0 W p326
def p1023 : Plan := cut d1 W p1022
def p1024 : Plan := cut time W p1023
def p1027 : Plan := cut d0 W p183
def p1028 : Plan := cut d1 W p1027
def p1029 : Plan := cut time W p1028
def p1030 : Plan := cut d3 W p1029
def p1040 : Plan := cut d8 (cut d6 (cut d9 p813 (cut time W (cut d5 (cut d9 p809 (cut d7 p805 p1024)) p801))) (cut time W (cut d0 p244 (cut d9 p1030 (cut d7 (cut d5 p789 p488) p1024))))) (cut time W (cut d0 W (cut d1 W (cut d9 (cut time W (cut d8 p1015 p768)) (cut d5 p503 (cut time W (cut d4 p628 p1010)))))))
def p1043 : Plan := cut d6 (cut time W (cut d3 p1040 (cut d0 (cut time W (cut d6 (cut d8 (cut d2 (cut d5 p479 (cut time W (cut d4 p114 p740))) p736) W) p244)) (cut time W p1000)))) (cut time W (cut d0 (cut d5 p585 p238) (cut d3 (cut d5 p123 W) (cut d5 (cut time W (cut d2 (cut d1 W (cut d9 p426 W)) (cut d1 p576 (cut d0 (cut time W p571) W)))) p570))))
def p1046 : Plan := cut d3 (cut d8 (cut d9 p1043 (cut time W p566)) (cut time W (cut d4 p509 (cut d5 p500 (cut d0 p95 p490))))) (cut d0 (cut time W (cut d4 p482 (cut d5 p482 (cut d6 (cut d8 (cut d9 (cut d3 (cut time W p221) W) W) W) W)))) (cut time W (cut d1 p468 (cut d2 p268 p459))))
def p1052 : Plan := cut d2 p82 p16
def p1056 : Plan := cut d6 W p238
def p1087 : Plan := cut d3 (cut d6 (cut time W (cut d9 p31 p846)) (cut time W (cut d0 p826 p842))) (cut time W (cut d0 (cut d6 (cut d3 (cut d7 (cut d9 p276 W) p535) W) p826) (cut d2 (cut d6 (cut d7 p959 (cut time W (cut d1 p21 p16))) p823) (cut d1 p13 p33))))
def p1092 : Plan := cut d6 p857 p852
def p1093 : Plan := cut d2 W p1092
def p1094 : Plan := cut d7 p1093 p854
def p1095 : Plan := cut d0 p82 p16
def p1099 : Plan := cut d7 p123 W
def p1106 : Plan := cut time W p146
def p1107 : Plan := cut d6 p1106 W
def p1115 : Plan := cut d8 (cut d3 p865 (cut time W (cut d2 (cut d7 p837 (cut d4 (cut d1 (cut time W p83) p1106) p1107)) (cut d0 (cut d4 (cut d7 p831 (cut time W (cut d1 p13 p16))) p974) (cut d1 p1099 p958))))) (cut d7 (cut time W (cut d2 p24 p1095)) W)
def p1120 : Plan := cut d3 (cut d5 (cut time W (cut d9 (cut d6 p1115 W) p1094)) (cut d6 (cut time W (cut d9 (cut d8 p1087 (cut d7 (cut time W (cut d0 p82 W)) W)) p2)) (cut time W (cut d0 p238 (cut d2 W (cut time W (cut d8 p362 W))))))) (cut d5 (cut time W (cut d2 (cut d7 p457 p13) (cut d0 p1056 p16))) (cut time W (cut d0 (cut d6 p146 p238) p1052)))
def p1122 : Plan := cut d2 (cut d8 p1120 W) (cut d3 (cut d8 (cut d9 (cut d6 (cut time W p1046) (cut time W (cut d0 p250 (cut d3 p244 W)))) (cut time W (cut d5 W (cut d0 p239 p448)))) (cut time W (cut d4 p193 (cut d5 p351 p231)))) (cut d0 p443 p440))
def p1140 : Plan := cut time W (cut d1 (cut d8 (cut d3 (cut d5 (cut time W (cut d9 (cut d6 (cut d8 (cut d3 p874 p585) W) W) p2)) (cut d6 (cut time W (cut d9 (cut d8 (cut d3 p872 (cut d2 (cut time W (cut d4 W p82)) W)) W) W)) W)) W) W) p1122)
def p1157 : Plan := cut d8 p609 W
def p1158 : Plan := cut d3 p1157 W
def p1159 : Plan := cut d9 p1158 W
def p1160 : Plan := cut time W p1159
def p1164 : Plan := cut d5 (cut d8 (cut d2 (cut d6 p1160 W) (cut d3 (cut d6 (cut time W (cut d9 (cut d8 (cut d6 (cut d3 p887 W) W) W) W)) W) W)) W) (cut d6 (cut d8 (cut d3 (cut d9 (cut time W (cut d6 (cut d8 (cut d9 (cut d3 p880 W) W) W) W)) W) W) W) W)
def p1187 : Plan := cut d2 W p172
def p1195 : Plan := cut d4 (cut d8 (cut d3 W (cut d2 W (cut d0 W (cut d1 W (cut time W (cut d3 W p1187)))))) (cut d1 W (cut d2 W (cut d0 W (cut d3 W (cut time W (cut d1 W p195))))))) (cut d0 W (cut d3 W (cut d2 W (cut d1 W (cut time W p1010)))))
def p1197 : Plan := cut d1 W p60
def p1198 : Plan := cut d2 W p1197
def p1216 : Plan := cut d5 (cut d9 (cut time W (cut d8 (cut d3 W (cut d2 W (cut d0 W (cut d1 W (cut time W p1015))))) (cut d1 W (cut d2 W (cut d0 W p1030))))) (cut time W (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut time W p1198))))))) (cut time W p1195)
def p1218 : Plan := cut d5 W p13
def p1246 : Plan := cut d9 (cut d3 W (cut time W (cut d0 W (cut d1 W (cut d2 W (cut d3 W p570)))))) (cut d5 (cut d7 (cut time W (cut d2 W (cut d3 W (cut d1 W (cut d0 W (cut time W (cut d2 W (cut d3 W p659)))))))) (cut time W (cut d1 W (cut d3 W (cut d2 W (cut d0 W p918)))))) (cut time W (cut d0 W (cut d1 W p906))))
def p1259 : Plan := cut d2 W p355
def p1273 : Plan := cut d5 (cut d7 (cut d9 (cut time W (cut d3 W (cut d0 W (cut d2 W (cut d1 W p925))))) (cut time W (cut d2 W (cut d0 W (cut d3 W (cut d1 W (cut time W p1259))))))) (cut time W (cut d1 W (cut d3 W (cut d0 W (cut d2 W p918)))))) (cut d0 W (cut time W (cut d1 W (cut d3 W (cut d2 W p630)))))
def p1282 : Plan := cut d3 (cut d8 (cut d6 (cut d9 (cut time W (cut d3 W (cut d0 W (cut time W p343)))) (cut time W p1273)) (cut time W (cut d0 p244 p1246))) (cut time W (cut d0 (cut d4 W p1218) (cut d1 W p1216)))) (cut d0 (cut time W (cut d4 (cut d8 (cut d6 (cut d2 p1160 (cut d3 (cut time W (cut d9 (cut d8 (cut d6 p894 W) W) W)) W)) W) W) p1164)) p1140)
def p1283 : Plan := cut d0 p238 W
def p1289 : Plan := cut d5 p123 p13
def p1290 : Plan := cut d3 p1289 W
def p1291 : Plan := cut d8 p1290 W
def p1294 : Plan := cut d4 p16 p13
def p1302 : Plan := cut d4 p1 p9
def p1315 : Plan := cut d3 (cut d8 (cut d9 (cut d6 p857 (cut time W p60)) p426) (cut time W (cut d0 W (cut d1 W (cut d9 (cut time W (cut d8 p16 p1302)) (cut d5 p556 (cut time W p1302))))))) (cut d0 (cut time W (cut d6 (cut d8 (cut d2 (cut d5 p123 (cut time W p1294)) p16) W) W)) (cut time p1 (cut d1 p1291 (cut d2 (cut d8 (cut d5 p16 (cut d6 p16 (cut time W p1283))) W) p1282))))
def p1319 : Plan := cut d8 (cut d9 (cut d6 (cut time p16 p1315) (cut time p438 (cut d0 (cut d5 (cut d2 p417 W) p238) (cut d3 p244 p433)))) (cut time (cut d5 (cut d9 p9 (cut d7 p9 p9)) (cut d0 p13 p2)) p405)) (cut time (cut d4 p193 (cut d5 p351 p349)) (cut d4 (cut d1 W (cut d0 W (cut d9 (cut time p58 p343) p337))) p331))
def p1323 : Plan := cut time (cut d3 (cut d8 W p215) W) (cut d3 p1319 (cut d0 (cut time p224 p301) (cut time p41 (cut d3 (cut d8 (cut d6 (cut d2 (cut time p21 (cut d9 p268 W)) (cut time W (cut d1 (cut d8 (cut d9 (cut d3 p256 W) W) W) (cut d3 p254 W)))) W) p1) W))))
def p1327 : Plan := cut d3 (cut d8 (cut d9 (cut d6 p1323 (cut time p252 (cut d0 p250 (cut d3 p244 p244)))) (cut time W (cut d5 p241 (cut d0 p239 (cut d2 p24 p13))))) (cut time (cut d4 p1 (cut d5 p1 p172)) (cut d4 p193 (cut d5 p193 p231)))) (cut d0 (cut time (cut d4 p14 (cut d5 p37 p225)) p224) p219)
def p1353 : Plan := cut time p16 p362
def p1354 : Plan := cut d2 W p1353
def p1370 : Plan := cut d6 (cut time p461 (cut d9 (cut d8 (cut d3 (cut d6 (cut time W p448) (cut time p9 p843)) (cut time W (cut d0 (cut d6 p146 p826) p1052))) W) (cut d7 p548 (cut d8 p426 p377)))) (cut time p9 (cut d0 p238 (cut d7 p1354 (cut time p31 (cut d8 p362 p9)))))
def p1378 : Plan := cut time (cut d9 (cut d8 (cut d3 (cut d6 p48 p426) W) W) W) (cut d9 (cut d8 (cut d3 p1370 (cut time (cut d0 (cut d6 (cut d7 p50 W) W) W) (cut d0 (cut d6 (cut d7 p537 p536) p238) (cut d2 (cut d7 p457 (cut d6 p395 W)) p13)))) W) W)
def p1382 : Plan := cut time p16 p16
def p1383 : Plan := cut d6 p1382 W
def p1384 : Plan := cut d9 p1383 W
def p1388 : Plan := cut d0 p13 p16
def p1389 : Plan := cut d2 p24 p1388
def p1390 : Plan := cut d2 p21 W
def p1393 : Plan := cut d7 p22 W
def p1395 : Plan := cut time p21 p50
def p1396 : Plan := cut d6 p1395 W
def p1400 : Plan := cut time p16 p146
def p1404 : Plan := cut d6 p219 W
def p1405 : Plan := cut d9 p1404 W
def p1410 : Plan := cut d0 W p166
def p1414 : Plan := cut d5 W p9
def p1416 : Plan := cut d9 p17 W
def p1417 : Plan := cut d2 p1416 p1095
def p1431 : Plan := cut d9 (cut d6 (cut d8 (cut d3 (cut time p21 (cut d9 p13 p1094)) (cut time W (cut d2 (cut d7 (cut d9 p1107 W) p1056) (cut d0 (cut d6 p1099 p238) p58)))) (cut d7 (cut time W p1417) W)) (cut d7 p1414 W)) (cut d7 (cut d2 W (cut d6 p1353 p1410)) (cut d8 p853 p376))
def p1437 : Plan := cut d8 (cut d3 (cut time (cut d9 p32 (cut d7 (cut d2 W p399) W)) p1431) (cut time p721 (cut d2 (cut d7 p1405 (cut d4 (cut d1 W p1400) (cut d6 p1400 W))) (cut d0 (cut d4 (cut d7 p1395 p395) p1396) (cut d1 p1393 p958))))) (cut d7 (cut time p1390 p1389) W)
def p1440 : Plan := cut time p24 p264
def p1447 : Plan := cut d5 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p1440 W) W) W) W) (cut d9 (cut d6 p1437 W) p723)) (cut time W (cut d2 (cut d7 p1384 (cut d4 W p456)) W))) (cut d3 (cut d6 p1378 (cut time p9 (cut d0 W p641))) (cut time p241 (cut d0 (cut d6 (cut d7 p50 p16) W) p721)))
def p1459 : Plan := cut time p38 p461
def p1460 : Plan := cut d6 p1459 W
def p1461 : Plan := cut d3 p1460 W
def p1472 : Plan := cut d8 p958 W
def p1473 : Plan := cut d6 p1472 W
def p1474 : Plan := cut d9 p1473 W
def p1480 : Plan := cut time p264 p464
def p1481 : Plan := cut d3 p1480 W
def p1486 : Plan := cut d5 (cut time (cut d9 (cut d6 (cut d8 p1481 W) W) W) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p1474 (cut d9 (cut d6 (cut d8 (cut d3 (cut time p24 (cut d9 p95 p2)) W) W) W) p2)) W) W) W) p2)) (cut d6 (cut time (cut d9 (cut d8 p1461 W) W) (cut d9 (cut d8 (cut d3 (cut d6 (cut time p886 (cut d9 (cut d8 (cut d3 (cut d6 p48 p377) W) W) W)) W) W) W) W)) W)
def p1489 : Plan := cut d1 (cut d8 (cut d3 p1486 W) W) (cut d2 (cut d8 p1447 W) (cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 p457 p215) W) p1327) (cut time W (cut d0 (cut d5 p2 W) W))) W) p215) (cut d0 (cut time (cut d4 p37 (cut d5 W p95)) p208) W)))
def p1490 : Plan := cut time p121 p114
def p1491 : Plan := cut d6 p1490 W
def p1492 : Plan := cut d9 p1491 W
def p1493 : Plan := cut d8 p1492 W
def p1494 : Plan := cut d3 p1493 W
def p1495 : Plan := cut d8 p149 W
def p1496 : Plan := cut d9 p1495 W
def p1500 : Plan := cut d8 p141 W
def p1501 : Plan := cut d6 p1500 W
def p1502 : Plan := cut d9 p1501 W
def p1508 : Plan := cut d8 p135 W
def p1509 : Plan := cut d9 p1508 W
def p1512 : Plan := cut d3 p25 W
def p1513 : Plan := cut d8 p1512 W
def p1514 : Plan := cut d6 p1513 W
def p1521 : Plan := cut time (cut d1 (cut d8 (cut d3 (cut d5 (cut time p1502 (cut d9 p1514 W)) (cut d6 (cut time p886 p1509) W)) W) W) (cut d2 (cut d8 (cut d5 (cut d3 (cut time p1474 p1502) W) (cut d3 (cut d6 (cut time p886 p1496) p426) W)) W) p1494)) p1489
def p1522 : Plan := cut d6 p38 W
def p1541 : Plan := cut d6 p958 W
def p1542 : Plan := cut d8 p1541 W
def p1543 : Plan := cut d9 p1542 W
def p1549 : Plan := cut d4 (cut d9 (cut d8 (cut d6 (cut d3 (cut time p1543 (cut d9 (cut d8 (cut d6 (cut d3 (cut time p21 p254) W) W) W) W)) W) W) W) W) (cut d6 (cut d9 (cut d8 (cut d3 (cut time (cut d6 (cut d9 (cut d8 p536 W) W) W) (cut d6 (cut d9 (cut d8 (cut d3 (cut time p82 p1522) W) W) W) W)) W) W) W) W)
def p1555 : Plan := cut time p254 p254
def p1556 : Plan := cut d3 p1555 W
def p1557 : Plan := cut d6 p1556 W
def p1563 : Plan := cut d3 p38 W
def p1564 : Plan := cut d6 p1563 W
def p1565 : Plan := cut d6 p146 W
def p1571 : Plan := cut time p13 p17
def p1572 : Plan := cut d8 p1571 W
def p1573 : Plan := cut d9 p1572 W
def p1574 : Plan := cut d3 p1573 W
def p1575 : Plan := cut d6 p1574 W
def p1581 : Plan := cut time p41 p121
def p1582 : Plan := cut d6 p1581 W
def p1583 : Plan := cut d9 p1582 W
def p1584 : Plan := cut d8 p1583 W
def p1585 : Plan := cut d3 p1584 W
def p1598 : Plan := cut time (cut d4 p1494 (cut d6 (cut d3 (cut d9 (cut d8 (cut time p1564 p1564) W) W) W) W)) (cut d4 (cut d3 (cut d8 (cut d9 (cut d6 (cut time p459 p1585) W) W) W) W) (cut d6 (cut d3 (cut d9 (cut d8 (cut time p1575 (cut d6 (cut d3 (cut d9 (cut d8 (cut time p1565 p1564) W) W) W) W)) W) W) W) W))
def p1604 : Plan := cut d8 p1396 W
def p1605 : Plan := cut d3 p1604 W
def p1606 : Plan := cut d9 p1605 W
def p1612 : Plan := cut time p478 p478
def p1613 : Plan := cut d6 p1612 W
def p1619 : Plan := cut d2 (cut d5 (cut time (cut d9 (cut d3 (cut d8 p1613 W) W) W) (cut d9 (cut d3 (cut d8 (cut d6 (cut time p1606 (cut d9 (cut d3 (cut d8 (cut d6 (cut time p50 p478) W) W) W) W)) W) W) W) W)) p1598) (cut d3 (cut time (cut d4 (cut d9 (cut d8 p1557 W) W) (cut d6 (cut d9 (cut d8 (cut d3 (cut time p1522 p732) W) W) W) W)) p1549) W)
def p1627 : Plan := cut d6 p49 W
def p1631 : Plan := cut d3 p107 W
def p1654 : Plan := cut d2 (cut d5 (cut time p1606 (cut d9 (cut d3 (cut d8 (cut d6 p51 W) W) W) W)) (cut time (cut d4 (cut d3 (cut d8 p1405 W) W) p1575) (cut d4 p1585 (cut d6 (cut d3 (cut d9 (cut d8 (cut time p17 p1565) W) W) W) W)))) (cut d3 (cut time (cut d4 p1543 (cut d6 (cut d9 (cut d8 p1631 W) W) W)) (cut d4 (cut d9 (cut d8 p1627 W) W) (cut d6 (cut d9 (cut d8 (cut d3 (cut time p82 p82) W) W) W) W))) W)
def p1672 : Plan := cut time p58 p338
def p1673 : Plan := cut d0 W p1672
def p1674 : Plan := cut d2 W p1673
def p1675 : Plan := cut d1 W p1674
def p1677 : Plan := cut d2 W p852
def p1678 : Plan := cut d1 W p1677
def p1679 : Plan := cut d3 W p1678
def p1684 : Plan := cut d4 (cut d1 W (cut d2 W (cut d0 W (cut time p1679 (cut d3 W p1675))))) (cut d0 W (cut d2 W (cut d1 W (cut time (cut d3 W (cut d0 W (cut d2 W (cut d1 W p10)))) (cut d3 W (cut d0 W (cut d2 W (cut d1 W (cut time p60 p1010)))))))))
def p1686 : Plan := cut time p916 p1015
def p1690 : Plan := cut time p338 p505
def p1691 : Plan := cut d0 W p1690
def p1716 : Plan := cut time (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut time p1198 p1198))))) (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut time (cut d2 W (cut d1 W (cut d0 W (cut d3 W p11)))) (cut d2 W (cut d1 W (cut d0 W (cut d3 W (cut time p62 p1198))))))))))
def p1717 : Plan := cut time p58 p492
def p1718 : Plan := cut d2 W p1717
def p1719 : Plan := cut d0 W p1718
def p1720 : Plan := cut d1 W p1719
def p1721 : Plan := cut d3 W p1720
def p1722 : Plan := cut d0 W p842
def p1723 : Plan := cut d1 W p1722
def p1724 : Plan := cut d3 W p1723
def p1730 : Plan := cut time p492 p808
def p1737 : Plan := cut d5 (cut d9 (cut time (cut d3 W (cut d1 W (cut d2 W (cut d0 W p1730)))) (cut d3 W (cut d1 W (cut d2 W (cut d0 W (cut time p1724 p1721)))))) p1716) (cut time (cut d3 W (cut d4 (cut d1 W (cut d2 W p1691)) (cut d0 W (cut d2 W (cut d1 W p1686))))) (cut d3 W p1684))
def p1746 : Plan := cut d1 W p1353
def p1747 : Plan := cut d2 W p1746
def p1748 : Plan := cut d0 W p1747
def p1749 : Plan := cut d0 W p1382
def p1750 : Plan := cut d2 W p1749
def p1760 : Plan := cut time p2 p62
def p1774 : Plan := cut d9 (cut time (cut d3 W (cut d1 W (cut d2 W p1410))) (cut d3 W (cut d1 W (cut d2 W (cut d0 W p1717))))) (cut time (cut d2 W (cut d1 W (cut d3 W (cut d0 W p1760)))) (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut time p62 p495))))))
def p1779 : Plan := cut time p355 p513
def p1793 : Plan := cut time p1023 p1023
def p1813 : Plan := cut time p917 p917
def p1818 : Plan := cut time (cut d1 W (cut d3 W (cut d2 W (cut d0 W p1813)))) (cut d1 W (cut d3 W (cut d2 W (cut d0 W (cut time (cut d1 W (cut d3 W (cut d0 W (cut d2 W p191)))) (cut d1 W (cut d3 W (cut d0 W (cut d2 W (cut time p74 p917))))))))))
def p1819 : Plan := cut d3 W p172
def p1820 : Plan := cut d2 W p1819
def p1826 : Plan := cut time p2 p183
def p1841 : Plan := cut time (cut d2 W (cut d3 W (cut d1 W (cut d0 W (cut time p1820 p1820))))) (cut d2 W (cut d3 W (cut d1 W (cut d0 W (cut time (cut d2 W (cut d3 W (cut d0 W (cut d1 W p1826)))) (cut d2 W (cut d3 W (cut d0 W (cut d1 W (cut time p766 p1820))))))))))
def p1843 : Plan := cut d5 (cut d7 p1841 p1818) (cut time (cut d1 W (cut d0 W (cut d3 W (cut d2 W p1793)))) (cut d1 W (cut d0 W (cut d3 W (cut d2 W (cut time (cut d1 W (cut d0 W (cut d3 W (cut d2 W p179)))) (cut d1 W (cut d0 W (cut d3 W (cut d2 W p1779))))))))))
def p1863 : Plan := cut time (cut d1 W (cut d0 W (cut d2 W (cut d3 W (cut time p807 p1028))))) (cut d1 W (cut d0 W (cut d2 W (cut d3 W (cut time (cut d1 W (cut d0 W (cut d2 W (cut d3 W p426)))) (cut d1 W (cut d0 W (cut d2 W (cut d3 W (cut time p172 p349))))))))))
def p1867 : Plan := cut time p193 p1197
def p1872 : Plan := cut d2 W p194
def p1873 : Plan := cut d3 W p1872
def p1874 : Plan := cut d0 W p1873
def p1875 : Plan := cut d1 W p1874
def p1877 : Plan := cut time p74 p363
def p1886 : Plan := cut time p766 p766
def p1887 : Plan := cut d0 W p1886
def p1888 : Plan := cut d1 W p1887
def p1889 : Plan := cut d3 W p1888
def p1890 : Plan := cut d2 W p1889
def p1891 : Plan := cut d0 W p184
def p1892 : Plan := cut d1 W p1891
def p1893 : Plan := cut d3 W p1892
def p1894 : Plan := cut d2 W p1893
def p1898 : Plan := cut d3 W p194
def p1902 : Plan := cut time p1 p193
def p1903 : Plan := cut d3 W p1902
def p1909 : Plan := cut d9 (cut d3 W (cut time (cut d1 W (cut d0 W (cut d2 W p1903))) (cut d1 W (cut d0 W (cut d2 W p1898))))) (cut d5 (cut d7 (cut time p1894 p1890) (cut time (cut d1 W (cut d3 W (cut d2 W p192))) (cut d1 W (cut d3 W (cut d2 W (cut d0 W p1877)))))) (cut time p1875 (cut d1 W (cut d0 W (cut d3 W (cut d2 W p1867))))))
def p1922 : Plan := cut time p338 p338
def p1923 : Plan := cut d0 W p1922
def p1950 : Plan := cut time p2 p201
def p1965 : Plan := cut time (cut d2 W (cut d0 W (cut d3 W (cut d1 W (cut time p1259 p1259))))) (cut d2 W (cut d0 W (cut d3 W (cut d1 W (cut time (cut d2 W (cut d0 W (cut d1 W (cut d3 W p1950)))) (cut d2 W (cut d0 W (cut d1 W (cut d3 W (cut time p1187 p1259))))))))))
def p1966 : Plan := cut time p362 p1819
def p1985 : Plan := cut d9 (cut time (cut d3 W (cut d0 W (cut d2 W (cut d1 W (cut time p1819 p924))))) (cut d3 W (cut d0 W (cut d2 W (cut d1 W (cut time (cut d3 W (cut d0 W (cut d1 W p842))) (cut d3 W (cut d0 W (cut d1 W (cut d2 W p1966)))))))))) p1965
def p1987 : Plan := cut d5 (cut d7 p1985 (cut time (cut d3 W (cut d1 W (cut d0 W (cut d2 W p1730)))) (cut d3 W (cut d1 W (cut d0 W (cut d2 W (cut time (cut d3 W (cut d1 W p547)) (cut d3 W (cut d1 W (cut d0 W (cut d2 W p1877))))))))))) (cut d0 W (cut time (cut d3 W (cut d1 W (cut d2 W p1923))) (cut d3 W (cut d1 W (cut d2 W (cut d0 W (cut time p505 (cut d3 W (cut d1 W (cut d2 W (cut d0 W (cut time p1 p512))))))))))))
def p1988 : Plan := cut d0 W p64
def p1994 : Plan := cut d2 W p166
def p1995 : Plan := cut d0 W p1994
def p1999 : Plan := cut time p1187 p1187
def p2000 : Plan := cut d1 W p1999
def p2001 : Plan := cut d3 W p2000
def p2002 : Plan := cut d0 W p2001
def p2003 : Plan := cut d2 W p2002
def p2004 : Plan := cut d1 W p202
def p2005 : Plan := cut d3 W p2004
def p2006 : Plan := cut d0 W p2005
def p2007 : Plan := cut d2 W p2006
def p2009 : Plan := cut d1 W p1966
def p2010 : Plan := cut d2 W p2009
def p2011 : Plan := cut d0 W p2010
def p2012 : Plan := cut d3 W p2011
def p2026 : Plan := cut d0 W p63
def p2027 : Plan := cut d3 W p2026
def p2028 : Plan := cut d1 W p2027
def p2029 : Plan := cut d2 W p2028
def p2037 : Plan := cut d9 (cut time (cut d3 W (cut d0 W (cut time p502 p762))) (cut d3 W (cut d0 W (cut time p2029 (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut time p502 (cut d2 W (cut d1 W p388))))))))))) (cut time (cut d5 (cut d7 (cut d9 (cut time (cut d3 W p1748) p2012) (cut time p2007 p2003)) (cut time (cut d3 W (cut d1 W p1995)) p1721)) (cut d0 W (cut time p1679 (cut d3 W (cut d1 W (cut d2 W p1988)))))) p1987)
def p2039 : Plan := cut d8 (cut d6 p2037 (cut time (cut d0 W p1909) (cut d0 W (cut d9 (cut d3 W p1863) p1843)))) (cut time (cut d0 W (cut d1 W (cut d5 p1774 (cut time (cut d3 W (cut d4 (cut d1 W p1750) p1748)) (cut d3 W (cut d4 p1675 (cut d0 W (cut d2 W (cut d1 W (cut time p362 p916)))))))))) (cut d0 W (cut d1 W p1737)))
def p2041 : Plan := cut d9 p101 W
def p2047 : Plan := cut time p461 p886
def p2049 : Plan := cut time p464 p464
def p2054 : Plan := cut d6 p48 W
def p2059 : Plan := cut d6 p39 W
def p2060 : Plan := cut time p264 p264
def p2061 : Plan := cut d5 p2060 p2059
def p2062 : Plan := cut d3 p2061 W
def p2063 : Plan := cut d8 p2062 W
def p2074 : Plan := cut d4 p114 p1564
def p2076 : Plan := cut d8 p23 W
def p2077 : Plan := cut d3 p2076 W
def p2078 : Plan := cut d9 p2077 W
def p2084 : Plan := cut d4 p254 p1522
def p2087 : Plan := cut d4 p121 p1565
def p2093 : Plan := cut time (cut d6 (cut d8 (cut d2 (cut d5 p1612 (cut time p2087 p2074)) (cut d3 (cut time p2084 p2084) W)) W) W) (cut d6 (cut d8 (cut d2 (cut d5 (cut time p478 p2078) (cut time p2074 (cut d4 p459 (cut d6 (cut d3 (cut d9 (cut d8 p107 W) W) W) W)))) (cut d3 (cut time (cut d4 p254 p732) p734) W)) W) W)
def p2094 : Plan := cut d0 p2093 (cut time (cut d1 p2063 (cut d2 (cut d8 (cut d5 p1512 (cut d3 p2054 W)) W) p459)) (cut d1 (cut d8 (cut d3 (cut d5 p2049 (cut d6 p2047 W)) W) W) (cut d2 (cut d8 (cut d5 p1481 p1461) W) (cut d3 (cut d8 p2041 W) W))))
def p2097 : Plan := cut d4 p504 p1014
def p2098 : Plan := cut d3 W p2097
def p2100 : Plan := cut d0 W p11
def p2101 : Plan := cut d3 W p2100
def p2102 : Plan := cut d1 W p2101
def p2103 : Plan := cut d2 W p2102
def p2104 : Plan := cut time p502 p2103
def p2110 : Plan := cut d4 p230 p524
def p2111 : Plan := cut d3 W p2110
def p2113 : Plan := cut time p502 p502
def p2119 : Plan := cut d2 W p93
def p2120 : Plan := cut d3 W p2119
def p2121 : Plan := cut d0 W p2120
def p2122 : Plan := cut d1 W p2121
def p2123 : Plan := cut time p1023 p2122
def p2124 : Plan := cut d0 W p545
def p2129 : Plan := cut d1 W p2100
def p2130 : Plan := cut d3 W p2129
def p2131 : Plan := cut d2 W p2130
def p2135 : Plan := cut time p1028 p1028
def p2136 : Plan := cut d3 W p2135
def p2139 : Plan := cut time p1197 p1023
def p2141 : Plan := cut time p493 p493
def p2144 : Plan := cut time p807 p807
def p2145 : Plan := cut d3 W p2144
def p2150 : Plan := cut d1 W p11
def p2151 : Plan := cut d3 W p2150
def p2152 : Plan := cut d0 W p2151
def p2153 : Plan := cut d2 W p2152
def p2159 : Plan := cut time p655 p655
def p2168 : Plan := cut d6 (cut d9 (cut time p2027 (cut d3 W (cut d0 W p159))) (cut time (cut d5 (cut d7 (cut d9 p1686 p2159) p1730) p1923) (cut d5 (cut d7 (cut d9 (cut time p1015 p772) (cut time p804 p2153)) (cut time p808 p1724)) p1691))) (cut time (cut d0 W (cut d9 p2145 (cut d5 (cut d7 p2141 (cut time p512 p628)) p2139))) (cut d0 W (cut d9 p2136 (cut d5 (cut d7 (cut time p788 p2131) (cut time p628 (cut d1 W (cut d3 W (cut d2 W p2124))))) p2123))))
def p2170 : Plan := cut d3 (cut d8 p2168 (cut time (cut d0 W (cut d1 W (cut d5 (cut d9 p1690 p2113) (cut time p2111 p2098)))) (cut d0 W (cut d1 W (cut d5 (cut d9 (cut time p505 p1679) p2104) (cut time p2098 (cut d3 W (cut d4 p504 p771)))))))) p2094
def p2172 : Plan := cut d9 (cut time p2170 (cut d3 p2039 (cut d0 (cut time (cut d6 (cut d8 p1654 W) W) (cut d6 (cut d8 p1619 W) W)) p1521))) (cut time (cut d5 (cut d9 p174 (cut d7 p202 p194)) p200) (cut d5 (cut d9 p174 (cut d7 p196 p194)) p192))
def p2174 : Plan := cut d8 (cut d6 p2172 (cut time (cut d0 W (cut d9 (cut d3 W p10) (cut d5 p185 p179))) (cut d0 W (cut d9 (cut d3 W p179) (cut d5 p177 p173))))) (cut time (cut d0 W (cut d1 W (cut d5 (cut d9 p166 p63) (cut time p164 p164)))) (cut d0 W (cut d1 W (cut d5 p160 (cut time p156 p156)))))
def p2176 : Plan := cut time p733 p733
def p2177 : Plan := cut d3 p2176 W
def p2178 : Plan := cut d6 p2177 W
def p2179 : Plan := cut d0 p1056 p58
def p2187 : Plan := cut d7 p1750 W
def p2191 : Plan := cut d9 W p641
def p2192 : Plan := cut time p2191 p2191
def p2204 : Plan := cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p2192 W) (cut d7 (cut time p1389 p1389) W)) W) p2187) (cut d9 (cut d6 (cut d8 (cut d3 p2192 (cut time p721 p721)) (cut d7 (cut time p1389 p1417) W)) W) p2187)) (cut time (cut d2 (cut d7 p1405 p1056) p2179) (cut d2 (cut d7 p2041 (cut d6 W (cut d4 p1 W))) p2179))
def p2210 : Plan := cut d9 p13 p2
def p2211 : Plan := cut time p2210 p2210
def p2212 : Plan := cut d3 p2211 W
def p2213 : Plan := cut d8 p2212 W
def p2214 : Plan := cut d6 p2213 W
def p2215 : Plan := cut d9 p2214 p2
def p2229 : Plan := cut d2 p22 p958
def p2230 : Plan := cut d6 p2229 W
def p2231 : Plan := cut d8 p2230 W
def p2236 : Plan := cut d2 p22 p16
def p2237 : Plan := cut d6 p2236 W
def p2238 : Plan := cut d8 p2237 W
def p2252 : Plan := cut d7 p11 p93
def p2263 : Plan := cut d3 p125 W
def p2267 : Plan := cut d5 p1440 p2054
def p2268 : Plan := cut d3 p2267 W
def p2269 : Plan := cut d8 p2268 W
def p2276 : Plan := cut d4 p38 p82
def p2284 : Plan := cut d4 p21 p13
def p2287 : Plan := cut d4 p41 p17
def p2294 : Plan := cut d0 (cut time (cut d6 (cut d8 (cut d2 (cut d5 p51 (cut time p2287 p2287)) (cut d3 (cut time p2284 p647) W)) W) W) (cut d6 (cut d8 (cut d2 (cut d5 p43 (cut time p2087 p2087)) (cut d3 (cut time p2276 p2276) W)) W) W)) (cut time (cut d1 p28 (cut d2 (cut d8 (cut d5 p141 p33) W) p114)) (cut d1 p2269 (cut d2 (cut d8 (cut d5 p2263 p135) W) p114)))
def p2298 : Plan := cut time p158 p158
def p2303 : Plan := cut d3 W p1302
def p2309 : Plan := cut time p1197 p1197
def p2310 : Plan := cut time p512 p512
def p2313 : Plan := cut time p193 p807
def p2314 : Plan := cut d3 W p2313
def p2323 : Plan := cut time p916 p916
def p2327 : Plan := cut time p362 p362
def p2334 : Plan := cut d6 (cut d9 (cut time p362 p2101) (cut time (cut d5 (cut d7 (cut d9 p2327 p196) p64) p1410) (cut d5 (cut d7 (cut d9 p2323 (cut time p195 p655)) (cut time p492 p492)) p1988))) (cut time (cut d0 W (cut d9 p1898 (cut d5 p177 p194))) (cut d0 W (cut d9 p2314 (cut d5 (cut d7 p176 p2310) p2309))))
def p2341 : Plan := cut d5 p16 p16
def p2342 : Plan := cut d8 p2341 W
def p2359 : Plan := cut d0 (cut time (cut d6 (cut d8 (cut d2 (cut d5 p22 (cut time p1294 p1294)) p16) W) W) (cut d6 (cut d8 (cut d2 (cut d5 p136 (cut time p1294 p2287)) (cut d3 (cut time p2284 p2284) W)) W) W)) (cut time (cut d1 p117 (cut d2 p2342 p121)) (cut d1 p117 (cut d2 (cut d8 (cut d5 p958 p33) W) p121)))
def p2370 : Plan := cut d3 W p93
def p2378 : Plan := cut d9 p1353 p202
def p2386 : Plan := cut d6 (cut d9 p1353 (cut time (cut d5 (cut d7 (cut d9 p1382 p1950) p1382) p9) (cut d5 (cut d7 p2378 p166) p852))) (cut time (cut d0 W (cut d9 p16 (cut d5 (cut d7 p1826 p93) p93))) (cut d0 W (cut d9 p2370 (cut d5 p185 p194))))
def p2389 : Plan := cut time (cut d3 (cut d8 p2386 (cut time (cut d0 W (cut d1 W (cut d5 (cut d9 p455 p11) p455))) (cut d0 W (cut d1 W (cut d5 (cut d9 p1382 p63) p1382))))) p2359) (cut d3 (cut d8 p2334 (cut time (cut d0 W (cut d1 W (cut d5 p160 (cut time p2303 p2303)))) (cut d0 W (cut d1 W (cut d5 (cut d9 p1922 p2298) (cut time (cut d3 W (cut d4 p1 p524)) p2111)))))) p2294)
def p2392 : Plan := cut d8 (cut d6 (cut d9 p2389 (cut time (cut d5 (cut d9 p545 p2252) p9) (cut d5 (cut d9 p93 (cut d7 p202 p1902)) p9))) (cut time (cut d0 W (cut d9 p16 (cut d5 p2252 W))) (cut d0 W (cut d9 p16 (cut d5 (cut d7 p184 p93) p10))))) (cut time p172 (cut d0 W (cut d1 W (cut d5 (cut d9 p1382 p11) (cut time W p164)))))
def p2393 : Plan := cut d3 p2392 (cut d0 (cut time (cut d4 p2238 (cut d5 (cut d8 (cut d2 p124 p33) W) p148)) (cut d4 p2231 (cut d5 (cut d8 (cut d2 p23 p33) W) p148))) (cut time (cut d1 p117 (cut d2 p31 p41)) (cut d1 p117 (cut d2 p31 p121))))
def p2394 : Plan := cut d7 p1384 p1056
def p2396 : Plan := cut d0 p1056 W
def p2401 : Plan := cut d9 p1501 p723
def p2407 : Plan := cut time p886 p886
def p2408 : Plan := cut d6 p2407 W
def p2417 : Plan := cut d1 (cut d8 (cut d3 (cut d5 (cut time (cut d9 (cut d6 (cut d8 p2263 W) W) p2) (cut d9 p1514 p2)) p2408) W) W) (cut d2 (cut d8 (cut d5 (cut d3 (cut time p2401 (cut d9 p1501 (cut d7 p1677 W))) (cut time (cut d2 p2394 p2396) (cut d2 p2394 p2179))) p2178) W) p2393)
def p2419 : Plan := cut d9 p1631 W
def p2420 : Plan := cut d8 p2419 W
def p2421 : Plan := cut d6 p2420 W
def p2427 : Plan := cut d6 p141 W
def p2428 : Plan := cut d8 p2427 W
def p2429 : Plan := cut d9 p2428 W
def p2430 : Plan := cut time p2429 p2429
def p2431 : Plan := cut d3 p2430 W
def p2433 : Plan := cut d8 p137 W
def p2434 : Plan := cut d3 p2433 W
def p2435 : Plan := cut d9 p2434 W
def p2436 : Plan := cut time p2435 p2435
def p2437 : Plan := cut d6 p2436 W
def p2441 : Plan := cut d2 p2436 p2431
def p2442 : Plan := cut d6 p2441 W
def p2443 : Plan := cut d8 p2442 W
def p2445 : Plan := cut time p221 p221
def p2446 : Plan := cut d3 p2445 W
def p2447 : Plan := cut d9 p2446 W
def p2448 : Plan := cut d8 p2447 W
def p2449 : Plan := cut d6 p2448 W
def p2457 : Plan := cut time (cut d4 p2443 (cut d5 (cut d8 (cut d2 p2437 (cut d6 (cut d3 (cut time p733 p1543) W) W)) W) p2449)) (cut d4 p2443 (cut d5 (cut d8 (cut d2 p2437 (cut d6 p2431 W)) W) (cut d6 (cut d8 (cut d9 (cut d3 (cut time p221 p2421) W) W) W) W)))
def p2459 : Plan := cut d2 W p173
def p2460 : Plan := cut d3 W p2459
def p2461 : Plan := cut d1 W p2460
def p2462 : Plan := cut d0 W p2461
def p2463 : Plan := cut time p2462 p2462
def p2464 : Plan := cut time p495 p495
def p2465 : Plan := cut d0 W p2464
def p2466 : Plan := cut d3 W p2465
def p2467 : Plan := cut d1 W p2466
def p2468 : Plan := cut d2 W p2467
def p2469 : Plan := cut time p2468 p2468
def p2470 : Plan := cut d5 p2469 p2463
def p2471 : Plan := cut d2 W p2327
def p2472 : Plan := cut d1 W p2471
def p2473 : Plan := cut d0 W p2472
def p2474 : Plan := cut d3 W p2473
def p2487 : Plan := cut time p1875 p1875
def p2493 : Plan := cut d2 W p69
def p2494 : Plan := cut d1 W p2493
def p2495 : Plan := cut d3 p238 p2494
def p2496 : Plan := cut d0 W p2495
def p2498 : Plan := cut time p1890 p1890
def p2501 : Plan := cut d2 W p2370
def p2502 : Plan := cut d0 W p2501
def p2503 : Plan := cut d1 W p2502
def p2504 : Plan := cut time p2503 p2503
def p2505 : Plan := cut d3 W p2504
def p2508 : Plan := cut time p2496 p2496
def p2520 : Plan := cut d2 W p64
def p2521 : Plan := cut d0 W p2520
def p2522 : Plan := cut d3 W p2521
def p2523 : Plan := cut d1 W p2522
def p2524 : Plan := cut time p2523 p2523
def p2525 : Plan := cut time p2003 p2003
def p2526 : Plan := cut time p1819 p1819
def p2535 : Plan := cut time p628 p628
def p2536 : Plan := cut d0 W p2535
def p2537 : Plan := cut d1 W p2327
def p2538 : Plan := cut d2 W p2537
def p2539 : Plan := cut d0 W p2538
def p2540 : Plan := cut d3 W p2539
def p2541 : Plan := cut time p2540 p2540
def p2542 : Plan := cut d9 p2541 p2525
def p2545 : Plan := cut time (cut d5 (cut d7 p2542 p2524) p2536) (cut d5 (cut d7 (cut d9 (cut time p2012 (cut d3 W (cut d0 W (cut d2 W (cut d1 W p2526))))) p2525) p2524) (cut d0 W (cut time (cut d1 W (cut d3 W p1677)) (cut d1 W (cut d3 W p1750)))))
def p2546 : Plan := cut time p230 p230
def p2547 : Plan := cut d5 p37 p13
def p2548 : Plan := cut time p2547 p2547
def p2549 : Plan := cut d0 p2548 p2546
def p2551 : Plan := cut d9 L W
def p2552 : Plan := cut d8 p2551 W
def p2553 : Plan := cut d3 p2552 W
def p2554 : Plan := cut time p2553 p2553
def p2555 : Plan := cut d9 p2554 W
def p2556 : Plan := cut d6 p2555 W
def p2557 : Plan := cut d8 p2556 W
def p2558 : Plan := cut d3 p2557 W
def p2559 : Plan := cut time p2558 p2558
def p2560 : Plan := cut d9 p2559 W
def p2561 : Plan := cut d6 p2560 W
def p2562 : Plan := cut d8 p2561 W
def p2563 : Plan := cut d3 p2562 W
def p2564 : Plan := cut time p2563 p2563
def p2565 : Plan := cut d6 p2564 W
def p2566 : Plan := cut d9 p2565 W
def p2567 : Plan := cut d8 p2566 W
def p2568 : Plan := cut d3 p2567 W
def p2569 : Plan := cut time p2568 p2568
def p2570 : Plan := cut d6 p2569 W
def p2571 : Plan := cut d9 p2570 W
def p2572 : Plan := cut d8 p2571 W
def p2573 : Plan := cut d3 p2572 W
def p2574 : Plan := cut time p2573 p2573
def p2575 : Plan := cut d9 p2574 W
def p2576 : Plan := cut d6 p2575 W
def p2577 : Plan := cut d8 p2576 p10
def p2578 : Plan := cut d3 p2577 p2549
def p2581 : Plan := cut d6 (cut d9 (cut time p2578 p2578) p2545) (cut time (cut d0 W (cut d9 p2505 (cut d7 (cut d5 p2498 p2508) p2487))) (cut d0 W (cut d9 p2505 (cut d7 (cut d5 p2498 (cut time p2496 (cut d0 W (cut d3 p238 (cut d1 W (cut d2 W (cut time p60 p1022))))))) p2487))))
def p2583 : Plan := cut d3 (cut d8 p2581 (cut time (cut d0 W (cut d1 W (cut d9 (cut time (cut d3 W (cut d0 W (cut d1 W p1354))) p2474) p2470))) (cut d0 W (cut d1 W (cut d9 (cut time p2474 p2474) p2470))))) (cut d0 p2457 (cut time p2417 (cut d1 (cut d8 (cut d3 (cut d5 (cut time p2215 p2215) (cut d6 (cut time p1496 p1509) W)) W) W) (cut d2 (cut d8 (cut d5 p2204 p2178) W) (cut d3 p2174 p155)))))
def p2584 : Plan := cut d2 p37 p41
def p2585 : Plan := cut d1 p31 p2584
def p2587 : Plan := cut d2 p13 p16
def p2588 : Plan := cut d8 p2587 W
def p2589 : Plan := cut d5 p2588 p32
def p2590 : Plan := cut d2 p123 p16
def p2591 : Plan := cut d6 p2590 W
def p2592 : Plan := cut d8 p2591 W
def p2600 : Plan := cut d5 p22 W
def p2612 : Plan := cut d1 p37 p183
def p2618 : Plan := cut time (cut d3 (cut d8 (cut d6 W p10) p179) (cut d0 p96 (cut time p2612 (cut d1 p37 p707)))) (cut d3 (cut d8 (cut d6 W (cut time p9 (cut d0 W p50))) p173) (cut d0 (cut time p95 (cut d6 (cut d8 (cut d2 p2600 p16) W) W)) (cut time p2585 (cut d1 p31 (cut d2 p2342 p41)))))
def p2632 : Plan := cut d2 (cut d8 (cut d5 (cut d3 (cut time p2401 p2401) (cut time (cut d2 (cut d7 p457 W) W) (cut d2 (cut d7 p1384 W) W))) p1557) W) (cut d3 (cut d8 (cut d6 (cut d9 p2618 W) p10) p173) (cut d0 (cut time (cut d4 p14 p2589) (cut d4 p2592 p2589)) (cut time p2585 p2585)))
def p2633 : Plan := cut d9 p1501 p2
def p2634 : Plan := cut time p2633 p2633
def p2635 : Plan := cut d5 p2634 p2408
def p2636 : Plan := cut d3 p2635 W
def p2637 : Plan := cut d8 p2636 W
def p2639 : Plan := cut d1 p37 W
def p2641 : Plan := cut d4 p14 p207
def p2658 : Plan := cut d2 (cut d8 (cut d5 (cut d3 (cut time (cut d9 p1473 p641) (cut d9 p1501 p641)) W) p1557) W) (cut d3 (cut d8 (cut d6 (cut d9 (cut time p41 (cut d3 (cut d8 W p10) (cut d0 p107 W))) W) p426) p179) (cut d0 (cut time p2641 p2641) (cut time p2639 p708)))
def p2661 : Plan := cut time p2078 p1606
def p2672 : Plan := cut time p2078 p2078
def p2673 : Plan := cut d6 p2672 W
def p2681 : Plan := cut time (cut d4 (cut d8 (cut d6 (cut d2 p2661 p2177) W) W) (cut d5 (cut d8 (cut d2 p2673 p2178) W) p2449)) (cut d4 (cut d8 (cut d6 (cut d2 p2436 (cut d3 (cut time p1543 p2429) W)) W) W) (cut d5 (cut d8 (cut d2 (cut d6 p2661 W) p2178) W) p2449))
def p2683 : Plan := cut d2 W p10
def p2684 : Plan := cut d3 W p2683
def p2685 : Plan := cut d1 W p2684
def p2686 : Plan := cut d0 W p2685
def p2688 : Plan := cut time p2029 p2029
def p2690 : Plan := cut d2 W p1382
def p2691 : Plan := cut d1 W p2690
def p2692 : Plan := cut d0 W p2691
def p2693 : Plan := cut d3 W p2692
def p2694 : Plan := cut time p2693 p2693
def p2726 : Plan := cut time p1894 p1894
def p2731 : Plan := cut time (cut d0 W (cut d9 p2136 (cut d7 (cut d5 p2726 (cut time (cut d0 W (cut d3 W (cut d1 W (cut d2 W (cut time p9 p60))))) (cut d0 W (cut d3 W p2494)))) (cut time p2122 p2122)))) (cut d0 W (cut d9 (cut d3 W (cut time p1028 p795)) (cut d7 (cut d5 (cut time (cut d2 W (cut d3 W (cut d1 W (cut d0 W (cut time p183 p766))))) p1890) p2508) (cut time p2122 p1875))))
def p2737 : Plan := cut d0 W p2690
def p2738 : Plan := cut d3 W p2737
def p2739 : Plan := cut d1 W p2738
def p2741 : Plan := cut time p2007 p2007
def p2746 : Plan := cut d1 p37 p2
def p2747 : Plan := cut time p2746 p2746
def p2748 : Plan := cut d0 p2548 p2747
def p2749 : Plan := cut time W W
def p2767 : Plan := cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time (cut d3 (cut d8 (cut d6 (cut d9 p2554 p2749) W) W) W) p2558) W) W) W) W) p2563) W) W) W) W) p2568) W) W) W
def p2769 : Plan := cut time p244 W
def p2774 : Plan := cut time p244 p244
def p2775 : Plan := cut d9 p2554 p2774
def p2776 : Plan := cut d6 p2775 W
def p2777 : Plan := cut d8 p2776 W
def p2778 : Plan := cut d3 p2777 W
def p2784 : Plan := cut time p2778 p2778
def p2785 : Plan := cut d9 p2784 W
def p2786 : Plan := cut d6 p2785 W
def p2787 : Plan := cut d8 p2786 W
def p2788 : Plan := cut d3 p2787 W
def p2794 : Plan := cut time p2788 p2788
def p2795 : Plan := cut d6 p2794 W
def p2796 : Plan := cut d9 p2795 W
def p2797 : Plan := cut d8 p2796 W
def p2798 : Plan := cut d3 p2797 W
def p2802 : Plan := cut d8 (cut d9 (cut d6 (cut time p2798 (cut d3 (cut d8 (cut d9 (cut d6 (cut time p2788 (cut d3 (cut d8 (cut d6 (cut d9 (cut time p2778 (cut d3 (cut d8 (cut d6 (cut d9 p2554 p2769) W) W) W)) W) W) W) W)) W) W) W) W)) W) W) W
def p2810 : Plan := cut d9 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time (cut d3 p2802 W) (cut d3 p2767 W)) W) W) p10) p2748) p2578) (cut time (cut d5 (cut d7 (cut d9 p2541 p2741) (cut time p2739 p2739)) p2536) (cut d5 (cut d7 p2542 (cut time (cut d1 W (cut d3 W p1995)) p2523)) p2536))
def p2813 : Plan := cut d3 (cut d8 (cut d6 p2810 p2731) (cut time (cut d0 W (cut d1 W (cut d9 p2694 (cut d5 p2688 (cut time p2686 p2686))))) (cut d0 W (cut d1 W (cut d9 p2694 (cut d5 p2688 (cut time p2686 p2462))))))) (cut d0 p2681 (cut time (cut d1 p2637 p2658) (cut d1 p2637 p2632)))
def p2816 : Plan := cut d9 (cut d6 (cut time p2813 p2583) (cut time (cut d0 p105 (cut d3 (cut d5 p108 p107) p94)) (cut d0 p105 (cut d3 (cut d5 p97 p96) p94)))) (cut time (cut d0 p85 (cut d5 p80 (cut d6 (cut time (cut d9 p1 p1) p75) W))) (cut d0 p85 (cut d5 p80 (cut d6 (cut time p75 p75) W))))
def p2819 : Plan := cut d7 p1218 p13
def p2820 : Plan := cut time p2819 p2819
def p2821 : Plan := cut time p31 p31
def p2822 : Plan := cut d6 p2821 W
def p2823 : Plan := cut d0 p2822 p102
def p2824 : Plan := cut time p33 p33
def p2825 : Plan := cut d8 p2824 W
def p2826 : Plan := cut d3 p95 W
def p2827 : Plan := cut time p2826 p2826
def p2828 : Plan := cut d7 p2827 p2825
def p2829 : Plan := cut d4 p2828 p2823
def p2830 : Plan := cut d5 p21 p37
def p2831 : Plan := cut d3 p2830 W
def p2832 : Plan := cut time p2831 p2831
def p2833 : Plan := cut time p146 p146
def p2834 : Plan := cut d8 p2833 W
def p2835 : Plan := cut d4 p2834 p2832
def p2836 : Plan := cut d7 p2833 p2835
def p2837 : Plan := cut d5 p2836 p2829
def p2839 : Plan := cut d3 p244 p9
def p2842 : Plan := cut d3 p2551 W
def p2843 : Plan := cut d8 p2842 W
def p2844 : Plan := cut time p2843 p2843
def p2845 : Plan := cut d9 p2844 W
def p2846 : Plan := cut d6 p2845 W
def p2847 : Plan := cut d3 p2846 W
def p2848 : Plan := cut d8 p2847 W
def p2849 : Plan := cut time p2848 p2848
def p2850 : Plan := cut d9 p2849 W
def p2851 : Plan := cut d6 p2850 W
def p2852 : Plan := cut d3 p2851 W
def p2853 : Plan := cut d8 p2852 W
def p2854 : Plan := cut time p2853 p2853
def p2855 : Plan := cut d6 p2854 W
def p2856 : Plan := cut d9 p2855 W
def p2857 : Plan := cut d3 p2856 W
def p2858 : Plan := cut d8 p2857 W
def p2859 : Plan := cut time p2858 p2858
def p2860 : Plan := cut d6 p2859 W
def p2861 : Plan := cut d9 p2860 W
def p2862 : Plan := cut d3 p2861 W
def p2863 : Plan := cut d8 p2862 W
def p2864 : Plan := cut time p2863 p2863
def p2865 : Plan := cut d9 p2864 W
def p2866 : Plan := cut d6 p2865 W
def p2867 : Plan := cut d3 p2866 W
def p2868 : Plan := cut d8 p2867 W
def p2869 : Plan := cut time p2868 p2868
def p2874 : Plan := cut d3 p244 p252
def p2875 : Plan := cut time p2874 p2874
def p2876 : Plan := cut d7 p2875 p238
def p2877 : Plan := cut d7 p244 W
def p2878 : Plan := cut time p2877 W
def p2888 : Plan := cut d1 (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d6 (cut d9 p2869 p2878) W) W) p2876) (cut d8 (cut d3 (cut d6 (cut d9 p2869 W) W) W) (cut d7 (cut time p2839 p362) p238))) (cut time p2837 p2837)) p2820) W) W) (cut d3 (cut d8 p2816 (cut time (cut d0 W (cut d1 W (cut d5 p65 p69))) (cut d0 W (cut d1 W (cut d5 p65 p61))))) (cut d0 (cut time (cut d4 p54 p36) (cut d4 p46 p36)) (cut time p29 p29)))
def p2889 : Plan := cut d4 p120 p21
def p2890 : Plan := cut d3 p2889 W
def p2891 : Plan := cut time p2890 p2890
def p2892 : Plan := cut d4 p220 p50
def p2893 : Plan := cut time p2892 p2892
def p2894 : Plan := cut time p461 p461
def p2895 : Plan := cut d7 p2894 p2893
def p2896 : Plan := cut d2 p2895 p2891
def p2897 : Plan := cut d0 p38 p1563
def p2898 : Plan := cut time p2897 p2897
def p2899 : Plan := cut d2 p43 p2898
def p2900 : Plan := cut d8 p136 W
def p2901 : Plan := cut time p147 p147
def p2902 : Plan := cut d2 p2407 p2901
def p2903 : Plan := cut d7 p2902 p2900
def p2904 : Plan := cut d4 p2903 p2899
def p2905 : Plan := cut d1 p2904 p2896
def p2906 : Plan := cut d6 p2894 W
def p2908 : Plan := cut time p1416 p1416
def p2909 : Plan := cut d8 p2908 W
def p2910 : Plan := cut d7 p2176 p2909
def p2911 : Plan := cut d1 p2910 p2060
def p2914 : Plan := cut d4 p2911 p2061
def p2917 : Plan := cut d0 p571 W
def p2918 : Plan := cut time p2917 p2917
def p2919 : Plan := cut d5 W p241
def p2920 : Plan := cut d4 W p2919
def p2922 : Plan := cut d4 W p241
def p2923 : Plan := cut d5 W p2922
def p2924 : Plan := cut time p2923 p2923
def p2927 : Plan := cut time p1414 p1414
def p2928 : Plan := cut d4 W p2927
def p2929 : Plan := cut d0 p1218 W
def p2930 : Plan := cut d4 W p2929
def p2935 : Plan := cut time p241 p241
def p2937 : Plan := cut d3 p1393 W
def p2938 : Plan := cut d4 p2937 p33
def p2939 : Plan := cut d1 p2938 p2826
def p2940 : Plan := cut d0 W p2939
def p2941 : Plan := cut time p2940 p2940
def p2942 : Plan := cut d8 p9 p9
def p2943 : Plan := cut d1 p2942 p1283
def p2950 : Plan := cut time p238 p238
def p2951 : Plan := cut d5 W p238
def p2952 : Plan := cut time p2951 p2951
def p2953 : Plan := cut d2 p2952 p2950
def p2954 : Plan := cut d7 p2953 W
def p2956 : Plan := cut d3 L W
def p2957 : Plan := cut d8 p2956 W
def p2958 : Plan := cut d9 p2957 W
def p2959 : Plan := cut time p2958 p2958
def p2960 : Plan := cut d3 p2959 W
def p2961 : Plan := cut d6 p2960 W
def p2962 : Plan := cut d8 p2961 W
def p2963 : Plan := cut d9 p2962 W
def p2964 : Plan := cut time p2963 p2963
def p2965 : Plan := cut d3 p2964 W
def p2966 : Plan := cut d6 p2965 W
def p2967 : Plan := cut d8 p2966 W
def p2968 : Plan := cut d9 p2967 W
def p2969 : Plan := cut time p2968 p2968
def p2970 : Plan := cut d6 p2969 W
def p2971 : Plan := cut d3 p2970 W
def p2972 : Plan := cut d8 p2971 W
def p2973 : Plan := cut d9 p2972 W
def p2974 : Plan := cut time p2973 p2973
def p2975 : Plan := cut d6 p2974 W
def p2976 : Plan := cut d3 p2975 W
def p2977 : Plan := cut d8 p2976 W
def p2978 : Plan := cut d9 p2977 W
def p2979 : Plan := cut time p2978 p2978
def p2980 : Plan := cut d3 p2979 W
def p2981 : Plan := cut d6 p2980 W
def p2982 : Plan := cut d8 p2981 W
def p2984 : Plan := cut d7 p2774 p2950
def p2985 : Plan := cut d2 p2984 W
def p2992 : Plan := cut d9 (cut d8 (cut d6 (cut d3 (cut time (cut d9 p2982 (cut d1 p2954 p2985)) (cut d9 p2982 (cut d1 p2954 W))) (cut time (cut d1 (cut d8 p9 (cut d0 (cut d7 (cut d9 p2749 p2774) W) W)) p1283) p2943)) p2941) (cut d1 p238 p2935)) (cut d1 (cut d7 (cut d2 p2924 (cut time p2930 p2930)) p2928) (cut d2 (cut d7 p2924 (cut time p2920 p2920)) p2918))
def p2993 : Plan := cut d4 W p1414
def p2997 : Plan := cut d4 W p252
def p3002 : Plan := cut d4 W p2749
def p3010 : Plan := cut d9 p2950 p2952
def p3011 : Plan := cut d7 p3010 W
def p3012 : Plan := cut d0 p3011 W
def p3019 : Plan := cut d7 p2952 p2950
def p3020 : Plan := cut d2 p3019 W
def p3021 : Plan := cut d1 p2954 p3020
def p3028 : Plan := cut d3 (cut time (cut d9 (cut d8 (cut d6 (cut d3 p2979 p2749) W) W) p3021) (cut d9 p2982 p3021)) (cut time (cut d1 (cut d8 (cut d0 (cut d9 W (cut d7 p2774 p2749)) W) p3012) p1283) (cut d1 (cut d8 p9 (cut d0 (cut d7 (cut d9 (cut time p238 W) p2952) W) W)) p1283))
def p3033 : Plan := cut d6 (cut time (cut d9 (cut d8 (cut d6 p3028 p2941) (cut d1 p3002 p2935)) (cut d1 (cut d7 (cut d2 p2924 (cut time p2997 p2930)) p2928) (cut d2 (cut d7 p2924 (cut time p2993 p2920)) p2918))) p2992) (cut time (cut d0 p2914 p2905) (cut d0 (cut d4 p2911 (cut d5 p2060 p2906)) p2905))
def p3034 : Plan := cut d1 W p1390
def p3036 : Plan := cut d6 p2957 W
def p3037 : Plan := cut d9 p3036 W
def p3038 : Plan := cut time p3037 p3037
def p3039 : Plan := cut d3 p3038 W
def p3040 : Plan := cut d8 p3039 W
def p3041 : Plan := cut d6 p3040 W
def p3042 : Plan := cut d9 p3041 W
def p3043 : Plan := cut time p3042 p3042
def p3044 : Plan := cut d3 p3043 W
def p3045 : Plan := cut d8 p3044 W
def p3046 : Plan := cut d6 p3045 W
def p3047 : Plan := cut d9 p3046 W
def p3048 : Plan := cut time p3047 p3047
def p3049 : Plan := cut d3 p3048 W
def p3050 : Plan := cut d8 p3049 W
def p3051 : Plan := cut d6 p3050 W
def p3052 : Plan := cut d9 p3051 W
def p3053 : Plan := cut time p3052 p3052
def p3054 : Plan := cut d3 p3053 W
def p3055 : Plan := cut d8 p3054 W
def p3056 : Plan := cut d6 p3055 W
def p3057 : Plan := cut d9 p3056 W
def p3063 : Plan := cut d1 p366 p1390
def p3064 : Plan := cut time p3063 p3063
def p3065 : Plan := cut d9 p3056 p641
def p3076 : Plan := cut time p3065 p3065
def p3081 : Plan := cut d2 p24 W
def p3082 : Plan := cut d1 p366 p3081
def p3093 : Plan := cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p3076 (cut time p3082 p3082)) W) W) W) (cut d9 (cut d6 (cut d8 (cut d3 p3076 p3064) W) W) W)) W) W) W) W) (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p3065 p3057) p3064) W) W) W) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p3057 p3057) (cut time p3034 p3034)) W) W) W)) W) W) W) W)
def p3104 : Plan := cut d2 p37 p15
def p3122 : Plan := cut d9 p1 W
def p3125 : Plan := cut d6 p1 p1
def p3130 : Plan := cut d0 p85 W
def p3132 : Plan := cut d5 W p107
def p3134 : Plan := cut time p41 p15
def p3147 : Plan := cut d9 p100 W
def p3148 : Plan := cut d6 p3147 W
def p3151 : Plan := cut d3 p2049 W
def p3160 : Plan := cut d8 p3148 W
def p3161 : Plan := cut d3 p3160 W
def p3162 : Plan := cut time p38 p254
def p3173 : Plan := cut time (cut d1 (cut d8 (cut d3 (cut d5 (cut time p464 p1474) p2906) W) W) (cut d2 (cut d8 (cut d5 p3151 (cut d6 (cut d3 p3162 W) W)) W) p3161)) (cut d1 (cut d8 (cut d3 (cut d5 (cut time p1502 p1502) p2408) W) W) (cut d2 (cut d8 (cut d5 p3151 p1557) W) (cut d3 (cut d8 p3148 p426) (cut d0 (cut time (cut d4 p37 p1218) p208) W))))
def p3179 : Plan := cut time p254 p733
def p3180 : Plan := cut d3 p3179 W
def p3204 : Plan := cut time (cut d4 (cut d8 (cut d6 (cut d2 (cut time p745 p2078) p3180) W) W) (cut d5 (cut d8 (cut d2 (cut d6 (cut time p478 p745) W) p1557) W) (cut d6 (cut d8 (cut d9 (cut d3 (cut time p225 p225) W) W) W) W))) (cut d4 (cut d8 (cut d6 (cut d2 p2672 p2177) W) W) (cut d5 (cut d8 (cut d2 p2673 (cut d6 p3180 W)) W) (cut d6 (cut d8 (cut d9 (cut d3 (cut time p225 p221) W) W) W) W)))
def p3207 : Plan := cut time p2103 p2103
def p3209 : Plan := cut time p924 p924
def p3213 : Plan := cut time p513 p513
def p3219 : Plan := cut d1 W p2683
def p3220 : Plan := cut d3 W p3219
def p3221 : Plan := cut d0 W p3220
def p3227 : Plan := cut time p487 p487
def p3228 : Plan := cut time p2131 p2131
def p3229 : Plan := cut d5 p3228 p3227
def p3230 : Plan := cut d7 p3229 p1793
def p3231 : Plan := cut d9 p2145 p3230
def p3232 : Plan := cut d0 W p3231
def p3234 : Plan := cut d0 W p2310
def p3236 : Plan := cut d1 W p1382
def p3237 : Plan := cut d2 W p3236
def p3238 : Plan := cut d0 W p3237
def p3239 : Plan := cut d3 W p3238
def p3253 : Plan := cut time (cut d5 (cut d7 (cut d9 (cut time p1015 p3239) (cut time p2153 (cut d2 W (cut d0 W (cut d3 W (cut d1 W p1950)))))) p1813) p3234) (cut d5 (cut d7 (cut d9 (cut time p3239 p3239) p2741) (cut time p917 p2739)) p3234)
def p3268 : Plan := cut d9 p2784 p2774
def p3269 : Plan := cut d6 p3268 W
def p3270 : Plan := cut d8 p3269 W
def p3271 : Plan := cut d3 p3270 W
def p3272 : Plan := cut time p3271 p3271
def p3273 : Plan := cut d6 p3272 W
def p3274 : Plan := cut d9 p3273 W
def p3275 : Plan := cut d8 p3274 W
def p3276 : Plan := cut d3 p3275 W
def p3282 : Plan := cut time (cut d3 (cut d8 (cut d9 (cut d6 (cut time p3276 (cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d6 (cut d9 p2784 p2749) W) W) W) p2788) W) W) W) W)) W) W) W) W) (cut d3 (cut d8 (cut d9 (cut d6 (cut time p2798 p2798) W) W) W) W)
def p3290 : Plan := cut time p3276 p3276
def p3291 : Plan := cut d6 p3290 W
def p3292 : Plan := cut d9 p3291 W
def p3293 : Plan := cut d8 p3292 W
def p3294 : Plan := cut d3 p3293 W
def p3295 : Plan := cut time p3294 p3294
def p3296 : Plan := cut d9 p3295 W
def p3297 : Plan := cut d6 p3296 W
def p3298 : Plan := cut d8 p3297 p10
def p3302 : Plan := cut d6 (cut d9 (cut time (cut d3 p3298 (cut d0 (cut time p207 p2547) (cut time p2639 p2746))) (cut d3 (cut d8 (cut d6 (cut d9 p3282 W) W) p10) p2748)) p3253) (cut time p3232 (cut d0 W (cut d9 p2136 (cut d7 (cut d5 p2726 (cut time p3221 p3221)) p2123))))
def p3305 : Plan := cut d6 p40 W
def p3306 : Plan := cut d3 p2060 W
def p3307 : Plan := cut d5 p3306 p3305
def p3308 : Plan := cut d8 p3307 W
def p3314 : Plan := cut d9 p1382 W
def p3315 : Plan := cut d6 p3314 W
def p3316 : Plan := cut d8 p3315 W
def p3317 : Plan := cut d3 p3316 W
def p3332 : Plan := cut d2 p1612 p1556
def p3333 : Plan := cut d6 p3332 W
def p3334 : Plan := cut d8 p3333 W
def p3346 : Plan := cut time (cut d4 p3334 (cut d5 (cut d8 (cut d2 (cut d6 (cut time p42 p478) W) p3305) W) (cut d6 (cut d8 (cut d9 (cut d3 p96 W) W) W) W))) (cut d4 p3334 (cut d5 (cut d8 (cut d2 p1613 p1557) W) (cut d6 (cut d8 (cut d9 (cut d3 (cut time p95 p225) W) W) W) W)))
def p3363 : Plan := cut time p1015 p1015
def p3374 : Plan := cut time p2639 p2639
def p3375 : Plan := cut time p207 p207
def p3376 : Plan := cut d0 p3375 p3374
def p3377 : Plan := cut d3 p3298 p3376
def p3380 : Plan := cut d6 (cut d9 (cut time p3377 p3377) (cut time (cut d5 (cut d7 (cut d9 p3363 p2159) (cut time p363 p917)) (cut d0 W (cut time p74 p512))) (cut d5 (cut d7 (cut d9 p3363 (cut time p2153 p2153)) p1813) p3234))) (cut time (cut d0 W (cut d9 p2314 (cut d7 (cut d5 p2141 p3227) p2139))) p3232)
def p3382 : Plan := cut d3 (cut d8 p3380 (cut time (cut d0 W (cut d1 W (cut d9 p2526 (cut d5 p2113 p1779)))) (cut d0 W (cut d1 W (cut d9 p3209 (cut d5 p2104 p3213)))))) (cut d0 p3346 (cut time (cut d1 (cut d8 (cut d3 (cut d5 p1480 p1460) W) W) (cut d2 p3308 p3317)) (cut d1 (cut d8 (cut d3 (cut d5 p2049 p2906) W) W) (cut d2 p3308 p3161))))
def p3384 : Plan := cut d6 (cut time p3382 (cut d3 (cut d8 p3302 (cut time (cut d0 W (cut d1 W (cut d9 p3209 (cut d5 p3207 p3213)))) (cut d0 W (cut d1 W (cut d9 p3209 (cut d5 p3207 (cut time p513 p2686))))))) (cut d0 p3204 p3173))) (cut time (cut d0 (cut d5 (cut d2 p97 p219) (cut d4 p100 p101)) (cut d3 p3132 W)) (cut d0 (cut d5 p104 (cut d4 p3134 p101)) (cut d3 p3132 p94)))
def p3386 : Plan := cut d8 (cut d9 p3384 (cut time p3130 (cut d0 p85 (cut d5 (cut d7 W (cut time p3125 p3125)) (cut d6 (cut time p3122 p3122) W))))) (cut time (cut d0 W (cut d1 W (cut d5 (cut d9 p1382 p556) p10))) (cut d0 W (cut d1 W (cut d5 (cut d9 p64 p11) p69))))
def p3389 : Plan := cut d7 p2824 p2825
def p3401 : Plan := cut time p2877 p2877
def p3406 : Plan := cut time p2839 p2839
def p3407 : Plan := cut d7 p3406 p3002
def p3408 : Plan := cut d8 W p244
def p3409 : Plan := cut d7 p244 p3408
def p3416 : Plan := cut d6 (cut time (cut d8 (cut d3 (cut d6 (cut d9 p2869 (cut time p3409 p2877)) W) W) p3407) (cut d8 (cut d3 (cut d6 (cut d9 p2869 p3401) W) W) p2876)) (cut time (cut d5 (cut d7 p1382 (cut d4 p2834 (cut time (cut d3 p419 W) p2831))) (cut d4 p3389 (cut d0 p2822 p100))) (cut d5 (cut d7 p1400 p2835) (cut d4 p3389 (cut d0 p2822 p3134))))
def p3420 : Plan := cut d1 (cut d8 (cut d3 (cut d9 p3416 p2820) W) W) (cut d3 p3386 (cut d0 (cut time (cut d4 p2231 p2589) (cut d4 p144 p36)) (cut time (cut d1 (cut d8 (cut d3 p1218 W) W) p3104) (cut d1 (cut d8 (cut d3 (cut d5 p22 p23) W) W) (cut d2 (cut d8 p1218 W) p15)))))
def p3421 : Plan := cut d0 p38 p146
def p3427 : Plan := cut d4 p37 W
def p3428 : Plan := cut d3 p3427 W
def p3431 : Plan := cut d0 p21 p146
def p3444 : Plan := cut time (cut d0 (cut d4 (cut d1 (cut d7 p1555 (cut d8 (cut time p24 p1416) W)) p25) p2061) (cut d1 (cut d4 (cut d7 (cut d2 p2047 p2901) p2900) (cut d2 p136 (cut time p3431 p3421))) (cut d2 p2895 (cut time p3428 p2890)))) (cut d0 p2914 (cut d1 (cut d4 p2903 (cut d2 p43 (cut time p3421 p2897))) p2896))
def p3445 : Plan := cut time p2993 p2993
def p3448 : Plan := cut time p2997 p2997
def p3454 : Plan := cut d7 p22 p37
def p3455 : Plan := cut d3 p3454 W
def p3456 : Plan := cut d4 p3455 p33
def p3457 : Plan := cut d1 p3456 p2826
def p3459 : Plan := cut d1 p3454 p16
def p3460 : Plan := cut d4 p3459 W
def p3461 : Plan := cut d0 p3460 p3457
def p3463 : Plan := cut d9 W p2984
def p3464 : Plan := cut d0 p3463 W
def p3467 : Plan := cut d9 W p2774
def p3468 : Plan := cut d4 W p3467
def p3469 : Plan := cut d0 p3468 W
def p3470 : Plan := cut d7 p3010 p238
def p3471 : Plan := cut d0 p3470 W
def p3472 : Plan := cut d8 p3464 p3471
def p3473 : Plan := cut d1 p3472 p3469
def p3480 : Plan := cut d7 p2953 p238
def p3481 : Plan := cut d1 p3480 p3020
def p3482 : Plan := cut d3 p2979 p194
def p3483 : Plan := cut d6 p3482 W
def p3484 : Plan := cut d8 p3483 W
def p3485 : Plan := cut d9 p3484 p3481
def p3489 : Plan := cut d8 (cut d6 (cut d3 (cut time p3485 (cut d9 (cut d8 (cut d6 (cut d3 p2979 (cut time p193 W)) W) W) p3021)) (cut time p3473 (cut d1 (cut d8 p3464 p3012) p1283))) (cut time p3461 (cut d0 W p3457))) (cut d1 (cut d4 W p107) p2935)
def p3491 : Plan := cut d5 W p376
def p3492 : Plan := cut time p3491 p3491
def p3502 : Plan := cut time p3473 p3473
def p3503 : Plan := cut time p9 W
def p3521 : Plan := cut d9 (cut d8 (cut d6 (cut d3 (cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time (cut d9 (cut d8 (cut d3 (cut d6 p2969 p3503) W) W) W) (cut d9 (cut d8 (cut d3 (cut d6 p2969 p2749) W) W) W)) p3503) W) W) W) p2978) p194) W) W) p3481
def p3527 : Plan := cut time (cut d9 (cut d8 (cut d6 (cut d3 (cut time p3521 p3485) p3502) (cut time p3461 p3461)) (cut d1 p3002 (cut time p9 p241))) (cut d1 (cut d7 (cut d2 (cut time p3491 p2923) p3448) p2928) (cut d2 (cut d7 p3492 p3445) p2918))) (cut d9 p3489 (cut d1 (cut d7 (cut d2 p2924 p3448) p2928) (cut d2 (cut d7 p2924 p3445) p2918)))
def p3535 : Plan := cut d2 p24 p241
def p3537 : Plan := cut d7 p24 p37
def p3538 : Plan := cut d1 p3537 p3535
def p3540 : Plan := cut d9 p3056 p723
def p3541 : Plan := cut time p3540 p3540
def p3550 : Plan := cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p3541 (cut time p3538 (cut d1 p720 p3535))) W) W) W) (cut d9 (cut d6 (cut d8 (cut d3 p3076 (cut time (cut d1 p720 p3081) p3082)) W) W) W)) p2749) W) W) W
def p3558 : Plan := cut d1 p3537 p1389
def p3559 : Plan := cut time p3558 p3558
def p3560 : Plan := cut d9 p3051 p641
def p3561 : Plan := cut time p3560 p3560
def p3566 : Plan := cut d7 p201 p1
def p3567 : Plan := cut d3 p3561 p2749
def p3568 : Plan := cut d8 p3567 W
def p3569 : Plan := cut d6 p3568 W
def p3570 : Plan := cut d9 p3569 p3566
def p3577 : Plan := cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p3570 (cut d9 (cut d6 (cut d8 (cut d3 p3561 W) W) W) p723)) p3559) W) W) p723) (cut d9 (cut d6 (cut d8 (cut d3 p3541 (cut time p3538 p3538)) W) W) p641)) (cut time (cut d1 p720 p1389) p3082)
def p3587 : Plan := cut d6 (cut time (cut d2 (cut d8 (cut d3 (cut d5 (cut time (cut d9 (cut d6 (cut d8 p3577 W) W) W) p3550) (cut d6 p3527 p3444)) p244) W) p3420) (cut d2 (cut d8 (cut d3 (cut d5 p3093 p3033) p244) W) p2888)) (cut d5 p11 p10)
def p3611 : Plan := cut d5 p1512 p2427
def p3612 : Plan := cut d8 p3611 W
def p3615 : Plan := cut d3 p600 W
def p3634 : Plan := cut d0 (cut time (cut d4 p54 (cut d5 (cut d8 (cut d2 p137 p2427) W) p2421)) (cut d4 p46 (cut d5 (cut d8 (cut d2 (cut d6 p43 W) p1627) W) (cut d6 (cut d8 (cut d9 (cut d3 (cut time p13 p95) W) W) W) W)))) (cut time (cut d1 p2269 (cut d2 p3612 p3615)) (cut d1 p2063 (cut d2 p3612 p3317)))
def p3666 : Plan := cut d0 p3375 W
def p3673 : Plan := cut d9 (cut time (cut d3 (cut d8 (cut d6 (cut d9 p3295 p2769) W) p10) p3666) (cut d3 p3298 p3666)) (cut time (cut d5 (cut d7 (cut d9 p2323 p196) p1877) p200) (cut d5 (cut d7 (cut d9 p2323 p2159) (cut time p363 p363)) (cut d0 W p174)))
def p3675 : Plan := cut d8 (cut d6 p3673 (cut time (cut d0 W (cut d9 p1903 (cut d7 (cut d5 p176 p61) p1867))) (cut d0 W (cut d9 p1898 (cut d7 (cut d5 p2141 (cut time p59 p59)) p2309))))) (cut time (cut d0 W (cut d1 W (cut d9 p2327 (cut d5 p2298 (cut time p172 p355))))) (cut d0 W (cut d1 W (cut d9 p2526 (cut d5 (cut time p158 p502) (cut time p355 p355))))))
def p3677 : Plan := cut d5 p141 p17
def p3678 : Plan := cut d8 p3677 W
def p3679 : Plan := cut d2 p3678 p3615
def p3719 : Plan := cut d6 p2775 p2749
def p3720 : Plan := cut d8 p3719 W
def p3721 : Plan := cut d3 p3720 W
def p3727 : Plan := cut time p419 W
def p3740 : Plan := cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time (cut d3 (cut d8 (cut d6 p2775 p3727) W) W) p3721) p2774) W) W) W) (cut d3 (cut d8 (cut d6 (cut d9 (cut time p3721 p2778) p2774) W) W) W)) W) W) W) W
def p3746 : Plan := cut time p419 p419
def p3747 : Plan := cut d6 p2775 p3746
def p3748 : Plan := cut d8 p3747 W
def p3749 : Plan := cut d3 p3748 W
def p3750 : Plan := cut time p3749 p3749
def p3751 : Plan := cut d9 p3750 p2774
def p3752 : Plan := cut d6 p3751 W
def p3753 : Plan := cut d8 p3752 W
def p3754 : Plan := cut d3 p3753 W
def p3772 : Plan := cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d6 p3751 p2749) W) W) p3754) W) W) W) W) (cut d3 (cut d8 (cut d9 (cut d6 (cut time p3754 p3754) W) W) W) W)) W) W) W) W
def p3781 : Plan := cut d6 p3751 p3746
def p3782 : Plan := cut d8 p3781 W
def p3783 : Plan := cut d3 p3782 W
def p3789 : Plan := cut time p3783 p3783
def p3790 : Plan := cut d6 p3789 W
def p3791 : Plan := cut d9 p3790 W
def p3792 : Plan := cut d8 p3791 W
def p3793 : Plan := cut d3 p3792 W
def p3799 : Plan := cut d5 p50 W
def p3800 : Plan := cut time p3799 p419
def p3818 : Plan := cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time (cut d3 (cut d8 (cut d6 p2775 p3800) W) W) p3749) p2774) p3746) W) W) p3783) W) W) W) W) p3793) W) W) W) W
def p3823 : Plan := cut d3 (cut d8 (cut d6 (cut d9 (cut time p3818 (cut d3 (cut d8 (cut d9 (cut d6 (cut time p3793 (cut d3 (cut d8 (cut d9 (cut d6 (cut time p3783 (cut d3 (cut d8 (cut d6 p3751 p3727) W) W)) W) W) W) W)) W) W) W) W)) p2774) W) p10) W
def p3825 : Plan := cut d9 (cut time p3823 (cut d3 (cut d8 (cut d6 (cut d9 (cut time p3772 (cut d3 (cut d8 (cut d9 (cut d6 (cut time p3740 p3276) W) W) W) W)) p2774) W) p10) p3666)) (cut time (cut d5 (cut d7 p2378 p93) p9) (cut d5 (cut d7 (cut d9 p2327 (cut time p201 p195)) p174) p2124))
def p3827 : Plan := cut d8 (cut d6 p3825 (cut time (cut d0 W (cut d9 p16 (cut d7 (cut d5 p184 p10) p545))) (cut d0 W (cut d9 p792 (cut d7 (cut d5 (cut time p183 p175) p69) p1902))))) (cut time (cut d0 W (cut d1 W (cut d9 W (cut d5 p1760 p426)))) (cut d0 W (cut d1 W (cut d9 p1382 (cut d5 p159 p179)))))
def p3829 : Plan := cut time (cut d3 p3827 (cut d0 (cut time (cut d4 p2238 (cut d5 (cut d8 (cut d2 p23 p17) W) p221)) (cut d4 p144 (cut d5 (cut d8 (cut d2 p1396 p1541) W) p221))) (cut time (cut d1 p117 p3679) (cut d1 p28 p3679)))) (cut d3 p3675 p3634)
def p3833 : Plan := cut d3 (cut d8 (cut d9 (cut d6 p3829 (cut time (cut d0 (cut d5 W (cut d4 p1382 p456)) p16) (cut d0 (cut d5 p2690 (cut d4 p219 p1383)) p16))) (cut time (cut d0 (cut d5 (cut d2 p366 p13) p82) W) p3130)) p173) (cut d0 (cut time (cut d4 p14 (cut d5 p37 p32)) (cut d4 (cut d8 (cut d6 p183 W) W) p2589)) (cut time p2585 (cut d1 p31 p3104)))
def p3850 : Plan := cut time (cut d5 (cut d7 W (cut d4 (cut d8 p1382 W) p1382)) (cut d4 (cut d7 p1382 (cut d8 (cut time p16 p33) W)) (cut d0 p256 p1382))) (cut d5 (cut d7 p1382 (cut d4 (cut d8 p1400 W) p1382)) (cut d4 p3389 (cut d0 (cut d6 p97 W) p100)))
def p3851 : Plan := cut d7 p24 p2284
def p3852 : Plan := cut d5 p3851 W
def p3853 : Plan := cut d4 p38 p13
def p3854 : Plan := cut d7 p24 p3853
def p3855 : Plan := cut d5 p3854 W
def p3857 : Plan := cut d8 p244 p244
def p3858 : Plan := cut d7 p244 p3857
def p3865 : Plan := cut time p3855 p3855
def p3866 : Plan := cut d7 p2951 p3857
def p3867 : Plan := cut d8 p244 p2951
def p3868 : Plan := cut d7 p2951 p3867
def p3879 : Plan := cut d3 p2551 p2749
def p3880 : Plan := cut d8 p3879 W
def p3881 : Plan := cut time p3880 p3880
def p3882 : Plan := cut d9 p3881 W
def p3883 : Plan := cut d6 p3882 W
def p3884 : Plan := cut d3 p3883 W
def p3885 : Plan := cut d8 p3884 W
def p3901 : Plan := cut d3 p2551 p173
def p3902 : Plan := cut d8 p3901 W
def p3913 : Plan := cut time p3902 p3902
def p3914 : Plan := cut d9 p3913 W
def p3915 : Plan := cut d6 p3914 W
def p3916 : Plan := cut d3 p3915 W
def p3917 : Plan := cut d8 p3916 W
def p3925 : Plan := cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time p3917 p3917) p2749) W) W) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time p3902 p3880) W) W) W) W) p3885) W) W) W) W)) W) W
def p3928 : Plan := cut d9 p3913 p2749
def p3929 : Plan := cut d6 p3928 W
def p3930 : Plan := cut d3 p3929 W
def p3931 : Plan := cut d8 p3930 W
def p3937 : Plan := cut d3 p3929 p2749
def p3938 : Plan := cut d8 p3937 W
def p3949 : Plan := cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time p3938 p3938) p2749) W) W) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time p3931 p3931) p2749) W) W) W)) W) W) W) W) (cut d8 (cut d3 p3925 W) W)
def p3954 : Plan := cut time (cut d8 (cut d3 (cut d9 (cut d6 p3949 p2774) W) W) W) (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time p3885 p2848) W) W) W) W) p2853) W) W) W) W) p2858) p2749) W) W) W)
def p3961 : Plan := cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d6 (cut d9 p3954 p3401) W) W) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d9 (cut d6 p2859 p2749) W) W) W) p2863) p2878) W) W) W)) (cut time p3868 p3866)) p3865
def p3970 : Plan := cut d1 p13 p241
def p3974 : Plan := cut time p2889 p2889
def p3984 : Plan := cut d8 p25 W
def p4002 : Plan := cut time (cut d0 (cut d4 (cut d1 (cut d7 p3162 p3984) p125) p26) (cut d1 (cut d4 (cut d7 (cut d2 p1459 p2821) (cut d8 p1395 W)) (cut d2 p22 (cut time p60 p3431))) (cut d2 (cut d7 p48 p3974) p1382))) (cut d0 (cut d4 (cut d1 (cut d7 p1555 p3984) p25) (cut d5 p25 p2054)) (cut d1 (cut d4 (cut d7 (cut d2 p2894 p2901) p2900) (cut d2 p136 (cut time p3431 p3431))) (cut d2 (cut d7 p39 p3974) (cut time p16 p3428))))
def p4007 : Plan := cut d4 W p2774
def p4024 : Plan := cut d6 p2969 p10
def p4025 : Plan := cut d3 p4024 W
def p4026 : Plan := cut d8 p4025 W
def p4027 : Plan := cut d9 p4026 W
def p4028 : Plan := cut time p4027 p4027
def p4029 : Plan := cut d6 p4028 p10
def p4030 : Plan := cut d3 p4029 W
def p4031 : Plan := cut d8 p4030 W
def p4032 : Plan := cut d9 p4031 W
def p4038 : Plan := cut d1 p3480 p2985
def p4039 : Plan := cut d8 W p9
def p4040 : Plan := cut d1 p4039 p9
def p4051 : Plan := cut d3 (cut time (cut d9 (cut d8 (cut d6 (cut d3 (cut time (cut d9 (cut d8 (cut d3 p4029 p2749) W) W) p4032) (cut time p4040 p193)) p2749) W) p4038) (cut d9 (cut d8 (cut d6 (cut d3 (cut time p4032 p4032) p194) W) W) p3481)) p3502
def p4054 : Plan := cut d9 (cut d8 (cut d6 p4051 (cut time (cut d0 (cut d4 (cut d1 (cut d7 p39 (cut d8 p2749 W)) p16) p13) p3457) (cut d0 (cut d4 (cut d1 (cut d7 (cut time p38 p21) p37) p16) W) p3457))) (cut d1 p238 p10)) (cut d1 (cut d7 (cut d2 p3492 (cut time p376 p2997)) p4007) (cut d2 (cut d7 p3492 (cut time p571 p2993)) (cut time p1283 p1283)))
def p4065 : Plan := cut d8 p22 W
def p4066 : Plan := cut d7 p39 p4065
def p4067 : Plan := cut d1 p4066 p16
def p4068 : Plan := cut d4 p4067 p13
def p4069 : Plan := cut d0 p4068 p3457
def p4072 : Plan := cut time p244 p2951
def p4079 : Plan := cut d1 p1294 p33
def p4080 : Plan := cut d0 W p4079
def p4082 : Plan := cut time p4040 p4040
def p4083 : Plan := cut time p241 W
def p4095 : Plan := cut d2 p4072 p2950
def p4096 : Plan := cut d7 p4095 p238
def p4098 : Plan := cut time p4080 p4080
def p4099 : Plan := cut d3 p4024 p2749
def p4100 : Plan := cut d8 p4099 W
def p4101 : Plan := cut d9 p4100 W
def p4117 : Plan := cut d6 (cut d3 (cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time (cut d9 (cut d8 (cut d3 p4024 p4083) W) W) p4101) p10) p2935) W) W) (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4101 p4027) p10) p2935) W) W)) p4082) p4098
def p4121 : Plan := cut d3 (cut time (cut d9 (cut d8 p4117 W) (cut d1 p4096 W)) (cut d9 (cut d8 (cut d6 (cut d3 (cut time (cut d9 (cut d8 (cut d3 p4029 p2935) W) W) (cut d9 (cut d8 (cut d3 p4029 p4083) W) W)) p4082) (cut time p4080 W)) W) p4038)) (cut time (cut d1 (cut d8 p9 (cut d0 (cut d7 (cut d9 p2950 p4072) p238) W)) p1283) (cut d1 p3472 p1283))
def p4125 : Plan := cut time (cut d9 (cut d8 (cut d6 p4121 (cut time p4069 p4069)) (cut d1 p238 p426)) (cut d1 (cut d7 (cut d2 (cut time p2951 p3491) (cut time p376 p376)) p4007) (cut d2 (cut d7 p2952 (cut time p571 p571)) (cut time p9 p1283)))) p4054
def p4127 : Plan := cut d6 p2749 W
def p4128 : Plan := cut d0 p4127 p16
def p4129 : Plan := cut d9 p4127 W
def p4132 : Plan := cut d3 p2749 W
def p4133 : Plan := cut d0 p23 p4132
def p4138 : Plan := cut d7 p264 p14
def p4147 : Plan := cut d1 p37 p13
def p4148 : Plan := cut d7 p24 p4147
def p4149 : Plan := cut d2 p4148 W
def p4150 : Plan := cut time p4149 p4149
def p4151 : Plan := cut d3 p3561 p4150
def p4152 : Plan := cut d8 p4151 W
def p4153 : Plan := cut d6 p4152 W
def p4154 : Plan := cut d9 p4153 p3566
def p4161 : Plan := cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p4154 p4154) p3559) W) W) (cut d7 p1187 p1)) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p3570 p3570) p3559) W) W) p3566)) (cut time (cut d1 p4138 (cut d2 (cut d9 (cut d6 (cut time p16 W) W) W) p4133)) (cut d1 p3537 (cut d2 p4129 p4128)))
def p4165 : Plan := cut d0 p23 p141
def p4166 : Plan := cut d2 p1384 p4165
def p4167 : Plan := cut d1 p4138 p4166
def p4168 : Plan := cut time p4167 p4167
def p4169 : Plan := cut d7 p1187 p193
def p4170 : Plan := cut d9 p3046 p641
def p4171 : Plan := cut time p4170 p4170
def p4172 : Plan := cut d3 p4171 W
def p4173 : Plan := cut d8 p4172 W
def p4174 : Plan := cut d6 p4173 W
def p4175 : Plan := cut d9 p4174 p641
def p4181 : Plan := cut d7 p2 p1
def p4182 : Plan := cut d9 p4174 p4181
def p4193 : Plan := cut d9 p3041 p641
def p4194 : Plan := cut time p4193 p4193
def p4195 : Plan := cut d3 p4194 W
def p4196 : Plan := cut d8 p4195 W
def p4197 : Plan := cut d6 p4196 W
def p4198 : Plan := cut d9 p4197 p641
def p4214 : Plan := cut d9 p3036 p641
def p4220 : Plan := cut time p4214 p4214
def p4221 : Plan := cut d3 p4220 W
def p4222 : Plan := cut d8 p4221 W
def p4223 : Plan := cut d6 p4222 W
def p4224 : Plan := cut d9 p4223 p641
def p4235 : Plan := cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p4224 (cut d9 (cut d6 (cut d8 (cut d3 (cut time p4214 p3037) W) W) W) p641)) W) W) W) p641) p4198) W) W) W) p4181) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p4198 p4198) W) W) W) p4181)
def p4241 : Plan := cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p4235 p4150) W) W) p3566) (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p4198 p4170) W) W) W) p4181) p4182) p4150) W) W) p3566)) p3559
def p4245 : Plan := cut time (cut d9 (cut d6 (cut d8 p4241 W) W) p4169) (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p4182 p4175) p4150) W) W) p3566) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p4175 p3560) p4150) W) W) p3566)) p3559) W) W) p4169)
def p4254 : Plan := cut d2 (cut d8 (cut d3 (cut d5 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p4245 p4168) W) W) W) (cut d9 (cut d6 (cut d8 p4161 W) W) W)) (cut d6 p4125 p4002)) (cut d5 W (cut time p3970 W))) W) (cut d1 (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 p3961 W) (cut d7 p857 p238)) (cut d8 (cut d3 (cut d6 (cut d9 p2869 (cut time p3858 p3858)) (cut time p3855 p3852)) W) p3407)) p3850) p2820) W) W) p3833)
def p4258 : Plan := cut time p208 p2641
def p4266 : Plan := cut d2 p13 p13
def p4267 : Plan := cut d8 p4266 W
def p4268 : Plan := cut d5 p4267 p225
def p4273 : Plan := cut d0 W p21
def p4274 : Plan := cut time p4273 p4273
def p4275 : Plan := cut time p3799 p3799
def p4276 : Plan := cut d6 p2775 p4275
def p4277 : Plan := cut d8 p4276 W
def p4278 : Plan := cut d3 p4277 W
def p4279 : Plan := cut time p4278 p4278
def p4280 : Plan := cut d9 p4279 p2774
def p4281 : Plan := cut d6 p4280 p3746
def p4282 : Plan := cut d8 p4281 W
def p4283 : Plan := cut d3 p4282 W
def p4289 : Plan := cut d3 p2552 p9
def p4290 : Plan := cut time p4289 p4289
def p4291 : Plan := cut d9 p4290 p2774
def p4292 : Plan := cut d6 p4291 p4275
def p4293 : Plan := cut d8 p4292 W
def p4294 : Plan := cut d3 p4293 W
def p4306 : Plan := cut d6 (cut time (cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time p4294 p4294) p2774) p3800) W) W) p4283) W) W) W) W) (cut d3 (cut d8 (cut d9 (cut d6 (cut time p4283 p4283) W) W) W) W)) W
def p4310 : Plan := cut d3 p4293 p9
def p4316 : Plan := cut time p1414 p244
def p4327 : Plan := cut d6 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time (cut d3 (cut d8 (cut d6 (cut d9 p4290 p4316) p4275) W) p9) p4310) p2774) p4275) W) W) (cut d3 (cut d8 (cut d6 (cut d9 (cut time p4310 p4294) p2774) p4275) W) W)) W
def p4331 : Plan := cut d9 p4290 p2927
def p4332 : Plan := cut d6 p4331 p4275
def p4333 : Plan := cut d8 p4332 W
def p4334 : Plan := cut d3 p4333 p9
def p4335 : Plan := cut time p4334 p4334
def p4336 : Plan := cut d9 p4335 p2774
def p4337 : Plan := cut d6 p4336 p4275
def p4338 : Plan := cut d8 p4337 W
def p4339 : Plan := cut d3 p4338 W
def p4351 : Plan := cut d9 (cut time (cut d3 (cut d8 (cut d9 (cut d6 (cut time (cut d3 (cut d8 (cut d9 (cut d6 (cut time p4339 p4339) W) W) W) W) (cut d3 (cut d8 (cut d9 p4327 W) W) W)) W) W) W) W) (cut d3 (cut d8 (cut d9 p4306 W) W) W)) p2774
def p4355 : Plan := cut d9 p4335 p2927
def p4356 : Plan := cut d6 p4355 p4275
def p4357 : Plan := cut d8 p4356 W
def p4358 : Plan := cut d3 p4357 p9
def p4359 : Plan := cut time p4358 p4358
def p4360 : Plan := cut d6 p4359 W
def p4361 : Plan := cut d9 p4360 W
def p4362 : Plan := cut d8 p4361 W
def p4363 : Plan := cut d3 p4362 W
def p4369 : Plan := cut d3 p4362 p9
def p4370 : Plan := cut time p4369 p4369
def p4371 : Plan := cut d6 p4370 W
def p4372 : Plan := cut d9 p4371 W
def p4373 : Plan := cut d8 p4372 W
def p4374 : Plan := cut d3 p4373 W
def p4383 : Plan := cut d8 (cut d6 (cut d9 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time p4374 (cut d3 (cut d8 (cut d9 (cut d6 (cut time p4363 p4363) W) W) W) W)) p2774) W) W) W) (cut d3 (cut d8 (cut d6 p4351 W) p426) W)) p2774) p4274) p173
def p4390 : Plan := cut d3 p4373 p9
def p4404 : Plan := cut d8 (cut d6 (cut d9 (cut time (cut d3 (cut d8 (cut d6 (cut d9 (cut time p4390 p4390) p4316) p4274) W) p9) (cut d3 (cut d8 (cut d6 (cut d9 (cut time p4390 p4374) p2774) (cut time p4273 W)) W) p9)) p4316) (cut time p574 p574)) p10
def p4406 : Plan := cut time (cut d3 p4404 (cut d0 p4258 (cut time p2612 (cut d1 p37 p2584)))) (cut d3 p4383 (cut d0 (cut time (cut d4 p14 p4268) (cut d4 p2592 p4268)) (cut time p2585 (cut d1 p1291 (cut d2 (cut d8 (cut d5 p16 p13) W) p15)))))
def p4421 : Plan := cut time p172 W
def p4422 : Plan := cut d9 p3913 p3401
def p4423 : Plan := cut d6 p4422 W
def p4431 : Plan := cut d3 p4423 p173
def p4432 : Plan := cut d8 p4431 W
def p4433 : Plan := cut time p4432 p4432
def p4434 : Plan := cut d9 p4433 p3401
def p4435 : Plan := cut d6 p4434 W
def p4436 : Plan := cut d3 p4435 W
def p4437 : Plan := cut d8 p4436 W
def p4448 : Plan := cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time p4437 p4437) p2749) W) W) W) (cut d8 (cut d3 (cut d9 (cut d6 (cut time p4437 (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 p4423 p4421) W) (cut d8 (cut d3 (cut d6 (cut d9 p3913 p2878) W) p2749) W)) p3401) W) W) W)) W) W) W) W)
def p4453 : Plan := cut d5 p823 W
def p4454 : Plan := cut d0 p4453 p1
def p4455 : Plan := cut time p4454 p4454
def p4456 : Plan := cut d3 p2551 p4455
def p4457 : Plan := cut d8 p4456 W
def p4458 : Plan := cut time p4457 p4457
def p4459 : Plan := cut d9 p4458 p3401
def p4460 : Plan := cut d6 p4459 W
def p4461 : Plan := cut d3 p4460 p173
def p4462 : Plan := cut d8 p4461 W
def p4478 : Plan := cut d5 p823 p238
def p4479 : Plan := cut d0 p4478 p1
def p4480 : Plan := cut time p4479 p4454
def p4493 : Plan := cut time p4479 p4479
def p4494 : Plan := cut d3 p2551 p4493
def p4495 : Plan := cut d8 p4494 W
def p4496 : Plan := cut time p4495 p4495
def p4497 : Plan := cut d9 p4496 p3401
def p4498 : Plan := cut d6 p4497 W
def p4501 : Plan := cut time p4454 p172
def p4509 : Plan := cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 p4498 p4501) W) (cut d8 (cut d3 p4498 p173) W)) p3401) W) p4421) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 p2551 p4480) W) p4457) p3401) W) p173) W) p4462) p3401) W) p2749) W)
def p4514 : Plan := cut time (cut d8 (cut d3 (cut d9 (cut d6 p4509 p2749) W) W) W) (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4462 p4462) p3401) W) p2749) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4462 p4432) p3401) W) W) W)) p2749) W) W) W)
def p4524 : Plan := cut time p3409 p3409
def p4525 : Plan := cut d3 p4498 p4455
def p4526 : Plan := cut d8 p4525 W
def p4543 : Plan := cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 p4498 p4480) W) p4526) p3401) W) p173) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4526 p4526) p3401) W) p173) W)) p2774) W) W) W
def p4544 : Plan := cut d3 p4498 p4493
def p4545 : Plan := cut d8 p4544 W
def p4546 : Plan := cut time p4545 p4545
def p4547 : Plan := cut d9 p4546 p3401
def p4548 : Plan := cut d6 p4547 W
def p4549 : Plan := cut d3 p4548 p173
def p4550 : Plan := cut d8 p4549 W
def p4577 : Plan := cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 p4548 p4493) W) (cut d8 (cut d3 p4548 p4455) W)) p2774) W) p2749) W) (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 p4548 p4501) W) p4550) p2774) W) W) W)
def p4584 : Plan := cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d9 (cut d6 p4577 p2774) W) W) W) (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time p4550 p4550) p2774) W) W) W) p4543) p2774) W) W) W)) p4524) W
def p4588 : Plan := cut d9 (cut time (cut d8 (cut d3 p4584 W) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d9 (cut d6 p4514 p2774) W) W) W) (cut d8 (cut d3 (cut d9 (cut d6 p4448 p2774) W) W) W)) p3401) W) W) W)) (cut time p3866 p3868)
def p4594 : Plan := cut d5 p21 p13
def p4595 : Plan := cut d0 p4594 p16
def p4596 : Plan := cut time p4595 p4595
def p4597 : Plan := cut d7 p4596 W
def p4598 : Plan := cut d8 p4494 p4597
def p4604 : Plan := cut time p4598 p4598
def p4605 : Plan := cut d9 p4604 p3401
def p4606 : Plan := cut d6 p4605 W
def p4607 : Plan := cut d3 p4606 p4493
def p4608 : Plan := cut d8 p4607 W
def p4619 : Plan := cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4608 p4608) p3401) W) p4493) W) (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4608 (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4598 p4495) p3401) W) p4493) W)) p3401) W) p4493) W)
def p4624 : Plan := cut time p4453 p4453
def p4625 : Plan := cut d8 p4607 p4597
def p4631 : Plan := cut time p4625 p4625
def p4632 : Plan := cut d9 p4631 p3401
def p4633 : Plan := cut d6 p4632 W
def p4634 : Plan := cut d3 p4633 p4493
def p4635 : Plan := cut d8 p4634 W
def p4642 : Plan := cut d6 (cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time p4635 (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4625 p4608) p3401) W) p4493) W)) p2774) W) p4624) W) (cut d8 (cut d3 (cut d9 (cut d6 p4619 p2774) W) p2749) W)) p2774
def p4651 : Plan := cut d0 p4594 p146
def p4652 : Plan := cut time p4651 p4595
def p4653 : Plan := cut d7 p4652 W
def p4660 : Plan := cut time p4651 p4651
def p4661 : Plan := cut d7 p4660 W
def p4662 : Plan := cut d8 p4494 p4661
def p4663 : Plan := cut time p4662 p4662
def p4664 : Plan := cut d9 p4663 p3401
def p4665 : Plan := cut d6 p4664 W
def p4666 : Plan := cut d3 p4665 p4493
def p4667 : Plan := cut d8 p4666 p4597
def p4673 : Plan := cut time p4667 p4667
def p4674 : Plan := cut d9 p4673 p3401
def p4675 : Plan := cut d6 p4674 W
def p4676 : Plan := cut d3 p4675 p4493
def p4677 : Plan := cut d8 p4676 p4597
def p4682 : Plan := cut d8 (cut d3 (cut d9 (cut d6 (cut time p4677 (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4667 (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 p4494 p4653) p4598) p3401) W) p4493) p4597)) p3401) W) p4493) W)) p2774) W) p4624) W
def p4691 : Plan := cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time p4682 (cut d8 (cut d3 (cut d9 (cut d6 (cut time p4635 p4635) p2774) W) p4624) W)) p2774) W) W) W) (cut d8 (cut d3 (cut d9 p4642 W) W) W)) p4524) W) W
def p4698 : Plan := cut d0 p238 p1
def p4699 : Plan := cut d5 p823 p4698
def p4708 : Plan := cut d9 L p2749
def p4709 : Plan := cut d3 p4708 p4493
def p4710 : Plan := cut d8 p4709 p4661
def p4716 : Plan := cut time p4710 p4710
def p4717 : Plan := cut d9 p4716 p3401
def p4718 : Plan := cut d6 p4717 W
def p4719 : Plan := cut d3 p4718 p4493
def p4720 : Plan := cut d8 p4719 p4661
def p4726 : Plan := cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4720 (cut d8 (cut d3 (cut d6 (cut d9 (cut time p4710 p4662) p3401) W) p4493) p4661)) p3401) W) p4493) p4597) (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 p4666 p4661) (cut d8 p4666 p4653)) p3401) W) p4493) p4597)
def p4736 : Plan := cut time p4699 p4699
def p4737 : Plan := cut time p4720 p4720
def p4738 : Plan := cut d9 p4737 p3401
def p4739 : Plan := cut d6 p4738 W
def p4740 : Plan := cut d3 p4739 p4493
def p4741 : Plan := cut d8 p4740 p4597
def p4742 : Plan := cut time p4741 p4741
def p4743 : Plan := cut d6 p4742 p2774
def p4744 : Plan := cut d9 p4743 W
def p4745 : Plan := cut d3 p4744 p4736
def p4747 : Plan := cut d5 p21 p1388
def p4756 : Plan := cut time (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 p4745 (cut d7 (cut time p4747 p4747) W)) (cut d8 p4745 W)) p2774) W) p2749) W) (cut d8 (cut d3 (cut d9 (cut d6 (cut time (cut d8 (cut d3 (cut d9 (cut d6 p4726 p2774) W) (cut time p4699 p4453)) W) (cut d8 (cut d3 (cut d9 (cut d6 (cut time p4677 p4677) p2774) W) p4624) W)) p2774) W) W) W)
def p4766 : Plan := cut time (cut d8 (cut d3 (cut d6 (cut d9 (cut time (cut d8 (cut d3 (cut d6 (cut d9 p4756 p4524) p2749) W) W) (cut d8 p4691 W)) (cut time p3866 p3866)) (cut time p3852 p3855)) W) W) (cut d8 (cut d3 (cut d6 p4588 p3865) W) (cut d7 W p238))
def p4771 : Plan := cut d1 (cut d8 (cut d3 (cut d9 (cut d6 p4766 (cut time p244 (cut d5 W (cut d4 (cut d7 W p984) p241)))) p2820) W) W) (cut d3 (cut d8 (cut d9 (cut d6 p4406 (cut time p252 p438)) p2749) p179) (cut d0 p4258 (cut time p2639 (cut d1 p37 (cut d2 W p41)))))
def p4794 : Plan := cut d4 p3459 p13
def p4795 : Plan := cut d0 p4794 p3457
def p4812 : Plan := cut d3 p4024 p2935
def p4813 : Plan := cut d8 p4812 W
def p4814 : Plan := cut d9 p4813 W
def p4820 : Plan := cut d3 L p2749
def p4821 : Plan := cut d8 p4820 W
def p4822 : Plan := cut d9 p4821 W
def p4823 : Plan := cut time p4822 p4822
def p4824 : Plan := cut d3 p4823 W
def p4825 : Plan := cut d6 p4824 W
def p4826 : Plan := cut d8 p4825 W
def p4827 : Plan := cut d9 p4826 W
def p4828 : Plan := cut time p4827 p4827
def p4829 : Plan := cut d3 p4828 W
def p4830 : Plan := cut d6 p4829 W
def p4831 : Plan := cut d8 p4830 W
def p4832 : Plan := cut d9 p4831 W
def p4843 : Plan := cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4832 p2968) p10) p2935) W) W) p4814) p10) p2935) W) W) (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4814 p4814) p10) p2935) W) W)
def p4848 : Plan := cut d1 p37 p21
def p4849 : Plan := cut d6 p4848 W
def p4850 : Plan := cut d0 p4849 W
def p4852 : Plan := cut time p4832 p4832
def p4853 : Plan := cut d6 p4852 p10
def p4854 : Plan := cut d3 p4853 p2935
def p4855 : Plan := cut d8 p4854 W
def p4856 : Plan := cut d9 p4855 W
def p4862 : Plan := cut time p4850 p4850
def p4863 : Plan := cut d0 p1056 p1
def p4868 : Plan := cut time p4863 p4863
def p4869 : Plan := cut d3 L p4868
def p4870 : Plan := cut d8 p4869 W
def p4871 : Plan := cut d9 p4870 W
def p4877 : Plan := cut time p4871 p4871
def p4878 : Plan := cut d3 p4877 W
def p4879 : Plan := cut d6 p4878 W
def p4880 : Plan := cut d8 p4879 W
def p4881 : Plan := cut d9 p4880 W
def p4887 : Plan := cut time p4881 p4881
def p4888 : Plan := cut d3 p4887 W
def p4889 : Plan := cut d6 p4888 W
def p4890 : Plan := cut d8 p4889 W
def p4891 : Plan := cut d9 p4890 W
def p4895 : Plan := cut d8 (cut d3 (cut d6 (cut time p4891 (cut d9 (cut d8 (cut d6 (cut d3 (cut time p4881 (cut d9 (cut d8 (cut d6 (cut d3 (cut time p4871 (cut d9 (cut d8 (cut d3 L (cut time p4863 W)) W) W)) W) W) W) W)) W) W) W) W)) p10) p2935) W
def p4897 : Plan := cut time p2396 p2396
def p4908 : Plan := cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4891 p4891) p10) p4897) W) W) (cut d9 p4895 W)) p10) p4862) W) W) (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4856 p4856) p10) (cut time p4850 p241)) W) W)
def p4914 : Plan := cut d3 (cut time (cut d9 (cut d8 (cut d6 (cut d3 p4908 p4082) p4098) W) W) (cut d9 (cut d8 (cut d6 (cut d3 p4843 p4082) p4098) W) (cut d1 (cut d7 (cut d2 p2774 p2950) p238) W))) (cut time (cut d1 (cut d8 p9 (cut d0 (cut d7 (cut d9 (cut time W p238) p2774) p238) W)) p1283) (cut d1 (cut d8 p9 (cut d0 (cut d7 (cut d9 p2950 p2774) p238) W)) p1283))
def p4930 : Plan := cut d3 p4887 p2749
def p4931 : Plan := cut d6 p4930 W
def p4932 : Plan := cut d8 p4931 W
def p4933 : Plan := cut d9 p4932 W
def p4939 : Plan := cut d3 p4877 p2749
def p4940 : Plan := cut d6 p4939 W
def p4941 : Plan := cut d8 p4940 W
def p4942 : Plan := cut d9 p4941 W
def p4943 : Plan := cut time p4942 p4942
def p4944 : Plan := cut d3 p4943 p2749
def p4945 : Plan := cut d6 p4944 W
def p4946 : Plan := cut d8 p4945 W
def p4947 : Plan := cut d9 p4946 W
def p4958 : Plan := cut time p4947 p4947
def p4959 : Plan := cut d6 p4958 p10
def p4960 : Plan := cut d3 p4959 p4868
def p4961 : Plan := cut d8 p4960 W
def p4962 : Plan := cut d9 p4961 W
def p4968 : Plan := cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4962 p4962) p10) p4862) W) W) (cut d9 (cut d8 (cut d3 (cut d6 (cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4947 p4933) p10) p4868) W) W) (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4933 p4891) p10) p4897) W) W)) p10) p4862) W) W)
def p4974 : Plan := cut d6 p4848 p238
def p4976 : Plan := cut d4 p37 p21
def p4977 : Plan := cut d1 p4976 W
def p4978 : Plan := cut d0 p4974 p4977
def p4980 : Plan := cut d6 p4939 p2749
def p4981 : Plan := cut d8 p4980 W
def p4982 : Plan := cut d9 p4981 W
def p4983 : Plan := cut time p4982 p4982
def p4984 : Plan := cut d3 p4983 p2749
def p4985 : Plan := cut d6 p4984 W
def p4986 : Plan := cut d8 p4985 W
def p4987 : Plan := cut d9 p4986 W
def p4999 : Plan := cut d6 p668 p238
def p5000 : Plan := cut d0 p4999 p1
def p5001 : Plan := cut time p5000 p5000
def p5002 : Plan := cut d6 p4984 p2749
def p5003 : Plan := cut d8 p5002 W
def p5004 : Plan := cut d9 p5003 W
def p5005 : Plan := cut time p5004 p5004
def p5006 : Plan := cut d6 p5005 p10
def p5007 : Plan := cut d3 p5006 p5001
def p5008 : Plan := cut d8 p5007 W
def p5009 : Plan := cut d9 p5008 W
def p5015 : Plan := cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time p5009 p5009) p10) (cut time p4978 p4978)) W) W) (cut d9 (cut d8 (cut d3 (cut d6 (cut time (cut d9 (cut d8 (cut d3 (cut d6 (cut time p4987 p4987) p10) p4868) W) W) p4962) p10) (cut time p4978 (cut d0 p4974 W))) W) W)
def p5021 : Plan := cut d3 (cut time (cut d9 (cut d8 (cut d6 (cut d3 p5015 p194) (cut time W p4080)) W) W) (cut d9 (cut d8 (cut d6 (cut d3 p4968 (cut time p193 p4040)) p4098) W) W)) (cut time p2943 (cut d1 (cut d8 p9 (cut d0 (cut d7 p3467 p238) W)) p1283))
def p5025 : Plan := cut time (cut d9 (cut d8 (cut d6 p5021 (cut time (cut d0 W (cut d1 (cut d4 (cut d3 (cut d7 p123 p37) W) p16) p33)) p4795)) W) W) (cut d9 (cut d8 (cut d6 p4914 (cut time p4795 (cut d0 (cut d4 (cut d1 (cut d7 p22 (cut d8 p123 W)) p16) p13) p3457))) W) (cut d1 p4096 (cut d2 (cut d7 p4072 p2950) p426)))
def p5027 : Plan := cut d7 p24 p14
def p5028 : Plan := cut d1 p5027 p1389
def p5030 : Plan := cut time p4224 p4224
def p5031 : Plan := cut d3 p5030 W
def p5032 : Plan := cut d8 p5031 W
def p5033 : Plan := cut d6 p5032 W
def p5034 : Plan := cut d9 p5033 p641
def p5040 : Plan := cut d7 p2 p2639
def p5041 : Plan := cut d9 p5033 p5040
def p5052 : Plan := cut time p5041 p5041
def p5053 : Plan := cut d3 p5052 W
def p5054 : Plan := cut d8 p5053 W
def p5055 : Plan := cut d6 p5054 W
def p5056 : Plan := cut d9 p5055 p4181
def p5062 : Plan := cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5056 p5056) p4150) W) W) p3566) (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5041 p5034) W) W) W) p4181) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5034 p5034) W) W) W) p4181)) p4150) W) W) p3566)
def p5068 : Plan := cut d9 p4223 p5040
def p5074 : Plan := cut d9 p3036 p5040
def p5075 : Plan := cut time p5074 p5074
def p5076 : Plan := cut d3 p5075 W
def p5077 : Plan := cut d8 p5076 W
def p5078 : Plan := cut d6 p5077 W
def p5079 : Plan := cut d9 p5078 p5040
def p5090 : Plan := cut time p5079 p5079
def p5091 : Plan := cut d3 p5090 W
def p5092 : Plan := cut d8 p5091 W
def p5093 : Plan := cut d6 p5092 W
def p5094 : Plan := cut d9 p5093 p5040
def p5095 : Plan := cut time p5094 p5094
def p5096 : Plan := cut d3 p5095 W
def p5097 : Plan := cut d8 p5096 W
def p5098 : Plan := cut d6 p5097 W
def p5099 : Plan := cut d9 p5098 p5040
def p5101 : Plan := cut d3 (cut time p5099 (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5079 p5068) W) W) W) p5040) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5068 p4224) W) W) W) p5040)) W) W) W) p5040)) p4150
def p5105 : Plan := cut time p5099 p5099
def p5106 : Plan := cut d3 p5105 p4150
def p5107 : Plan := cut d8 p5106 W
def p5108 : Plan := cut d6 p5107 W
def p5109 : Plan := cut d9 p5108 p3566
def p5116 : Plan := cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5109 (cut d9 (cut d6 (cut d8 p5101 W) W) p3566)) (cut time p3558 p5028)) W) W) p4169) (cut d9 (cut d6 (cut d8 (cut d3 p5062 (cut time p5028 p5028)) W) W) p4169)) p4168
def p5143 : Plan := cut d7 p201 p2639
def p5144 : Plan := cut d2 p4148 p1
def p5145 : Plan := cut time p5144 p5144
def p5146 : Plan := cut d1 p823 W
def p5147 : Plan := cut d6 p2957 p5146
def p5148 : Plan := cut d9 p5147 p5040
def p5149 : Plan := cut time p5148 p5148
def p5150 : Plan := cut d3 p5149 W
def p5151 : Plan := cut d8 p5150 W
def p5152 : Plan := cut d6 p5151 W
def p5153 : Plan := cut d9 p5152 p5040
def p5159 : Plan := cut time p5153 p5153
def p5160 : Plan := cut d3 p5159 W
def p5161 : Plan := cut d8 p5160 W
def p5162 : Plan := cut d6 p5161 W
def p5163 : Plan := cut d9 p5162 p5040
def p5174 : Plan := cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5163 p5163) p2749) W) W) p5040) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5163 (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5153 p5079) W) W) W) p5040)) p2749) W) W) p5040)
def p5179 : Plan := cut d6 p5151 p5146
def p5180 : Plan := cut d9 p5179 p5040
def p5196 : Plan := cut d6 p4821 p5146
def p5197 : Plan := cut d9 p5196 p5040
def p5198 : Plan := cut time p5197 p5197
def p5199 : Plan := cut d3 p5198 p2749
def p5200 : Plan := cut d8 p5199 W
def p5201 : Plan := cut d6 p5200 p5146
def p5202 : Plan := cut d9 p5201 p5040
def p5203 : Plan := cut time p5202 p5202
def p5204 : Plan := cut d3 p5203 p2749
def p5205 : Plan := cut d8 p5204 W
def p5206 : Plan := cut d6 p5205 W
def p5207 : Plan := cut d9 p5206 p5040
def p5213 : Plan := cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5207 p5207) p2749) W) W) p5040) (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5180 p5180) W) W) W) p5040) (cut d9 (cut d6 (cut d8 (cut d3 (cut time p5180 p5153) W) W) W) p5040)) p2749) W) W) p5040)
def p5222 : Plan := cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p5213 p5145) W) W) p5143) (cut d9 (cut d6 (cut d8 (cut d3 p5174 p5145) W) W) p5143)) (cut time (cut d1 p3537 (cut d2 p21 p1388)) p3558)) W) W) p4169
def p5224 : Plan := cut d3 (cut time p5222 (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 (cut time (cut d9 (cut d6 (cut d8 (cut d3 p5095 p2749) W) W) p5040) p5099) p4150) W) W) p3566) p5109) p3559) W) W) p4169)) (cut time (cut d1 p5027 (cut d2 p24 p4128)) (cut d1 p4138 (cut d2 p4129 p4133)))
def p5229 : Plan := cut d5 (cut time (cut d9 (cut d6 (cut d8 p5224 W) W) (cut d7 p62 p1)) (cut d9 (cut d6 (cut d8 p5116 W) W) p641)) (cut d6 p5025 (cut time p9 (cut d0 (cut d4 (cut d1 p4066 p123) p115) (cut d1 (cut d4 (cut d7 (cut d2 p39 (cut time p37 p31)) p4065) W) W))))
def root : Plan := cut time (cut d3 (cut d6 (cut time (cut d2 (cut d8 (cut d3 p5229 (cut d5 p2749 (cut time (cut d1 p95 (cut d0 p82 (cut d2 p21 p16))) p3970))) W) p4771) p4254) (cut d5 p63 p173)) (cut d2 p2600 p1)) (cut d3 p3587 (cut d2 (cut d5 (cut time p5 p5) W) p1))
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
theorem shape :
    nodes root = 76319 ∧ tally 1 0 0 root = 36112 ∧
    tally 0 1 0 root = 2048 ∧ tally 0 0 1 root = 0 := by
  decide +kernel
#print axioms shape
end Replay.Lower

namespace Replay.Window
open Plan Split
def p1 : Plan := cut d1 W W
def p2 : Plan := cut d2 W W
def p8 : Plan := cut d0 W W
def p10 : Plan := cut d6 W W
def p11 : Plan := cut d8 p10 W
def p12 : Plan := cut d3 p11 W
def p13 : Plan := cut d3 W W
def p14 : Plan := cut d6 p13 W
def p18 : Plan := cut d9 W W
def p19 : Plan := cut d6 p18 W
def p20 : Plan := cut d9 p10 W
def p21 : Plan := cut d5 p20 p19
def p22 : Plan := cut d3 p21 W
def p23 : Plan := cut d8 p22 W
def p25 : Plan := cut d8 p13 W
def p26 : Plan := cut d6 p25 W
def p27 : Plan := cut d3 p10 W
def p31 : Plan := cut d8 W W
def p32 : Plan := cut d9 p31 W
def p33 : Plan := cut d3 p32 W
def p34 : Plan := cut d3 p31 W
def p35 : Plan := cut d9 p34 W
def p41 : Plan := cut d3 W p1
def p42 : Plan := cut d0 W p41
def p43 : Plan := cut d2 W p1
def p48 : Plan := cut d1 W p13
def p59 : Plan := cut d6 p31 W
def p60 : Plan := cut d5 p31 p59
def p62 : Plan := cut d6 p34 W
def p77 : Plan := cut d3 p19 W
def p78 : Plan := cut d9 p13 W
def p79 : Plan := cut d6 p78 W
def p83 : Plan := cut d3 p18 W
def p89 : Plan := cut d0 W p13
def p96 : Plan := cut d0 W p1
def p97 : Plan := cut d2 W p41
def p100 : Plan := cut d3 W p96
def p103 : Plan := cut d0 W p48
def p104 : Plan := cut d1 W p8
def p105 : Plan := cut d2 W p89
def p115 : Plan := cut d8 p78 W
def p117 : Plan := cut d8 p14 W
def p121 : Plan := cut d1 W p2
def p126 : Plan := cut d4 W W
def p127 : Plan := cut d6 p78 p126
def p129 : Plan := cut d0 p10 W
def p131 : Plan := cut d5 W W
def p139 : Plan := cut d9 B W
def p140 : Plan := cut d3 p139 W
def p141 : Plan := cut d8 p139 W
def p151 : Plan := cut d6 p140 W
def p152 : Plan := cut d8 p151 W
def p156 : Plan := cut d2 W B
def p159 : Plan := cut d0 W p156
def p160 : Plan := cut d0 W B
def p174 : Plan := cut d8 p18 W
def p188 : Plan := cut d9 (cut d6 (cut d3 (cut d8 (cut d9 (cut d6 (cut d3 W p160) (cut d0 W (cut d3 W B))) p160) p160) (cut d0 (cut d6 B W) B)) (cut d0 (cut d5 (cut d2 p174 W) p126) (cut d3 p131 B))) (cut d5 (cut d9 p160 (cut d7 p159 p160)) (cut d0 p127 (cut d2 p139 B)))
def p190 : Plan := cut d3 (cut d8 p188 (cut d4 (cut d1 W (cut d0 W (cut d9 B p156))) (cut d5 (cut d1 W (cut d9 p160 p159)) (cut d0 p10 (cut d1 W p156))))) (cut d0 (cut d4 p152 (cut d5 p152 (cut d6 p141 W))) (cut d3 (cut d8 (cut d6 (cut d2 (cut d9 (cut d8 (cut d3 B W) W) W) (cut d1 p141 p140)) W) p1) W))
def p194 : Plan := cut d3 (cut d8 (cut d9 (cut d6 p190 (cut d0 (cut d5 (cut d2 (cut d8 (cut d9 W p131) p131) W) p126) (cut d3 p131 p131))) (cut d5 p129 (cut d0 p127 (cut d2 p20 p10)))) (cut d4 p104 (cut d5 p104 (cut d0 p10 p121)))) (cut d0 (cut d4 p117 (cut d5 p117 (cut d6 p115 W))) p34)
def p199 : Plan := cut d7 p20 W
def p200 : Plan := cut d2 p199 W
def p204 : Plan := cut d7 p2 W
def p207 : Plan := cut d9 p14 W
def p210 : Plan := cut d9 p27 W
def p214 : Plan := cut d3 W p8
def p216 : Plan := cut d2 W p214
def p219 : Plan := cut d4 W p8
def p221 : Plan := cut d2 W p8
def p224 : Plan := cut d7 W W
def p225 : Plan := cut d4 p224 W
def p236 : Plan := cut d3 (cut d6 (cut d9 (cut d8 (cut d3 (cut d6 (cut d9 W p2) (cut d0 p126 (cut d2 W p13))) (cut d0 (cut d6 p83 p225) (cut d2 p19 p13))) W) (cut d7 p221 (cut d8 p8 p219))) (cut d0 p126 (cut d7 p216 (cut d8 p214 p8)))) (cut d0 (cut d6 (cut d7 p210 p27) p126) (cut d2 (cut d7 p207 (cut d6 p48 W)) p10))
def p248 : Plan := cut d7 p18 W
def p253 : Plan := cut d6 p83 W
def p256 : Plan := cut d9 p62 W
def p259 : Plan := cut d6 p13 p89
def p264 : Plan := cut d5 W p8
def p266 : Plan := cut d0 p19 p13
def p267 : Plan := cut d2 p207 p266
def p268 : Plan := cut d7 p267 W
def p283 : Plan := cut d9 (cut d6 (cut d8 (cut d3 (cut d9 p10 (cut d7 (cut d2 W (cut d6 p214 p89)) (cut d8 p259 p8))) (cut d2 (cut d7 (cut d9 p253 W) (cut d6 W p126)) (cut d0 (cut d6 p248 p126) p41))) p268) (cut d7 p264 W)) (cut d7 (cut d2 W (cut d6 p214 p42)) (cut d8 p259 p219))
def p288 : Plan := cut d3 (cut d9 (cut d6 (cut d8 (cut d3 p283 (cut d2 (cut d7 p256 (cut d4 (cut d1 W p83) p253)) (cut d0 (cut d4 (cut d7 p78 p48) p79) (cut d1 p248 p83)))) (cut d7 (cut d2 p20 (cut d0 p10 p13)) W)) W) (cut d7 p221 W)) (cut d2 (cut d7 p207 (cut d4 W p14)) W)
def p291 : Plan := cut d2 (cut d8 (cut d5 p288 (cut d3 (cut d6 (cut d9 (cut d8 p236 W) W) (cut d0 W p204)) (cut d0 (cut d6 (cut d7 p78 p13) W) p200))) W) (cut d3 (cut d8 (cut d9 (cut d6 p194 (cut d0 (cut d5 p2 W) W)) W) (cut d4 p1 (cut d5 W p96))) (cut d0 (cut d4 p31 p60) W))
def p311 : Plan := cut d5 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 p59 p2) (cut d2 p18 W)) W) W) p2) W) W) W) p2) (cut d6 (cut d9 (cut d8 (cut d3 (cut d6 (cut d9 (cut d8 (cut d3 (cut d6 p32 p219) W) W) W) W) W) W) W) W)
def p334 : Plan := cut d3 (cut d4 (cut d9 (cut d8 (cut d6 (cut d3 (cut d9 (cut d8 (cut d6 (cut d3 (cut d9 p11 W) W) W) W) W) W) W) W) W) (cut d6 (cut d9 (cut d8 (cut d3 (cut d6 (cut d9 (cut d8 (cut d3 (cut d6 p32 W) W) W) W) W) W) W) W) W)) W
def p363 : Plan := cut d5 (cut d9 (cut d3 (cut d8 (cut d6 (cut d9 (cut d3 (cut d8 (cut d6 (cut d9 p12 W) W) W) W) W) W) W) W) W) (cut d4 (cut d3 (cut d8 (cut d9 (cut d6 (cut d3 (cut d8 (cut d9 (cut d6 (cut d3 p174 W) W) W) W) W) W) W) W) W) (cut d6 (cut d3 (cut d9 (cut d8 (cut d6 (cut d3 (cut d9 (cut d8 (cut d6 p33 W) W) W) W) W) W) W) W) W))
def p406 : Plan := cut d9 (cut d3 W (cut d1 W (cut d2 W (cut d0 W (cut d3 W (cut d1 W (cut d0 W (cut d2 W (cut d3 W p104))))))))) (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut d2 W (cut d1 W (cut d0 W (cut d3 W (cut d2 W (cut d1 W p89))))))))))
def p407 : Plan := cut d5 p406 (cut d3 W (cut d4 (cut d1 W (cut d2 W (cut d0 W (cut d3 W (cut d1 W (cut d2 W (cut d0 W (cut d3 W p121)))))))) (cut d0 W (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut d2 W (cut d1 W (cut d0 W (cut d3 W p43)))))))))))
def p410 : Plan := cut d3 W p2
def p411 : Plan := cut d1 W p410
def p412 : Plan := cut d0 W p411
def p413 : Plan := cut d2 W p412
def p432 : Plan := cut d2 W p100
def p433 : Plan := cut d1 W p432
def p434 : Plan := cut d0 W p433
def p435 : Plan := cut d3 W p434
def p442 : Plan := cut d5 (cut d7 (cut d2 W (cut d3 W (cut d1 W (cut d0 W (cut d2 W p435))))) (cut d1 W (cut d3 W (cut d2 W (cut d0 W (cut d1 W (cut d3 W (cut d0 W (cut d2 W (cut d1 W (cut d3 W (cut d0 W p2)))))))))))) (cut d1 W (cut d0 W (cut d3 W (cut d2 W (cut d1 W (cut d0 W (cut d3 W p413)))))))
def p443 : Plan := cut d0 W p121
def p444 : Plan := cut d3 W p443
def p485 : Plan := cut d7 (cut d9 (cut d3 W (cut d0 W (cut d2 W (cut d1 W p435)))) (cut d2 W (cut d0 W (cut d3 W (cut d1 W (cut d2 W (cut d0 W (cut d1 W (cut d3 W (cut d2 W p103)))))))))) (cut d3 W (cut d1 W (cut d0 W (cut d2 W (cut d3 W (cut d1 W (cut d0 W (cut d2 W (cut d1 W p214)))))))))
def p496 : Plan := cut d6 (cut d9 (cut d3 W (cut d0 W (cut d2 W (cut d1 W (cut d3 W (cut d0 W (cut d2 W (cut d1 W p444)))))))) (cut d5 p485 (cut d0 W (cut d3 W (cut d1 W (cut d2 W (cut d0 W (cut d3 W (cut d1 W p413))))))))) (cut d0 W (cut d9 (cut d3 W (cut d1 W (cut d0 W (cut d2 W (cut d3 W (cut d1 W (cut d0 W (cut d2 W p444)))))))) p442))
def p500 : Plan := cut d6 (cut d9 (cut d3 (cut d8 p496 (cut d0 W (cut d1 W p407))) (cut d0 (cut d6 (cut d8 (cut d2 p363 p334) W) W) (cut d1 (cut d8 (cut d3 p311 W) W) p291))) (cut d5 (cut d9 p48 (cut d7 p105 p104)) p103)) (cut d0 W (cut d9 p100 (cut d5 (cut d7 p97 p48) p96)))
def p502 : Plan := cut d3 (cut d8 p500 (cut d0 W (cut d1 W (cut d5 (cut d9 p41 (cut d2 W p48)) (cut d4 p41 p89))))) (cut d0 (cut d4 (cut d8 (cut d6 (cut d2 p78 p83) W) W) (cut d5 (cut d8 (cut d2 p79 p77) W) (cut d6 (cut d8 (cut d3 p20 W) W) W))) (cut d1 p23 (cut d2 (cut d8 (cut d3 (cut d5 p18 p10) W) W) (cut d3 (cut d8 p20 W) W))))
def p503 : Plan := cut d9 p117 W
def p521 : Plan := cut d8 (cut d5 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 W p204) p200) p268) W) (cut d7 p105 (cut d8 p8 W))) (cut d2 (cut d7 p256 (cut d6 W (cut d4 p1 W))) (cut d0 (cut d6 W p225) p41))) (cut d6 (cut d3 p503 W) W)) W
def p541 : Plan := cut d8 p253 W
def p542 : Plan := cut d9 p541 W
def p543 : Plan := cut d3 p542 W
def p545 : Plan := cut d8 p79 W
def p546 : Plan := cut d3 p545 W
def p547 : Plan := cut d9 p546 W
def p556 : Plan := cut d0 (cut d4 (cut d8 (cut d6 (cut d2 p547 p543) W) W) (cut d5 (cut d8 (cut d2 (cut d6 p547 W) (cut d6 p543 W)) W) (cut d6 (cut d8 (cut d9 (cut d3 (cut d6 (cut d8 p210 W) W) W) W) W) W))) (cut d1 (cut d8 (cut d3 (cut d5 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 p10 p2) W) W) W) p2) (cut d6 (cut d9 (cut d8 p77 W) W) W)) W) W) (cut d2 p521 p502))
def p557 : Plan := cut d2 W p96
def p561 : Plan := cut d2 W p104
def p587 : Plan := cut d0 W p97
def p611 : Plan := cut d9 L W
def p631 : Plan := cut d6 (cut d9 (cut d3 (cut d8 (cut d9 (cut d6 (cut d3 (cut d8 (cut d9 (cut d6 (cut d3 (cut d8 (cut d6 (cut d9 (cut d3 (cut d8 (cut d6 (cut d9 (cut d3 (cut d8 p611 W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W
def p634 : Plan := cut d9 (cut d3 (cut d8 p631 p8) (cut d0 (cut d5 p31 p10) p121)) (cut d5 (cut d7 (cut d9 (cut d3 W (cut d0 W (cut d2 W (cut d1 W p100)))) (cut d2 W (cut d0 W (cut d3 W (cut d1 W p557))))) (cut d1 W (cut d3 W p587))) (cut d0 W (cut d1 W (cut d3 W p105))))
def p635 : Plan := cut d6 p634 (cut d0 W (cut d9 (cut d3 W (cut d1 W p587)) (cut d7 (cut d5 (cut d2 W (cut d3 W (cut d1 W (cut d0 W p216)))) (cut d0 W (cut d3 p126 (cut d1 W (cut d2 W (cut d0 W p410)))))) (cut d1 W (cut d0 W (cut d3 W p561))))))
def p638 : Plan := cut d6 (cut d3 (cut d8 p635 (cut d0 W (cut d1 W (cut d9 (cut d3 W (cut d0 W (cut d1 W p216))) (cut d5 (cut d2 W (cut d1 W (cut d3 W (cut d0 W p561)))) (cut d0 W (cut d1 W (cut d3 W p557)))))))) p556) (cut d0 (cut d5 (cut d2 p31 p34) (cut d4 p12 p62)) (cut d3 p60 (cut d5 p1 W)))
def p641 : Plan := cut d3 (cut d8 (cut d9 p638 (cut d0 (cut d5 (cut d2 (cut d7 p18 p10) p10) p19) (cut d5 (cut d7 W (cut d6 p48 p1)) (cut d6 (cut d9 p48 p1) W)))) (cut d0 W (cut d1 W (cut d5 (cut d9 p41 p43) p42)))) (cut d0 (cut d4 (cut d8 (cut d6 (cut d2 p35 p33) W) W) (cut d5 (cut d8 (cut d2 p10 p27) W) p26)) (cut d1 p23 (cut d2 (cut d8 (cut d5 W p14) W) p12)))
def p642 : Plan := cut d5 W p10
def p645 : Plan := cut d8 p27 W
def p646 : Plan := cut d3 p59 W
def p651 : Plan := cut d8 p83 W
def p674 : Plan := cut d6 (cut d9 (cut d8 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d6 (cut d9 (cut d8 (cut d3 (cut d6 (cut d9 (cut d8 (cut d3 p611 W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W
def p683 : Plan := cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d6 (cut d9 (cut d8 (cut d3 p674 W) W) W) W) W) W) (cut d5 (cut d7 p83 (cut d4 p651 (cut d3 (cut d5 p18 p31) W))) (cut d4 (cut d7 p646 p645) (cut d0 p26 p12)))) (cut d7 p642 p10)) W
def p689 : Plan := cut d9 p25 W
def p700 : Plan := cut d9 p59 W
def p706 : Plan := cut d0 (cut d4 (cut d1 (cut d7 p503 (cut d8 p207 W)) p700) (cut d5 p700 (cut d6 p689 W))) (cut d1 (cut d4 (cut d7 (cut d2 (cut d9 p645 W) p651) p115) (cut d2 p35 (cut d0 p32 p33))) (cut d2 (cut d7 p689 (cut d4 p115 p78)) (cut d3 (cut d4 p174 p18) W)))
def p711 : Plan := cut d4 W p129
def p712 : Plan := cut d5 W p711
def p728 : Plan := cut d3 L W
def p729 : Plan := cut d8 p728 W
def p749 : Plan := cut d8 (cut d6 (cut d3 (cut d9 (cut d8 (cut d3 (cut d6 (cut d9 (cut d8 (cut d3 (cut d6 (cut d9 (cut d8 (cut d6 (cut d3 (cut d9 (cut d8 (cut d6 (cut d3 (cut d9 p729 W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W
def p754 : Plan := cut d9 (cut d8 (cut d6 (cut d3 (cut d9 p749 W) (cut d1 (cut d8 p8 p8) (cut d0 p126 W))) (cut d0 W (cut d1 (cut d4 p13 p13) p646))) (cut d1 W p129)) (cut d1 (cut d7 (cut d2 p712 (cut d4 W (cut d0 p642 W))) (cut d4 W p264)) (cut d2 (cut d7 p712 (cut d4 W (cut d5 W p129))) (cut d0 (cut d4 W p131) W)))
def p775 : Plan := cut d8 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 (cut d6 p729 W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W) W
def root : Plan := cut d3 (cut d6 (cut d2 (cut d8 (cut d3 (cut d5 (cut d9 (cut d6 (cut d8 (cut d3 (cut d9 (cut d6 p775 W) W) W) W) W) W) (cut d6 p754 p706)) p131) W) (cut d1 (cut d8 p683 W) p641)) (cut d5 p2 p8)) (cut d2 (cut d5 (cut d9 W (cut d1 (cut d8 W p2) W)) W) p1)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
theorem shape :
    nodes root = 2509 ∧ tally 1 0 0 root = 1228 ∧
    tally 0 1 0 root = 4 ∧ tally 0 0 1 root = 23 := by
  decide +kernel
#print axioms shape
end Replay.Window


namespace Replay
abbrev I := Fin 5
abbrev Mat := I → I → Nat

def pair : Split → I × I
  | .d0 => (0,1)
  | .d1 => (0,2)
  | .d2 => (0,3)
  | .d3 => (0,4)
  | .d4 => (1,2)
  | .d5 => (1,3)
  | .d6 => (1,4)
  | .d7 => (2,3)
  | .d8 => (2,4)
  | .d9 => (3,4)
  | .time => (0,1)

def origin : Mat := fun j i => 60 + if i.val ≤ j.val then 1620 / (j.val+1) else 0

def half (V : Mat) (i j : I) : Mat :=
  fun k t => if k = i then V i t + V j t else 2 * V k t

def five (p : I → Bool) := p 0 && p 1 && p 2 && p 3 && p 4
def fits (f : I → Nat) (V : Mat) := five fun k => five fun i => five fun j =>
  decide (100 * V k i * f j ≤ 101 * V k j * f i)
def flat : I → Nat := fun _ => 1
def bias : I → Nat := fun i => if i=0 then 1384 else 779

def timed : Split → Bool
  | .time => true
  | _ => false

def geometry (allow : Bool) : Plan → Mat → Bool
  | .W, _ => true
  | .L, V => fits flat V
  | .B, V => allow && fits bias V
  | .cut op x y, V => if timed op then geometry allow x V && geometry allow y V
    else geometry allow x (half V (pair op).1 (pair op).2) &&
        geometry allow y (half V (pair op).2 (pair op).1)

end Replay


namespace Replay
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
theorem windowFits : geometry true Window.root origin = true := by decide +kernel
#print axioms windowFits
theorem lowerFits : geometry false Lower.root origin = true := by decide +kernel
#print axioms lowerFits
end Replay


noncomputable section
namespace Replay
open Cell Transition
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

def Represents (V : Simplex) (M : Mat) :=
  ∃ D : ℝ, 0<D ∧ ∀ k i : I, V k i = (M k i:ℝ)/D

lemma start : Represents Cell.root origin := by
  refine ⟨1920,by norm_num,fun k i => ?_⟩
  have e : ((1620 / (k.val+1) : ℕ):ℝ) = 1620 / ((k.val:ℝ)+1) := by
    rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 by unfold I at k; omega)
      with e|e|e|e|e <;> norm_num [e]
  unfold Cell.root origin
  split
  · rw [Nat.cast_add,e]; push_cast; field_simp; ring
  norm_num

lemma halved {V : Simplex} {M : Mat} (v : Represents V M) (i j : I) :
    Represents (halfCell V i j) (half M i j) := by
  obtain ⟨D,p,h⟩ := v
  refine ⟨2*D,by positivity,fun k t => ?_⟩
  unfold halfCell half
  split <;> simp only [h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring

lemma posHalf {V : Simplex} (p : Set.range V ⊆ positive) (i j : I) :
    Set.range (halfCell V i j) ⊆ positive := by
  rintro _ ⟨k,rfl⟩ t
  have h (a : I) : 0 < V a t := p ⟨a,rfl⟩ t
  unfold halfCell
  split
  · exact div_pos (add_pos (h _) (h _)) (by norm_num)
  exact h _

lemma unpack {f : I → Bool} (h : five f = true) (i : I) : f i = true := by
  simp only [five,Bool.and_eq_true] at h
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by
    have h : i.val < 5 := i.isLt
    simp only [Fin.ext_iff]; norm_num; omega)
    with e|e|e|e|e <;> subst i
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  exact h.2

lemma toBall {V : Simplex} {M : Mat} (v : Represents V M) {b : Point}
    {f : I → Nat} {d : ℝ} (pd : 0<d) (pf : ∀ i, 0<f i)
    (eq : ∀ i, b i = (f i:ℝ)/d) (h : fits f M = true) (k : I) : V k ∈ ball b := by
  obtain ⟨D,p,g⟩ := v
  intro i j
  have e : 100*M k i*f j ≤ 101*M k j*f i :=
    of_decide_eq_true (unpack (unpack (unpack h k) i) j)
  have er : 100*(M k i:ℝ)*f j ≤ 101*(M k j:ℝ)*f i := by exact_mod_cast e
  have fi : 0<(f i:ℝ) := by exact_mod_cast pf i
  have fj : 0<(f j:ℝ) := by exact_mod_cast pf j
  rw [g,g,eq,eq]
  field_simp
  linarith only [er]

def Price (V : Simplex) (l h : ℝ) :=
  ∃ w : Atom → ℝ, Weights (Direct.outcomes (Fin 5) 4) w ∧
    ∀ q ∈ Set.range V, ∀ a ∈ ({l,h} : Set ℝ),
      Real.log (Direct.powerSum a (List.replicate 4 u)) <
        line (Direct.outcomes (Fin 5) 4) w (Rounding.multinomial 4 q) a

/-- Only the weighted terminal regions have outstanding inequalities. -/
def Prices : Plan → Simplex → ℝ → ℝ → Prop
  | .W, V, l, h => Price V l h
  | .L, _, _, _ => True
  | .B, _, _, _ => True
  | .cut op x y, V, l, h =>
    if timed op then Prices x V l ((l+h)/2) ∧ Prices y V ((l+h)/2) h
    else Prices x (halfCell V (pair op).1 (pair op).2) l h ∧
      Prices y (halfCell V (pair op).2 (pair op).1) l h

lemma distinct (op : Split) : (pair op).1 ≠ (pair op).2 := by
  cases op <;> decide

theorem assemble {V : Simplex} {M : Mat} {l h : ℝ} {b : Bool} {C : Set Point}
    (keep : ball u ⊆ C) (also : b = true → ball r ⊆ C)
    (t : Plan) (v : Represents V M) (p : Set.range V ⊆ positive)
    (ok : geometry b t M = true) (paid : Prices t V l h) :
    Certified 4 u C V l h := by
  induction t generalizing V M l h with
  | W =>
    rw [Prices] at paid
    obtain ⟨w,hv,hw⟩ := paid
    exact .weighted w hv p hw
  | L =>
    rw [geometry] at ok
    exact .neighborhood u keep (toBall v (d:=5) (by norm_num) (fun _ => by norm_num [flat])
      (by rw [u,FourFive.uniformInput]; intro; norm_num [flat]) ok)
  | B =>
    rw [geometry,Bool.and_eq_true] at ok
    refine .neighborhood r (also ok.1) (toBall v (d:=4500) (by norm_num) ?_ ?_ ok.2)
    · intro i; unfold bias; split <;> decide
    intro i
    by_cases e : i=0
    · subst i; norm_num [refZero,bias]
    norm_num [refAt i e,bias,e]
  | cut op x y ihx ihy =>
    rw [geometry] at ok
    rw [Prices] at paid
    by_cases e : timed op = true
    · rw [ite_eq_left e,Bool.and_eq_true] at ok
      rw [ite_eq_left e] at paid
      exact .time (ihx v p ok.1 paid.1) (ihy v p ok.2 paid.2)
    rw [ite_eq_right e,Bool.and_eq_true] at ok
    rw [ite_eq_right e] at paid
    exact .edge (distinct op) (ihx (halved v _ _) (posHalf p _ _) ok.1 paid.1)
      (ihy (halved v _ _) (posHalf p _ _) ok.2 paid.2)

lemma rootPositive : Set.range Cell.root ⊆ positive := by
  rintro _ ⟨j,rfl⟩ i
  unfold Cell.root
  split <;> positivity

#print axioms assemble
end Replay
end


noncomputable section
namespace Replay
open Cell Transition FourFive
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

/-- The two inequalities at each of five vertices of every weighted leaf.
The spatial and order splits are fixed by the concrete preorder streams. -/
structure Weighted : Prop where
  lower : Prices Lower.root Cell.root 4.45 left
  window : Prices Replay.Window.root Cell.root left right

theorem trees (w : Weighted) :
    Certified 4 u (ball u) Cell.root 4.45 left ∧
    Certified 4 u (ball u ∪ ball r) Cell.root left right :=
  ⟨assemble (fun _ h => h) (by intro e; contradiction)
    Lower.root start rootPositive lowerFits w.lower,
   assemble (fun _ h => Or.inl h) (fun _ _ h => Or.inr h)
    Replay.Window.root start rootPositive windowFits w.window⟩

theorem regions (w : Weighted) (U : ∀ a : ℝ, 4.45≤a → a≤right → Tangents a u)
    (R : ∀ a : ℝ, Transition.Window a → Tangents a r) : Regions :=
  ⟨fun a ha hi p lp _ ne => LowFive.smoothing a ha hi p lp ne,
    (trees w).1,(trees w).2,U,R⟩

#print axioms trees
#print axioms regions
end Replay
end

noncomputable section
namespace Support45
open Real Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

lemma near {x : ℝ} (h : |x|≤1/50) : |exp x-1| ≤ (50/49)*|x| := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have t := add_one_le_exp (-x)
  rw [exp_neg] at t
  have k := (le_inv_comm₀ (by linarith : 0< -x+1) (exp_pos x)).mp t
  rw [← one_div] at k
  have hx := (le_div_iff₀ (show 0< -x+1 by linarith)).mp k
  apply abs_le.mpr
  constructor
  · linarith [add_one_le_exp x,neg_le_abs x,abs_nonneg x]
  by_cases e : 0≤x
  · rw [abs_of_nonneg e]
    linarith only [e,r,hx,mul_nonneg e (sub_nonneg.mpr r),
      mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr (show 1≤exp x by linarith [add_one_le_exp x]))]
  exact le_trans (sub_nonpos.mpr (exp_le_one_iff.mpr (le_of_not_ge e))) (by positivity)

lemma expSmall {x : ℝ} (h : |x|≤1/50) : exp x ≤ 1+x+11/20*x^2 := by
  have base (y : ℝ) (hy : |y|≤1/50) : exp y ≤ 1+y+2*y^2 := by
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add,add_neg_cancel,exp_zero] at a
    have b := (le_abs_self (y*(exp y-1))).trans_eq (abs_mul _ _)
    have c := mul_le_mul_of_nonneg_left (near hy) (abs_nonneg y)
    rw [← mul_assoc] at c
    have g : |y| * |y|=y^2 := by rw [← sq,sq_abs]
    linarith only [a,b,c,g,sq_nonneg y]
  have step (c : ℝ) (e : ∀ y : ℝ, |y|≤1/50 → exp y ≤ 1+y+c*y^2)
      (y : ℝ) (hy : |y|≤1/50) : exp y ≤ 1+y+(c/2+261/1000)*y^2 := by
    have s : |y/2|≤1/50 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (near s) 2
    rw [sq_abs,mul_pow,sq_abs] at h2
    have f : (exp (y/2))^2=exp y := by rw [sq,← exp_add]; ring_nf
    linarith only [e (y/2) s,h2,f,sq_nonneg y]
  have v := step _ (step _ (step _ (step _ (step _ (step 2 base))))) x h
  linarith only [v,sq_nonneg x]

lemma bernoulli {p D : ℝ} (lo : 3/10≤p) (hi : p≤31/100) (small : |D|≤1/50) :
    log (1-p+p*exp D) ≤ p*D + D^2/8 := by
  have pp : 0<p := by linarith
  have qp : 0<1-p := by linarith
  have a := expSmall (x:= -p*D) (by
    rw [abs_mul,abs_neg,abs_of_pos pp]
    exact (mul_le_of_le_one_left (abs_nonneg D) (by linarith)).trans small)
  have b := expSmall (x:=(1-p)*D) (by
    rw [abs_mul,abs_of_pos qp]
    exact (mul_le_of_le_one_left (abs_nonneg D) (by linarith)).trans small)
  have eq : exp (-(p*D))*(1-p+p*exp D) =
      (1-p)*exp (-p*D)+p*exp ((1-p)*D) := by
    rw [show (1-p)*D = -p*D+D by ring,exp_add,neg_mul]
    ring
  have h := log_le_sub_one_of_pos (show 0<exp (-(p*D))*(1-p+p*exp D) by positivity)
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,eq] at h
  have cap : p*(1-p) ≤ 9/40 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1-p-31/100 by linarith)]
  linarith only [h,mul_le_mul_of_nonneg_left a qp.le,mul_le_mul_of_nonneg_left b pp.le,
    mul_le_mul_of_nonneg_right cap (sq_nonneg D),sq_nonneg D]


lemma expLower {j : ℕ} (hj : j≤4) {a D μ : ℝ} (pa : 13.6≤a) (ha : a≤14)
    (m : 1.22≤μ) (n : μ≤1.24) (sm : |D|≤1/50) :
    1+31/4*D^2 + (a*D+(a*D)^2/4*(3-2*μ))*((j:ℝ)-μ) ≤ exp (a*D*((j:ℝ)-μ)) := by
  norm_num at m n pa
  have d : |(j:ℝ)-μ|≤4 := by
    have b : (j:ℝ)≤4 := by exact_mod_cast hj
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith⟩
  have bd : |a*D*((j:ℝ)-μ)|≤2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0<a)]
    exact (mul_le_mul (mul_le_mul ha sm (abs_nonneg _) (by norm_num)) d
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  let x := a*D*((j:ℝ)-μ)
  have e := pow_le_pow_left₀ (by dsimp [x]; linarith [(abs_le.mp bd).1] : 0≤x/2+1)
    (add_one_le_exp (x/2)) 2
  rw [sq (exp _),← exp_add,show x/2+x/2=x by ring] at e
  have integer : 0 ≤ ((j:ℝ)-1)*(j-2) := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with h|h|h|h|h <;> norm_num [h]
  have var : 17/100 ≤ (μ-1)*(2-μ) := by
    nlinarith [mul_nonneg (show 0≤μ-122/100 by linarith) (show 0≤3-μ-122/100 by linarith)]
  have good : 31 ≤ a^2*((μ-1)*(2-μ)) := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) pa 2) var (by norm_num) (sq_nonneg _)
    linarith only [h]
  unfold x at e
  linarith only [e,mul_le_mul_of_nonneg_right good (sq_nonneg D),
    mul_nonneg (sq_nonneg (a*D)) integer]

lemma logLower {D : ℝ} (sm : |D|≤1/50) :
    15/2*D^2 ≤ log (1+31/4*D^2) := by
  have p : 0<1+31/4*D^2 := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv,← one_div] at h
  have q : 1/(1+31/4*D^2) ≤ 1-15/2*D^2 := by
    rw [div_le_iff₀ p]
    have k := pow_le_pow_left₀ (abs_nonneg D) sm 2
    rw [sq_abs] at k
    linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg D),sq_nonneg D]
  linarith only [h,q]

lemma tiltLower {T : Type} (s : Finset T) (p q : T → ℝ) (j : T → ℕ)
    (pos : ∀ i ∈ s, 0<p i) (count : ∀ i ∈ s, j i ≤ 4)
    (sum : 0<∑ i ∈ s, p i) {a D μ L : ℝ} (pa : 13.6≤a) (ha : a≤14)
    (m : 1.22≤μ) (n : μ≤1.24) (sm : |D|≤1/50)
    (mean : (∑ i ∈ s, p i*(j i:ℝ)) = (∑ i ∈ s, p i)*μ)
    (eq : ∀ i ∈ s, q i = p i * exp (a*(4*L+(j i:ℝ)*D))) :
    log (∑ i ∈ s, p i) + a*(4*L+μ*D)+15/2*D^2 ≤ log (∑ i ∈ s, q i) := by
  let C := a*D+(a*D)^2/4*(3-2*μ)
  let E := exp (a*(4*L+μ*D))
  have pe : 0<E := exp_pos _
  have row (i : T) (hi : i ∈ s) :
      (p i*(1+31/4*D^2) + (p i*(j i:ℝ)-p i*μ)*C)*E ≤ q i := by
    rw [eq i hi, show a*(4*L+(j i:ℝ)*D) = a*D*((j i:ℝ)-μ)+a*(4*L+μ*D) by ring,
      exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pe.le
    unfold C
    linarith only [mul_le_mul_of_nonneg_left (expLower (count i hi) pa ha m n sm) (pos i hi).le]
  have h := sum_le_sum row
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,
    ← sum_mul,mean,sub_self,zero_mul,add_zero] at h
  have b := log_le_log (mul_pos (mul_pos sum (by positivity)) pe) h
  rw [log_mul (by positivity) pe.ne',log_mul sum.ne' (by positivity),show log E=a*(4*L+μ*D) from log_exp _] at b
  linarith only [b,logLower sm]


open Direct FourFive Transition
attribute [local irreducible] Direct.powerSum

lemma value {q : Q5} (fq : Full q) (i : Fin 5) : v i * exp (shift q i) = q i := by
  rw [shift,exp_sub,exp_log (fq i),exp_log (fv i),mul_div_cancel₀ _ (fv i).ne']

lemma nearDelta {q : Q5} (fq : Full q) (hq : q ∈ Cell.ball r) :
    |delta q|≤1/50 := by
  have h := hq 0 1
  have k := hq 1 0
  rw [refZero,refAt 1 (by decide)] at h k
  have bd (i j : Fin 5) (e : q i*v j ≤ 51/50*(v i*q j)) :
      shift q i - shift q j ≤ 1/50 := by
    have d := log_le_sub_one_of_pos (div_pos (mul_pos (fq i) (fv j)) (mul_pos (fv i) (fq j)))
    rw [log_div (mul_pos (fq i) (fv j)).ne' (mul_pos (fv i) (fq j)).ne',
      log_mul (fq i).ne' (fv j).ne',log_mul (fv i).ne' (fq j).ne'] at d
    unfold shift
    linarith only [d,(div_le_iff₀ (mul_pos (fv i) (fq j))).mpr e]
  have a := bd 0 1 (by norm_num [v,input,X,Y]; linarith only [h,fq 1])
  have b := bd 1 0 (by norm_num [v,input,X,Y]; linarith only [k,fq 0])
  exact abs_le.mpr ⟨by unfold delta; linarith only [b],a⟩

lemma light {q : Q5} (s : q=spike (q 0) 0) (i : Fin 4) : q i.succ = q 1 := by
  calc
    _ = spike (q 0) 0 i.succ := congrFun s _
    _ = spike (q 0) 0 1 := by simp [spike]
    _ = _ := (congrFun s _).symm

lemma lightSum {q : Q5} (lq : Law q) (s : q=spike (q 0) 0) : q 0 + 4*q 1 = 1 := by
  have h := lq.2
  rw [Fin.sum_univ_succ] at h
  simp_rw [light s] at h
  simpa using h

lemma logShift {q : Q5} (fq : Full q) (lq : Law q) (s : q=spike (q 0) 0)
    (hd : |delta q|≤1/50) :
    0 ≤ shift q 1 + v 0 * delta q + (delta q)^2/8 := by
  have e : exp (shift q 1)*(1-v 0+v 0*exp (delta q))=1 := by
    have f : 1-v 0 = 4*v 1 := by norm_num [v,input,X,Y]
    have k : exp (shift q 1)*exp (delta q)=exp (shift q 0) := by
      rw [← exp_add,delta,add_sub_cancel]
    rw [f,mul_add,mul_left_comm _ (v 0),k,value fq]
    linarith only [value fq 1,lightSum lq s]
  have n := congrArg log e
  have b : 3/10≤v 0 := by norm_num [v,input,X,Y]
  have c : v 0≤31/100 := by norm_num [v,input,X,Y]
  have z : 0<1-v 0 := by linarith
  rw [log_mul (exp_pos _).ne' (by have := fv 0; positivity),log_exp,log_one] at n
  linarith only [n,bernoulli b c hd]

lemma massEq {q : Q5} (fq : Full q) (s : q=spike (q 0) 0) (a : ℝ) {z : Z5}
    (hz : total z = 4) : mass (List.replicate 4 q) z ^ a =
      mass (List.replicate 4 v) z ^ a * exp (a*(4*shift q 1+(z 0:ℝ)*delta q)) := by
  let L := shift q 1
  have count : (z 0:ℝ) + (↑(∑ i : Fin 4, z i.succ):ℝ)=4 := by
    unfold total at hz
    rw [Fin.sum_univ_succ] at hz
    exact_mod_cast hz
  have id : mono q z = mono v z * exp (4*L+(z 0:ℝ)*delta q) := by
    unfold mono
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ (fun i => (v i)^(z i))]
    have vs (i : Fin 4) : v i.succ = v 1 := rfl
    simp_rw [light s,vs]
    rw [prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
      ← value fq 0,← value fq 1,mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,
      show 4*L+(z 0:ℝ)*delta q = (z 0:ℝ)*shift q 0 + (↑(∑ i : Fin 4, z i.succ):ℝ)*shift q 1 by
        unfold L delta
        linear_combination -shift q 1 * count,Real.exp_add]
    ring
  have h : mass (List.replicate 4 q) z =
      mass (List.replicate 4 v) z * exp (4*L+(z 0:ℝ)*delta q) := by
    rw [iidMass _ _ _ hz,iidMass _ _ _ hz,id]
    ring
  rw [h,Real.mul_rpow (iidPos fv 4 z ((memOut ..).mpr hz)).le (exp_pos _).le,
    Real.rpow_def_of_pos (exp_pos _),log_exp,mul_comm _ a]


def mean (a : ℝ) := moment a / score X Y a

lemma firstMomentEq (a : ℝ) :
    (∑ z ∈ outcomes (Fin 5) 4, mass (List.replicate 4 v) z ^ a * (z 0:ℝ)) =
      P a v * mean a := by
  have e : P a v = (24/625:ℝ)^a * score X Y a := exactPower X Y a
  have f : (∑ z ∈ outcomes (Fin 5) 4, mass (List.replicate 4 v) z ^ a * (z 0:ℝ)) =
      (24/625:ℝ)^a * moment a := exactMoment a
  rw [e,f,mean,mul_assoc,mul_div_cancel₀ _ (scorePosAt a).1.ne']

lemma meanBounds {a : ℝ} (w : Transition.Window a) :
    1.22 ≤ mean a ∧ mean a ≤ 1.24 := by
  have h := abs_le.mp (broadGradient w)
  have g := windowHigh w
  have e : FourFive.residual a = mean a - 4*v 0 := rfl
  have p : v 0 = 1776637226159714414/5776637226159714414 := by norm_num [v,input,X,Y]
  rw [e,p] at h
  constructor
  · by_contra! lt
    norm_num at lt
    linarith only [h.1,g,mul_lt_mul_of_pos_left lt (by linarith : 0<a)]
  by_contra! lt
  norm_num at lt
  linarith only [h.2,g,mul_lt_mul_of_pos_left lt (by linarith : 0<a)]

lemma powerEq (q : Q5) (a : ℝ) :
    P a q = ∑ z ∈ outcomes (Fin 5) 4, mass (List.replicate 4 q) z ^ a := by
  unfold P powerSum
  rw [List.length_replicate]

theorem quadratic : Transition.Support := by
  intro a w q lq fq hq symm
  have hd := nearDelta fq hq
  have lo : 13.6 ≤ a := le_trans (by norm_num [left]) w.1
  have hi : a ≤ 14 := w.2.trans (by norm_num [right])
  have pp : 0<a := by norm_num at lo; linarith
  have hm := firstMomentEq a
  have ps : 0<P a v := powerPos (repLaw 4 lv) a
  rw [powerEq] at hm ps
  have mo := meanBounds w
  have bd := tiltLower (outcomes (Fin 5) 4)
    (fun z => mass (List.replicate 4 v) z ^ a)
    (fun z => mass (List.replicate 4 q) z ^ a)
    (fun z => z 0) (fun z hz => rpow_pos_of_pos (iidPos fv 4 z hz) a)
    (fun z hz => by
      have h := (memOut z 4).mp hz
      unfold total at h
      rw [Fin.sum_univ_succ] at h
      omega)
    ps (L:=shift q 1) lo hi mo.1 mo.2 hd hm
    (fun z hz => massEq fq symm a ((memOut z 4).mp hz))
  rw [← powerEq,← powerEq] at bd
  change F a v + a*(4*shift q 1+mean a*delta q)+15/2*(delta q)^2 ≤ F a q at bd
  rw [show FourFive.residual a = mean a - 4*v 0 from rfl]
  linarith only [bd,mul_nonneg pp.le (logShift fq lq symm hd),
    mul_le_mul_of_nonneg_right hi (sq_nonneg (delta q)),sq_nonneg (delta q)]
#print axioms quadratic
end Support45
end

noncomputable section
namespace Replay
open Transition FourFive

theorem transition (w : Weighted) (U : ∀ a : ℝ, 4.45≤a → a≤right → Tangents a u)
    (R : ∀ a : ℝ, Transition.Window a → Tangents a r) :
    (left < order nLo ∧ order nLo < firstLoss ∧ firstLoss < order nHi ∧ order nHi < right) ∧
    (∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (six x) ∧
      ∀ xs : List Q5, Optimal firstLoss xs ↔ ∃ i : Option (Fin 5), xs = six x i) ∧
    (∀ a : ℝ, 3≤a → a<firstLoss → ∀ xs : List Q5, Optimal a xs ↔ xs = uniform) ∧
    (∀ a : ℝ, firstLoss<a → a≤right →
      ∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (spike x) ∧
        ∀ xs : List Q5, Optimal a xs ↔ ∃ i : Fin 5, xs = List.replicate 4 (spike x i)) ∧
    (∃ q : Q5, Contact firstLoss q ∧
      ∀ (a : ℝ) (p : Q5), Contact a p → a = firstLoss ∧ p = q) := by
  have d := regions w U R
  have t := Support45.quadratic
  exact ⟨globalBracket d t,exactlySix d,fun _ lo hi => before d t lo hi,
    fun _ lo hi => after d t lo hi,uniqueContact d t⟩
#print axioms transition
end Replay
end


noncomputable section
namespace Collar
open Direct Transition FourFive Finset Real
set_option maxHeartbeats 1250000
set_option maxRecDepth 4000
attribute [local irreducible] Direct.powerSum

lemma expGap (x : ℝ) : 49/100 * min 1 (exp x)*x^2 ≤ exp x-1-x := by
  have go (c : ℝ) (prev : ∀ t : ℝ, c*min 1 (exp t)*t^2 ≤ exp t-1-t) (t : ℝ) :
      (c/2+1/4)*min 1 (exp t)*t^2 ≤ exp t-1-t := by
    let y := t/2
    have eq : exp t = exp y ^ 2 := by rw [sq,← exp_add,show y+y=t by unfold y;ring]
    have p := prev y
    have yp := exp_pos y
    have q := add_one_le_exp y
    have r := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) yp.le
    rw [← exp_add,add_neg_cancel,exp_zero] at r
    by_cases h : 0≤y
    · have g : 1 ≤ exp y := by linarith
      rw [min_eq_left g] at p
      rw [eq,min_eq_left (one_le_pow₀ g)]
      rw [show t=2*y by unfold y;ring]
      linarith only [p,pow_le_pow_left₀ h (show y ≤ exp y-1 by linarith) 2]
    have g : exp y ≤ 1 := exp_le_one_iff.mpr (le_of_not_ge h)
    rw [min_eq_right g] at p
    rw [eq,min_eq_right (pow_le_one₀ yp.le g)]
    rw [show t=2*y by unfold y;ring]
    have e := mul_le_mul_of_nonneg_left p yp.le
    have d := mul_nonneg (sub_nonneg.mpr g) (show 0≤exp y-1-y by linarith)
    have sqr := pow_le_pow_left₀ (show 0≤ -y * exp y by exact mul_nonneg (by linarith) yp.le)
      (show -y*exp y ≤ 1-exp y by linarith) 2
    linarith only [e,d,sqr]
  have base (t : ℝ) : (0:ℝ)*min 1 (exp t)*t^2 ≤ exp t-1-t := by
    linarith only [add_one_le_exp t]
  have h := go _ (go _ (go _ (go _ (go _ (go 0 base))))) x
  linarith only [h, mul_nonneg (le_min zero_le_one (exp_pos x).le) (sq_nonneg x)]

lemma gap (x y w a t : ℝ) (px : 0<x) (pa : 0<a)
    (h : y=x*exp (a*t)) (l : w≤a*x) (r : w≤a*y) :
    49/100*a*w*t^2 ≤ y-x-x*(a*t) := by
  have e : w≤a*x*min 1 (exp (a*t)) := by
    rcases le_total 1 (exp (a*t)) with e|e
    · rwa [min_eq_left e,mul_one]
    rw [min_eq_right e,mul_assoc,← h]
    exact r
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left (expGap (a*t)) px.le,
    mul_le_mul_of_nonneg_right e (mul_nonneg pa.le (sq_nonneg t))]

def M (q : Q5) (z : Z5) := mass (List.replicate 4 q) z
abbrev T := outcomes (Fin 5) 4
def tilted (a : ℝ) (q : Q5) (z : Z5) := M q z ^ a / P a q
def dot (z : Z5) (x : Q5) := ∑ i, (z i:ℝ)*x i
def change (p q : Q5) (i : Fin 5) := log (q i) - log (p i)
def av (v : Q5) := (∑ i, v i)/5
def centered (v : Q5) : Q5 := fun i => v i - av v

lemma sumCenter (v : Q5) : ∑ i, centered v i = 0 := by
  simp [centered,av,sum_sub_distrib]
  ring

lemma power (a : ℝ) (q : Q5) : P a q = ∑ z ∈ T, M q z ^ a := by
  unfold P powerSum
  rw [List.length_replicate]
  rfl

lemma ppos {q : Q5} (l : Law q) (a : ℝ) : 0<P a q := powerPos (repLaw 4 l) _
lemma normed {q : Q5} (l : Law q) (a : ℝ) : ∑ z ∈ T, tilted a q z = 1 := by
  unfold tilted
  rw [← sum_div,← power,div_self (ppos l _).ne']

lemma logRatio {p q : Q5} (fp : Full p) (fq : Full q) {z : Z5} (hz : z ∈ T) :
    log (M q z) - log (M p z) = dot z (change p q) := by
  have aux (s : Q5) (f : Full s) :
      log (M s z) = log ((4:ℕ).factorial:ℝ)+∑ i, (z i:ℝ)*log (s i) - log (fac z) := by
    unfold M
    rw [iidMass _ _ _ ((memOut ..).mp hz)]
    have mp : 0<mono s z := prod_pos fun i _ => pow_pos (f i) _
    have ff : 0<fac z := by unfold fac; positivity
    rw [log_div (by positivity) ff.ne',log_mul (by positivity) mp.ne']
    unfold mono
    rw [log_prod (fun i _ => (pow_pos (f i) _).ne')]
    simp only [Real.log_pow]
  rw [aux q fq,aux p fp]
  simp only [dot,change,mul_sub,sum_sub_distrib]
  ring

lemma tRatio {p q : Q5} (lp : Law p) (lq : Law q) (fp : Full p) (fq : Full q)
    {a : ℝ} (ha : 0<a) {z : Z5} (hz : z ∈ T) :
    tilted a q z = tilted a p z * exp (a*(dot z (change p q)-(F a q-F a p)/a)) := by
  have m : 0<M p z := iidPos fp _ _ hz
  have n : 0<M q z := iidPos fq _ _ hz
  have e : log (tilted a q z) - log (tilted a p z) =
      a*(dot z (change p q)-(F a q-F a p)/a) := by
    unfold tilted F
    rw [log_div (by positivity) (ppos lq _).ne',log_div (by positivity) (ppos lp _).ne',
      log_rpow n,log_rpow m,← logRatio fp fq hz,mul_sub a,mul_div_cancel₀ _ ha.ne']
    ring
  have x : 0<tilted a p z := div_pos (rpow_pos_of_pos m a) (ppos lp a)
  have y : 0<tilted a q z := div_pos (rpow_pos_of_pos n a) (ppos lq a)
  rw [← e,exp_sub,exp_log y,exp_log x,mul_div_cancel₀ _ x.ne']


lemma diffBound {b p : Q5} (fb : Full b) (fp : Full p) (hp : p ∈ Cell.ball b) (i j : Fin 5) :
    change b p i - change b p j ≤ 1/100 := by
  have g := log_le_log (div_pos (fp i) (fb i)) (hp i j)
  rw [log_div (fp i).ne' (fb i).ne',log_mul (by norm_num) (div_pos (fp j) (fb j)).ne',
    log_div (fp j).ne' (fb j).ne'] at g
  unfold change
  linarith only [g,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<101/100)]

lemma boundCenter {b p q : Q5} (fb : Full b) (fp : Full p) (fq : Full q)
    (hp : p ∈ Cell.ball b) (hq : q ∈ Cell.ball b) (i : Fin 5) :
    |centered (change p q) i| ≤ 1/50 := by
  have h (j k : Fin 5) : change p q j ≤ change p q k + 1/50 := by
    have g := diffBound fb fp hp k j
    have t := diffBound fb fq hq j k
    unfold change at *
    linarith only [g,t]
  have l := sum_le_sum (s:=univ) (fun j _ => h i j)
  have u := sum_le_sum (s:=univ) (fun j _ => h j i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at l u
  unfold centered av
  exact abs_le.mpr ⟨by linarith only [u],by linarith only [l]⟩

def energy (x : Q5) := ∑ i, (x i)^2

lemma nonconstant {p q : Q5} (lp : Law p) (lq : Law q) (fp : Full p) (fq : Full q)
    (ne : p ≠ q) : 0 < energy (centered (change p q)) := by
  by_contra! h
  have eq (i : Fin 5) : centered (change p q) i = 0 := by
    have g := single_le_sum (s:=univ) (f:=fun j => (centered (change p q) j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    exact sq_eq_zero_iff.mp ((g.trans h).antisymm (sq_nonneg _))
  let c := exp (av (change p q))
  have e (i : Fin 5) : q i = c*p i := by
    have g := congrArg exp (sub_eq_zero.mp (eq i))
    change exp (log (q i) - log (p i)) = c at g
    rw [exp_sub,exp_log (fq i),exp_log (fp i)] at g
    exact (div_eq_iff (fp i).ne').mp g
  have s := lq.2
  simp_rw [e] at s
  rw [← mul_sum,lp.2,mul_one] at s
  exact ne (funext fun i => by rw [e i,s,one_mul])

lemma inputBound {p q : Q5} (lp : Law p) (lq : Law q) (fp : Full p) (fq : Full q)
    {K : ℝ} (cap : ∀ i, p i ≤ K)
    (small : ∀ i, |centered (change p q) i| ≤ 1/50) :
    -(∑ i, p i*change p q i) ≤ 11/20*K*energy (centered (change p q)) := by
  let c := av (change p q)
  have row (i : Fin 5) :
      exp (-c) * q i ≤ p i + p i*change p q i - p i*c +
        (11/20*K)*(centered (change p q) i)^2 := by
    have e : p i * exp (centered (change p q) i) = exp (-c)*q i := by
      change p i * exp (log (q i) - log (p i) - c) = _
      rw [sub_eq_add_neg _ c,exp_add,exp_sub,exp_log (fq i),exp_log (fp i),
        ← mul_assoc,mul_div_cancel₀ _ (fp i).ne',mul_comm]
    rw [← e]
    have b := mul_le_mul_of_nonneg_left (Support45.expSmall (small i)) (fp i).le
    have u := mul_le_mul_of_nonneg_right (cap i) (sq_nonneg (centered (change p q) i))
    unfold centered at *
    unfold c
    linarith only [b,u]
  have h := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [← mul_sum,lq.2,mul_one,sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,
    sum_add_distrib,lp.2] at h
  unfold energy
  linarith only [h,add_one_le_exp (-c)]


lemma tangentTerm {p : Q5} (lp : Law p) (a : ℝ) (d : Q5) :
    ∑ i, grad a p i * d i =
      a * (∑ z ∈ T, tilted a p z * dot z d) - 4*a*(∑ i, p i * d i) := by
  have point (i : Fin 5) : grad a p i =
      a * ((∑ z ∈ T, tilted a p z * (z i:ℝ))-4*p i) := by
    have id : grad a p i = a *
        ∑ z ∈ T, tilted a p z * ((z i:ℝ)-4*p i) := by
      unfold grad deriv tilted
      norm_num only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,show (3:ℕ)+1=4 by decide]
      simp only [div_mul_eq_mul_div,← sum_div,M,P,T]
      rw [mul_div_assoc]
    rw [id]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,normed lp,one_mul]
  have h : ∀ z : Z5, tilted a p z * dot z d =
      ∑ i, tilted a p z * (z i:ℝ) * d i := by
    intro z
    simp only [dot,mul_sum,mul_assoc]
  simp_rw [point,h]
  rw [sum_comm (s:=T)]
  simp only [← sum_mul]
  simp only [mul_sub,sub_mul,sum_sub_distrib,← mul_sum,mul_assoc]
  ring

def Controls (K : ℝ) (w : Z5 → ℝ) :=
  ∀ d : Q5, ∑ i, d i = 0 → 0<energy d → ∀ c : ℝ,
    4*(11/20)*K*energy d < 49/100*∑ z ∈ T, w z*(dot z d - c)^2

theorem supportFrom {b : Q5} (fb : Full b) {a K : ℝ} (ha : 0<a)
    (w : Z5 → ℝ) (cap : ∀ p : Q5, Law p → Full p → p ∈ Cell.ball b → ∀ i, p i ≤ K)
    (bound : ∀ p : Q5, Law p → Full p → p ∈ Cell.ball b → ∀ z ∈ T, w z ≤ a * tilted a p z)
    (ok : Controls K w) : Tangents a b := by
  constructor
  intro p q lp fp lq fq hp hq ne
  let d := change p q
  let C := (F a q-F a p)/a
  have low := ok (centered d) (sumCenter d) (nonconstant lp lq fp fq ne) (C-4*av d)
  have high := inputBound lp lq fp fq (cap p lp fp hp) (boundCenter fb fp fq hp hq)
  have row (z : Z5) (hz : z ∈ T) :
      49/100*a*(w z*(dot z (centered d)-(C-4*av d))^2) ≤
      tilted a q z - tilted a p z -
        (a*(tilted a p z * dot z d) - (F a q-F a p)*tilted a p z) := by
    have eq : dot z (centered d) = dot z d - 4*av d := by
      simp only [dot,centered,mul_sub,sum_sub_distrib,← sum_mul,← Nat.cast_sum,
        show ∑ i, z i=4 from (memOut ..).mp hz,Nat.cast_ofNat]
    have j := gap (tilted a p z) (tilted a q z) _ a (dot z d-C)
      (div_pos (rpow_pos_of_pos (iidPos fp _ z hz) a) (ppos lp a)) ha
      (tRatio lp lq fp fq ha hz) (bound p lp fp hp z hz) (bound q lq fq hq z hz)
    rw [eq]
    rw [mul_sub a,show a*C=F a q-F a p from mul_div_cancel₀ _ ha.ne'] at j
    linarith only [j]
  have all := sum_le_sum row
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,normed lq,normed lp,sum_sub_distrib,
    ← mul_sum,← mul_sum,normed lp] at all
  change F a p + ∑ i, grad a p i * d i < _
  rw [tangentTerm lp]
  linarith only [all,mul_lt_mul_of_pos_left low ha,mul_le_mul_of_nonneg_left high ha.le]
#print axioms supportFrom


def sig : ℝ := 101/100
lemma psig : 0<sig := by norm_num [sig]

lemma compare {p q : Q5} (fp : Full p) {t : ℝ} (h : ∀ i, p i ≤ t*q i)
    {z : Z5} (hz : z ∈ T) : M p z ≤ t^4*M q z := by
  have k := (memOut ..).mp hz
  have a : mono p z ≤ t^4 * mono q z := by
    have aux (s : Finset (Fin 5)) : ∏ i ∈ s, (p i)^(z i) ≤ ∏ i ∈ s, (t*q i)^(z i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s ni ih =>
        rw [prod_insert ni,prod_insert ni]
        exact mul_le_mul (pow_le_pow_left₀ (fp i).le (h i) _) ih
          (prod_nonneg (fun j _ => pow_nonneg (fp j).le _))
          (pow_nonneg ((fp i).le.trans (h i)) _)
    have e := aux univ
    simp_rw [mul_pow] at e
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,show ∑ i, z i = 4 from k] at e
    exact e
  rw [M,M,iidMass _ _ _ k,iidMass _ _ _ k,← mul_div_assoc,mul_left_comm (t^4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity))
    (by unfold fac; positivity)

lemma comparePow {p q : Q5} (fp : Full p) {t a : ℝ} (pt : 0<t) (pa : 0<a)
    (h : ∀ i, p i ≤ t*q i) {z : Z5} (hz : z ∈ T) :
    M p z ^ a ≤ t^(4*a) * M q z ^ a := by
  have mp : 0<M p z := iidPos fp _ z hz
  have w := compare fp h hz
  have mq : 0<M q z := pos_of_mul_pos_right (mp.trans_le w) (by positivity)
  have e := Real.rpow_le_rpow mp.le w pa.le
  rw [Real.mul_rpow (by positivity) mq.le,← rpow_natCast_mul pt.le] at e
  exact e

lemma transfer {p b : Q5} (lp : Law p) (lb : Law b) (fp : Full p) (fb : Full b)
    {a : ℝ} (pa : 0<a) (hp : p ∈ Cell.ball b) :
    (∀ i, p i ≤ sig*b i) ∧ ∀ z ∈ T, tilted a b z ≤ sig^(4*a)*tilted a p z := by
  obtain ⟨k,_,h⟩ := exists_min_image univ (fun i => p i/b i) univ_nonempty
  let t := p k/b k
  have pt : 0<t := div_pos (fp _) (fb _)
  have l (i : Fin 5) : t*b i ≤ p i := (le_div_iff₀ (fb i)).mp (h i (mem_univ i))
  have u (i : Fin 5) : p i ≤ sig*t*b i := (div_le_iff₀ (fb i)).mp (hp i k)
  have tl := sum_le_sum (s:=univ) (fun i _ => l i)
  rw [← mul_sum,lb.2,lp.2,mul_one] at tl
  have st := mul_pos psig pt
  refine ⟨fun i => (u i).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right psig.le tl) (fb i).le),fun z hz => ?_⟩
  have w : P a p ≤ (sig*t)^(4*a)*P a b := by
    rw [power,power,mul_sum]
    exact sum_le_sum fun _ h => comparePow fp st pa u h
  have j := comparePow fb (inv_pos.mpr pt) pa
    (q:=p) (fun i => (le_inv_mul_iff₀ pt).mpr (l i)) hz
  rw [Real.inv_rpow pt.le,inv_mul_eq_div] at j
  rw [Real.mul_rpow psig.le pt.le] at w
  have mass := (le_div_iff₀ (Real.rpow_pos_of_pos pt _)).mp j
  unfold tilted
  rw [← mul_div_assoc,div_le_div_iff₀ (ppos lb _) (ppos lp _)]
  have mb : 0<M b z := iidPos fb _ z hz
  linarith only [mul_le_mul_of_nonneg_left w (rpow_pos_of_pos mb a).le,
    mul_le_mul_of_nonneg_right mass (mul_pos (rpow_pos_of_pos psig (4*a)) (ppos lb a)).le]


set_option maxHeartbeats 6500000
abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def emptyTag : Code := (0,0,0,0,0,0)
def packed (z : Z5) : Code :=
  if denom z ≤ 2 then (denom z,z 0,z 1,z 2,z 3,z 4) else emptyTag

def table : List Code := [
  emptyTag,emptyTag,emptyTag,emptyTag,emptyTag,emptyTag,
  (2,0,0,1,1,2),(2,0,0,1,2,1),emptyTag,emptyTag,(2,0,0,2,1,1),emptyTag,
  emptyTag,emptyTag,emptyTag,emptyTag,(2,0,1,0,1,2),(2,0,1,0,2,1),
  emptyTag,(2,0,1,1,0,2),(1,0,1,1,1,1),(2,0,1,1,2,0),(2,0,1,2,0,1),(2,0,1,2,1,0),
  emptyTag,emptyTag,(2,0,2,0,1,1),emptyTag,(2,0,2,1,0,1),(2,0,2,1,1,0),
  emptyTag,emptyTag,emptyTag,emptyTag,emptyTag,emptyTag,
  (2,1,0,0,1,2),(2,1,0,0,2,1),emptyTag,(2,1,0,1,0,2),(1,1,0,1,1,1),(2,1,0,1,2,0),
  (2,1,0,2,0,1),(2,1,0,2,1,0),emptyTag,(2,1,1,0,0,2),(1,1,1,0,1,1),(2,1,1,0,2,0),
  (1,1,1,1,0,1),(1,1,1,1,1,0),(2,1,1,2,0,0),(2,1,2,0,0,1),(2,1,2,0,1,0),(2,1,2,1,0,0),
  emptyTag,emptyTag,(2,2,0,0,1,1),emptyTag,(2,2,0,1,0,1),(2,2,0,1,1,0),
  emptyTag,(2,2,1,0,0,1),(2,2,1,0,1,0),(2,2,1,1,0,0),emptyTag,emptyTag,
  emptyTag,emptyTag,emptyTag,emptyTag]

def weighted (w : ℕ → ℕ → ℝ) (d : Q5) (c : ℝ) :=
  ∑ z ∈ T, w (denom z) (z 0) * (dot z d-c)^2

def evalRow (w : ℕ → ℕ → ℝ) (d : Q5) (c : ℝ) (t : Code) : ℝ :=
  w t.1 t.2.1*((t.2.1:ℝ)*d 0 + (t.2.2.1:ℝ)*d 1 +
      (t.2.2.2.1:ℝ)*d 2+(t.2.2.2.2.1:ℝ)*d 3+(t.2.2.2.2.2:ℝ)*d 4 - c)^2

lemma rows (w : ℕ → ℕ → ℝ) (d : Q5) (c : ℝ)
    (h : ∀ n j, n=0 ∨ 2<n → w n j = 0) :
    weighted w d c = (table.map (evalRow w d c)).sum := by
  have full : T = (counts 5 4).toFinset := by
    ext z
    rw [memOut,List.mem_toFinset,countsMem]
    rfl
  have seq : (counts 5 4).map packed = table := by decide +kernel
  rw [weighted,full,List.sum_toFinset _ (countsNodup 5 4),← seq,List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,packed]
  split
  · simp [evalRow,dot,Fin.sum_univ_succ,add_assoc]
  · rename_i no
    rw [h _ _ (Or.inr (lt_of_not_ge no))]
    simp [evalRow,emptyTag,h 0 0 (Or.inl rfl)]

def U (t : ℝ) (n _j : ℕ) : ℝ := if n=1 then 1 else if n=2 then t else 0
def B (n j : ℕ) : ℝ := if n=1 ∧ j=1 then 19/20 else if n=2 ∧ j=2 then 9/50 else 0

lemma flatMatrix (t : ℝ) (d : Q5) (c : ℝ) (h : ∑ i, d i = 0) :
    weighted (U t) d c = (1+21*t)*energy d + (5+30*t)*c^2 := by
  rw [rows _ _ _ (by intro n j hn; unfold U; split_ifs <;> first | rfl | omega)]
  simp [Fin.sum_univ_succ] at h
  have k : d 0 = -(d 1+d 2+d 3+d 4) := by linarith only [h]
  norm_num [table,emptyTag,evalRow,U,energy,Fin.sum_univ_succ]
  rw [k]
  ring

lemma heavyMatrix (d : Q5) (c : ℝ) (h : ∑ i, d i = 0) :
    weighted B d c =
    (131/100)*(energy d-5/4*(d 0)^2) + (19/5)*(d 0/4-c)^2 + (27/25)*(3*d 0/2-c)^2 := by
  rw [rows _ _ _ (by intro n j hn; unfold B; split_ifs <;> first | rfl | omega)]
  simp [Fin.sum_univ_succ] at h
  have k : d 0 = -(d 1+d 2+d 3+d 4) := by linarith only [h]
  norm_num [table,emptyTag,evalRow,B,energy,Fin.sum_univ_succ]
  rw [k]
  ring
#print axioms flatMatrix
#print axioms heavyMatrix

lemma heavyFloor (d : Q5) (c : ℝ) (h : ∑ i, d i = 0) :
    energy d ≤ weighted B d c := by
  have e : 5/4*(d 0)^2 ≤ energy d := by
    simp [energy,Fin.sum_univ_succ] at h ⊢
    have k : d 0 = -(d 1+d 2+d 3+d 4) := by linarith only [h]
    rw [k]
    linarith only [sq_nonneg (d 1-d 2),sq_nonneg (d 3-d 4),sq_nonneg (d 1+d 2-d 3-d 4)]
  rw [heavyMatrix _ _ h]
  linarith only [e,sq_nonneg (244*c-257/2*d 0),sq_nonneg (d 0)]

lemma unifDen {a : ℝ} (ha : 4≤a) :
    score 1 1 a ≤ 5+32*(1/2:ℝ)^a := by
  have fac {x : ℝ} (p : 0<x) (q : 2*x≤1) :
      x^a ≤ (2*x)^4 * (1/2:ℝ)^a := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0<2*x) q ha
    norm_num at h
    exact le_trans (le_of_eq (show x^a = (2*x)^a*(1/2:ℝ)^a by
      rw [← Real.mul_rpow (by positivity) (by norm_num),show 2*x*(1/2)=x by ring]))
      (mul_le_mul_of_nonneg_right h (by positivity))
  rw [uniformScore]
  linarith only [fac (x:=1/4) (by norm_num) (by norm_num),
    fac (x:=1/6) (by norm_num) (by norm_num),fac (x:=1/24) (by norm_num) (by norm_num),
    show 0<(1/2:ℝ)^a by positivity]

lemma segment {a l : ℝ} {n : ℕ} (lo : l≤a) (hi : a≤(n:ℝ))
    (p : 4≤l) (e : 47/50 * (5+32*(1/2:ℝ)^n) * sig^(4*n) ≤ l*(1+21*(1/2:ℝ)^n)) :
    47/50 * score 1 1 a * sig^(4*a) ≤ a*(1+21*(1/2:ℝ)^a) := by
  let t := (1/2:ℝ)^a
  let x := (1/2:ℝ)^n
  have xt : x≤t := by
    unfold x
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hi
  have px : 0<x := by unfold x; positivity
  have pt : 0<t := px.trans_le xt
  have sl : sig^(4*a) ≤ sig^(4*n) := by
    rw [← rpow_natCast sig (4*n),Nat.cast_mul,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num [sig]) (by linarith)
  have m : (5+32*t)*(1+21*x) ≤ (5+32*x)*(1+21*t) := by linarith only [xt]
  have pe : 0<sig^(4*n) := pow_pos psig _
  calc
    _ ≤ 47/50 * (5+32*t) * sig^(4*n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (unifDen (p.trans lo)) (by norm_num)) sl
        (rpow_pos_of_pos psig _).le (by positivity)
    _ ≤ l*(1+21*t) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0<1+21*x)
      change 47/50*(5+32*x)*sig^(4*n) ≤ l*(1+21*x) at e
      linarith only [mul_le_mul_of_nonneg_left m pe.le,
        mul_le_mul_of_nonneg_right e (by positivity : 0≤1+21*t)]
    _ ≤ _ := mul_le_mul_of_nonneg_right lo (by positivity : 0≤1+21*t)


lemma flatScalar {a : ℝ} (l : 4.45≤a) (h : a≤14) :
    47/50 * score 1 1 a * sig^(4*a) ≤ a*(1+21*(1/2:ℝ)^a) := by
  by_cases h5 : a≤5
  · exact segment (l:=4.45) (n:=5) l (by norm_num; exact h5) (by norm_num) (by norm_num [sig])
  by_cases h6 : a≤6
  · exact segment (l:=5) (n:=6) (le_of_not_ge h5) (by norm_num; exact h6) (by norm_num) (by norm_num [sig])
  by_cases h7 : a≤7
  · exact segment (l:=6) (n:=7) (le_of_not_ge h6) (by norm_num; exact h7) (by norm_num) (by norm_num [sig])
  by_cases h8 : a≤8
  · exact segment (l:=7) (n:=8) (le_of_not_ge h7) (by norm_num; exact h8) (by norm_num) (by norm_num [sig])
  by_cases h10 : a≤10
  · exact segment (l:=8) (n:=10) (le_of_not_ge h8) (by norm_num; exact h10) (by norm_num) (by norm_num [sig])
  exact segment (l:=10) (n:=14) (le_of_not_ge h10) (by norm_num; exact h) (by norm_num) (by norm_num [sig])

lemma heavyDen {a : ℝ} (ha : 13≤a) : score 1384 779 a ≤ 53/10 := by
  have row (t : Row) (ht : t ∈ types) :
      (t.2.2:ℝ)*base 1384 779 t ^ a ≤ (t.2.2:ℝ)*base 1384 779 t ^ (13:ℕ) := by
    have chk : ∀ x ∈ types, 0 < baseNum 1384 779 x.1 ∧
        baseNum 1384 779 x.1 ≤ baseDen 1384 779 x.2.1 := by decide +kernel
    obtain ⟨p,q⟩ := chk t ht
    have d := p.trans_le q
    have e : base 1384 779 t ≤ 1 := by
      unfold base
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast q
    have g := rpow_le_rpow_of_exponent_ge (by unfold base; positivity) e ha
    norm_num at g
    exact mul_le_mul_of_nonneg_left g (by positivity)
  refine le_trans (b:=(types.map (fun t => (t.2.2:ℝ)*base 1384 779 t^(13:ℕ))).sum)
    (List.sum_le_sum row) ?_
  norm_num [types,base,baseNum,baseDen]

lemma heavyScalar {a : ℝ} (l : 13.6≤a) (h : a≤13.7) :
    29/20 * score 1384 779 a * sig^(4*a) ≤ a := by
  norm_num at h l
  have sl : sig^(4*a) ≤ sig^(55:ℕ) := by
    rw [← rpow_natCast sig 55]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num [sig]) (by norm_num; linarith)
  have e := mul_le_mul (heavyDen (by linarith : 13≤a)) sl (rpow_pos_of_pos psig _).le (by norm_num)
  norm_num [sig] at e ⊢
  linarith only [e,l]


lemma scoreRel {x y : ℕ} (l : Law (input x y)) (a : ℝ) :
    0<score x y a ∧ ∀ z ∈ T,
      tilted a (input x y) z = base x y (z 0,denom z,1)^a / score x y a := by
  have pe : P a (input x y) = (24/625:ℝ)^a * score x y a := exactPower x y a
  have m := ppos l a
  rw [pe] at m
  refine ⟨pos_of_mul_pos_right m (by positivity),fun z hz => ?_⟩
  have h : M (input x y) z = (24/625:ℝ)*base x y (z 0,denom z,1) :=
    exactMass z ((memOut ..).mp hz)
  rw [tilted,h,pe,Real.mul_rpow (by norm_num) (by unfold base; positivity),
    mul_div_mul_left _ _ (by positivity)]

lemma pass {x y : ℕ} {a K : ℝ} (pa : 0<a)
    (lb : Law (input x y)) (fb : Full (input x y))
    (cap : ∀ i, sig * input x y i ≤ K)
    (w : ℕ → ℕ → ℝ)
    (le : ∀ z ∈ T, w (denom z) (z 0) ≤ base x y (z 0,denom z,1)^a)
    (ok : ∀ d : Q5, ∑ i, d i = 0 → 0<energy d → ∀ c : ℝ,
      4*(11/20)*K*energy d*(score x y a*sig^(4*a)) < 49/100*a*weighted w d c) :
    Tangents a (input x y) := by
  obtain ⟨ps,e⟩ := scoreRel lb a
  have pp := Real.rpow_pos_of_pos psig (4*a)
  let k := a / (score x y a * sig^(4*a))
  apply supportFrom fb pa (K:=K) (fun z => k*w (denom z) (z 0))
  · intro p lp fp hp i
    exact ((transfer lp lb fp fb pa hp).1 i).trans (cap i)
  · intro p lp fp hp z hz
    have h := (transfer lp lb fp fb pa hp).2 z hz
    rw [e z hz] at h
    have t := (div_le_iff₀ ps).mp h
    unfold k
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos ps pp)]
    linarith only [mul_le_mul_of_nonneg_left ((le z hz).trans t) pa.le]
  intro d h hd c
  simp only [mul_assoc k,← mul_sum]
  change 4*(11/20)*K*energy d < 49/100*(k*weighted w d c)
  unfold k
  rw [show (49/100:ℝ) * (a / (score x y a * sig^(4*a)) * weighted w d c) =
    (49/100*a*weighted w d c) / (score x y a * sig^(4*a)) by ring]
  exact (lt_div_iff₀ (mul_pos ps pp)).mpr (ok d h hd c)

lemma heavyTerm {a : ℝ} (hi : a≤14) (z : Z5) :
    B (denom z) (z 0) ≤ base 1384 779 (z 0,denom z,1)^a := by
  unfold B
  split
  · rename_i e
    rw [e.1,e.2]
    apply le_trans _ (rpow_le_rpow_of_exponent_ge _ _ hi)
    all_goals norm_num [base,baseNum,baseDen]
  split
  · rename_i e
    rw [e.1,e.2]
    apply le_trans _ (rpow_le_rpow_of_exponent_ge _ _ hi)
    all_goals norm_num [base,baseNum,baseDen]
  exact Real.rpow_nonneg (by unfold base; positivity) _


theorem uniform (a : ℝ) (l : 4.45≤a) (h : a≤right) : Tangents a u := by
  have hi := h.trans (by norm_num [right] : right ≤ 14)
  have g := flatScalar l hi
  have pa : 0<a := lt_of_lt_of_le (by norm_num) l
  have pu : Full (input 1 1) := by
    rw [uniformInput]
    intro i; norm_num
  apply pass pa lu pu (K:=101/500) (by rw [uniformInput]; intro i; norm_num [sig])
    (U ((1/2:ℝ)^a))
  · intro z _
    unfold U
    split
    · rename_i e; norm_num [base,baseNum,baseDen,e]
    split
    · rename_i e; norm_num [base,baseNum,baseDen,e]
    exact Real.rpow_nonneg (by unfold base; positivity) _
  intro d hd pos c
  rw [flatMatrix _ _ _ hd]
  have v : 0<(1+21*(1/2:ℝ)^a)*energy d := by positivity
  have m : 0≤a*((5+30*(1/2:ℝ)^a)*c^2) := by positivity
  linarith only [mul_le_mul_of_nonneg_right g pos.le,m,mul_pos pa v]

theorem biased (a : ℝ) (h : Transition.Window a) : Tangents a r := by
  have lo : 13.6 ≤ a := le_trans (by norm_num [left]) h.1
  have hi : a ≤ 13.7 := h.2.trans (by norm_num [right])
  have b := heavyScalar lo hi
  have pa : 0<a := lt_of_lt_of_le (by norm_num) lo
  have pr : Full r := by
    intro i
    by_cases e : i=0
    · subst i; rw [refZero]; norm_num
    rw [refAt i e]; norm_num
  have cap (i : Fin 5) : sig*r i ≤ 5/16 := by
    by_cases e : i=0
    · subst i; rw [refZero]; norm_num [sig]
    rw [refAt i e]; norm_num [sig]
  apply pass pa (inputLaw (by decide) (by decide)) pr cap B
    (fun z _ => heavyTerm (hi.trans (by norm_num)) z)
  intro d hd pos c
  linarith only [mul_le_mul_of_nonneg_right b pos.le,mul_pos pa pos,
    mul_le_mul_of_nonneg_left (heavyFloor d c hd) pa.le]

#print axioms uniform
#print axioms biased
end Collar
end

noncomputable section
namespace Replay
open Transition FourFive

theorem fromPrices (w : Weighted) :
    (left < order nLo ∧ order nLo < firstLoss ∧ firstLoss < order nHi ∧ order nHi < right) ∧
    (∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (six x) ∧
      ∀ xs : List Q5, Optimal firstLoss xs ↔ ∃ i : Option (Fin 5), xs = six x i) ∧
    (∀ a : ℝ, 3≤a → a<firstLoss → ∀ xs : List Q5, Optimal a xs ↔ xs = uniform) ∧
    (∀ a : ℝ, firstLoss<a → a≤right →
      ∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (spike x) ∧
        ∀ xs : List Q5, Optimal a xs ↔ ∃ i : Fin 5, xs = List.replicate 4 (spike x i)) ∧
    (∃ q : Q5, Contact firstLoss q ∧
      ∀ (a : ℝ) (p : Q5), Contact a p → a = firstLoss ∧ p = q) :=
  transition w Collar.uniform Collar.biased
#print axioms fromPrices
end Replay
end

/- Integer enclosures for weighted subdivision leaves. The arithmetic
lemmas are independent of the enumeration of the two partitions. -/
noncomputable section
namespace PriceBounds
open Real
set_option maxHeartbeats 750000

def digits (S : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v =>
    let m := v*v/S
    if 2*S ≤ m then 2^n + digits S n (m/2) else digits S n m

lemma step {v S : ℕ} (p : 0<S) (h : S≤v) :
    S ≤ v*v/S ∧ log (↑(v*v/S)/(S:ℝ)) ≤ 2*log ((v:ℝ)/S) := by
  have l := (Nat.le_div_iff_mul_le p).mpr (Nat.mul_le_mul h h)
  have a : (↑(v*v/S):ℝ)*S ≤ (v:ℝ)*v := by exact_mod_cast Nat.div_mul_le_self (v*v) S
  have b : (0:ℝ)<S := by exact_mod_cast p
  have c : (0:ℝ)<↑(v*v/S) := by exact_mod_cast p.trans_le l
  have d := log_le_log (div_pos c b)
    (show (↑(v*v/S):ℝ)/S ≤ ((v:ℝ)/S)^2 by
      field_simp
      linarith only [a])
  rw [log_pow] at d
  norm_num at d
  exact ⟨l,d⟩

theorem digits_sound {S : ℕ} (p : 0<S) (n v : ℕ) (h : S≤v) :
    (digits S n v:ℝ)*log 2 ≤ 2^n * log ((v:ℝ)/S) := by
  induction n generalizing v with
  | zero =>
    have b : (0:ℝ)<S := by exact_mod_cast p
    have r : (1:ℝ)≤(v:ℝ)/S := (one_le_div b).mpr (by exact_mod_cast h)
    simpa [digits] using log_nonneg r
  | succ n ih =>
    obtain ⟨l,a⟩ := step p h
    let m := v*v/S
    rw [digits]
    split
    · rename_i ge
      have mh : S ≤ m/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by
        rw [Nat.mul_comm]; exact ge)
      have up : 2*(↑(m/2):ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
      have pos : (0:ℝ) < ↑(m/2) := by exact_mod_cast p.trans_le mh
      have b : (0:ℝ)<S := by exact_mod_cast p
      have e := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) (div_pos pos b))
        (show 2*((↑(m/2):ℝ)/S) ≤ (m:ℝ)/S by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right up b.le)
      rw [log_mul (by norm_num) (by positivity)] at e
      change log ((m:ℝ)/S) ≤ _ at a
      change (↑(2^n+digits S n (m/2):ℕ):ℝ)*log 2 ≤ _
      push_cast
      rw [pow_succ]
      linarith only [ih _ mh,mul_le_mul_of_nonneg_left (e.trans a) (by positivity : (0:ℝ)≤2^n)]
    rw [pow_succ]
    linarith only [ih _ l,mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ)≤2^n)]

theorem lower_log {S x y : ℕ} (s : 0<S) (p : 0<y) (l : y≤x)
    (n : ℕ) (k t : ℝ) (eqn : t=k*log 2 + log ((x:ℝ)/y)) :
    (2^n*k+digits S n (S*x/y))*log 2 ≤ 2^n*t := by
  have h : S ≤ S*x/y := (Nat.le_div_iff_mul_le p).mpr (Nat.mul_le_mul_left S l)
  have sp : (0:ℝ)<S := by exact_mod_cast s
  have yp : (0:ℝ)<y := by exact_mod_cast p
  have pos : (0:ℝ)<↑(S*x/y) := by exact_mod_cast s.trans_le h
  have a : (↑(S*x/y):ℝ)*y ≤ (S:ℝ)*x := by exact_mod_cast Nat.div_mul_le_self (S*x) y
  have b := log_le_log (div_pos pos sp)
    ((div_le_div_iff₀ sp yp).mpr (by rw [mul_comm (x:ℝ)];exact a) :
      (↑(S*x/y):ℝ)/S ≤ (x:ℝ)/y)
  rw [eqn]
  linarith only [digits_sound s n _ h,mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ)≤2^n)]
#print axioms lower_log


def roots (S d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, v => v / d^k + 1
  | n+1, k, v => roots S d n (k/2) (Nat.sqrt (v*S/d^(k%2))+1)

lemma upStep {d S v : ℕ} (hd : 0<d) (hs : 0<S)
    (m : ℕ) (z : ℝ) (hv : (S:ℝ)*(1/(d:ℝ))^z ≤ v) :
    (S:ℝ)*(1/(d:ℝ))^((z+m)/2) ≤ ↑(Nat.sqrt (v*S/d^m)+1:ℕ) := by
  have p : 0<(1:ℝ)/d := by positivity
  have q : 0<(d:ℝ)^m := by positivity
  let b := Nat.sqrt (v*S/d^m)+1
  have h : v*S < b^2*d^m :=
    (Nat.div_lt_iff_lt_mul (pow_pos hd m)).mp (Nat.lt_succ_sqrt' _)
  have f : (v:ℝ)*S < (b:ℝ)^2*(d:ℝ)^m := by exact_mod_cast h
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,← rpow_mul_natCast p.le,
    show (z+m)/2*(↑(2:ℕ):ℝ)=z+m by norm_num,Real.rpow_add p,rpow_natCast,div_pow,
    one_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ q]
  change _ ≤ (b:ℝ)^2 * _
  linarith only [mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ)≤S),f]

lemma roots_sound {d S : ℕ} (hd : 0<d) (hs : 0<S)
    (n k v : ℕ) (z : ℝ) (hv : (S:ℝ)*(1/(d:ℝ))^z ≤ v) :
    (S:ℝ)*(1/(d:ℝ))^(((k:ℝ)+z)/2^n) ≤ roots S d n k v := by
  have p : 0<(1:ℝ)/d := by positivity
  induction n generalizing k v z with
  | zero =>
    have h : v < (v/d^k+1)*d^k :=
      (Nat.div_lt_iff_lt_mul (pow_pos hd k)).mp (Nat.lt_succ_self _)
    have g : (v:ℝ)< (↑(v/d^k+1:ℕ):ℝ)*(d:ℝ)^k := by exact_mod_cast h
    rw [roots,pow_zero,div_one,Real.rpow_add p,rpow_natCast,div_pow,one_pow,
      div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hv,g]
  | succ n ih =>
    have h : (2:ℝ)*↑(k/2)+↑(k%2)=(k:ℝ) := by exact_mod_cast Nat.div_add_mod k 2
    rw [roots,show ((k:ℝ)+z)/2^(n+1) =
         ((↑(k/2):ℝ)+(z+↑(k%2))/2)/2^n by
          rw [pow_succ];field_simp;linarith only [h]]
    exact ih _ _ _ (upStep hd hs (k%2) z hv)

theorem upper_power {d S : ℕ} (hd : 0<d) (hs : 0<S)
    (n k : ℕ) {a : ℝ} (le : (k:ℝ)/2^n ≤ a) :
    (S:ℝ)*(1/(d:ℝ))^a ≤ roots S d n k S := by
  have e := roots_sound hd hs n k S 0 (by simp)
  rw [add_zero] at e
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) e
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast hd) |>.trans (by norm_num)) le
#print axioms upper_power


open Finset

/-- Clear the common denominator in the dual inequality. Zero weights need
no logarithm estimate since Lean defines log 0 = 0 and all such terms vanish. -/
theorem normalize {I : Type} (s : Finset I) (w m : I → ℝ)
    {W a U : ℝ} (p : 0<W) (tot : ∑ i ∈ s, w i = W)
    (price : W*log W - ∑ i ∈ s, w i*log (w i) + a*(∑ i ∈ s, w i*log (m i)) > W*U) :
    U < -(∑ i ∈ s, w i/W*log (w i/W)) + a*∑ i ∈ s, w i/W*log (m i) := by
  have h (i : I) : W*(w i/W*log (w i/W)) = w i*log (w i)-w i*log W := by
    by_cases e : w i=0
    · simp [e]
    rw [← mul_assoc,mul_div_cancel₀ _ p.ne',log_div e p.ne',mul_sub]
  have b (i : I) : W*(w i/W*log (m i)) = w i*log (m i) := by
    rw [← mul_assoc,mul_div_cancel₀ _ p.ne']
  apply lt_of_mul_lt_mul_left _ p.le
  rw [mul_add,mul_neg,mul_left_comm W a,mul_sum,mul_sum]
  simp_rw [h,b]
  rw [sum_sub_distrib,← sum_mul,tot]
  linarith only [price]

theorem weightedTest {I : Type} (s : Finset I) (w m H L : I → ℝ)
    {W a U Wlo Uhi K : ℝ} (p : 0<W) (tot : ∑ i ∈ s, w i = W)
    (nw : ∀ i ∈ s, 0≤w i) (pa : 0≤a) (pk : 0<K)
    (ent : Wlo ≤ K*log W) (top : K*U ≤ Uhi)
    (weights : ∀ i ∈ s, 0<w i → K*log (w i) ≤ H i)
    (slopes : ∀ i ∈ s, L i ≤ K*log (m i))
    (test : W*Wlo - ∑ i ∈ s, w i*H i + a*(∑ i ∈ s, w i*L i) > W*Uhi) :
    U < -(∑ i ∈ s, w i/W*log (w i/W)) + a*∑ i ∈ s, w i/W*log (m i) := by
  have x : K*(∑ i ∈ s, w i*log (w i)) ≤ ∑ i ∈ s, w i*H i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rcases (nw i hi).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul,mul_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (weights i hi e) e.le
  have y : (∑ i ∈ s, w i*L i) ≤ K*(∑ i ∈ s, w i*log (m i)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (slopes i hi) (nw i hi)
  apply normalize s w m p tot
  apply lt_of_mul_lt_mul_left _ pk.le
  linarith only [test,x,mul_le_mul_of_nonneg_left y pa,mul_le_mul_of_nonneg_left ent p.le,
    mul_le_mul_of_nonneg_left top p.le]
#print axioms weightedTest
end PriceBounds
end
noncomputable section
namespace PriceBounds
open Real Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
def S : ℕ := 2^112
def R : ℕ := 2^64
def K : ℝ := R / log 2
lemma pS : 0<S := by unfold S; positivity
lemma pR : 0<R := by unfold R; positivity
lemma p2 : 0<log 2 := log_pos (by norm_num)
lemma pK : 0<K := div_pos (by exact_mod_cast pR) p2

def low (x : ℕ) := R*x.log2 + digits S 64 (S*x/2^x.log2)
def hiExp (x : ℕ) := if 2^x.log2 = x then x.log2 else x.log2+1
def high (x : ℕ) := R*hiExp x - digits S 64 (S*2^hiExp x/x)
lemma rReal : (R:ℝ) = 2^64 := by unfold R; rw [Nat.cast_pow,Nat.cast_ofNat]


lemma castSub (m n : ℕ) : (m:ℝ)-n ≤ ↑(m-n) := by
  have h : (m:ℝ) ≤ ↑(m-n)+(n:ℝ) := by exact_mod_cast (show m ≤ m-n+n by omega)
  exact sub_le_iff_le_add.mpr h

lemma lower (x : ℕ) (h : 0<x) : (low x:ℝ) ≤ K*log x := by
  have p : (0:ℝ)<x := by exact_mod_cast h
  have a := lower_log pS (by positivity) (Nat.log2_self_le h.ne') 64 x.log2 (log x)
    (by rw [log_div p.ne' (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow];ring)
  rw [low,Nat.cast_add,Nat.cast_mul,K,div_mul_eq_mul_div,le_div_iff₀ p2,rReal]
  exact a

lemma upper (x : ℕ) (h : 0<x) : K*log x ≤ (high x:ℝ) := by
  have p : (0:ℝ)<x := by exact_mod_cast h
  have hx : x ≤ 2^hiExp x := by
    unfold hiExp
    split
    · exact le_of_eq (by symm;assumption)
    exact Nat.lt_log2_self.le
  have a := lower_log pS h hx 64 (-(hiExp x:ℝ)) (-log x)
    (by rw [log_div (by positivity) p.ne',Nat.cast_pow,Nat.cast_ofNat,log_pow];ring)
  apply le_trans _ (castSub (R*hiExp x) _)
  rw [K,div_mul_eq_mul_div,div_le_iff₀ p2,Nat.cast_mul,rReal]
  linarith only [a]

def capPower (n t d : ℕ) := roots S d 64 (n*R/t) S
def mag (n t : ℕ) := 5*S + 30*capPower n t 2 + 10*capPower n t 4 +
  20*capPower n t 6 + 5*capPower n t 24
def top (n t : ℕ) := high (mag n t) - 112*R
def U (a : ℝ) := 5+30*(1/2:ℝ)^a+10*(1/4:ℝ)^a+20*(1/6:ℝ)^a+5*(1/24:ℝ)^a

lemma cap_le (n t d : ℕ) (ht : 0<t) (hd : 0<d) :
    (S:ℝ)*(1/(d:ℝ))^((n:ℝ)/t) ≤ capPower n t d := by
  apply upper_power hd pS
  rw [← rReal,div_le_div_iff₀ (by exact_mod_cast pR : (0:ℝ)<R) (by exact_mod_cast ht)]
  exact_mod_cast Nat.div_mul_le_self (n*R) t

lemma upperU (n t : ℕ) (ht : 0<t) : K*log (U ((n:ℝ)/t)) ≤ top n t := by
  have h : 0<mag n t := by have := pS;unfold mag;positivity
  have sp : (0:ℝ)<S := by exact_mod_cast pS
  have m : (S:ℝ)*U ((n:ℝ)/t) ≤ mag n t := by
    have a := cap_le n t 2 ht (by decide)
    have b := cap_le n t 4 ht (by decide)
    have c := cap_le n t 6 ht (by decide)
    have d := cap_le n t 24 ht (by decide)
    unfold mag U
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at *
    linarith only [a,b,c,d]
  have r := log_le_log (mul_pos sp (by unfold U;positivity)) m
  rw [log_mul sp.ne' (by unfold U;positivity)] at r
  have qs : K*log S = ↑(112*R : ℕ) := by
    rw [show (S:ℝ) = 2^112 by unfold S;rw [Nat.cast_pow,Nat.cast_ofNat],log_pow,
      K,Nat.cast_mul]
    have := p2
    field_simp
  apply le_trans _ (castSub _ _)
  linarith only [qs,upper _ h,mul_le_mul_of_nonneg_left r pK.le]

#print axioms lower
#print axioms upper
#print axioms upperU

variable {ι : Type}
def test (w G B : ι → ℕ) (n t : ℕ) (sumN : (ι → ℕ) → ℕ) : Bool :=
  let W := sumN w
  decide (sumN (fun i => w i * high (w i))*t + n*sumN (fun i => w i*B i) +
     W*t*top n t < W*low W*t + n*sumN (fun i => w i*G i))

theorem payout (s : Finset ι) (w G B : ι → ℕ) (m : ι → ℝ)
    {n t : ℕ} (ht : 0<t) (p : 0<∑ i ∈ s, w i)
    (slopes : ∀ i ∈ s, (G i:ℝ)-B i + K*log (24/625) ≤ K*log (m i))
    (ok : test w G B n t (fun f => ∑ i ∈ s, f i) = true) :
    log ((24/625:ℝ)^((n:ℝ)/t) * U ((n:ℝ)/t)) <
    -(∑ i ∈ s, ((w i:ℝ)/↑(∑ j ∈ s, w j))*log ((w i:ℝ)/↑(∑ j ∈ s, w j))) +
      ((n:ℝ)/t)*∑ i ∈ s, ((w i:ℝ)/↑(∑ j ∈ s, w j))*log (m i) := by
  let W := ∑ i ∈ s, w i
  let a := (n:ℝ)/t
  have pw : (0:ℝ)<W := by exact_mod_cast p
  have pt : (0:ℝ)<t := by exact_mod_cast ht
  have tot : ∑ i ∈ s, (w i:ℝ) = W := by rw [← Nat.cast_sum]
  have u : K*log ((24/625:ℝ)^a*U a) ≤ ↑(top n t)+a*(K*log (24/625)) := by
    rw [log_mul (by positivity) (by unfold U;positivity),log_rpow (by norm_num)]
    dsimp [a]
    linarith only [upperU n t ht]
  refine weightedTest s (fun i => w i) m (fun i => high (w i))
    (fun i => (G i:ℝ)-B i+K*log (24/625)) pw tot (by intros;positivity)
    (by positivity) pK (lower _ p) u (fun i _ h => upper _ (by exact_mod_cast h)) slopes ?_
  have e : ∑ i ∈ s, (w i:ℝ) * ((G i:ℝ)-B i+K*log (24/625)) =
      (∑ i ∈ s, (w i:ℝ)*G i) - (∑ i ∈ s, (w i:ℝ)*B i) + W*(K*log (24/625)) := by
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,tot]
  have r : (∑ i ∈ s, (w i:ℝ)*high (w i))*t + n*(∑ i ∈ s, (w i:ℝ)*B i) +
      (W:ℝ)*t*top n t < (W:ℝ)*low W*t + n*(∑ i ∈ s, (w i:ℝ)*G i) := by
    unfold test at ok
    dsimp only at ok
    exact_mod_cast of_decide_eq_true ok
  rw [e]
  unfold a
  apply lt_of_mul_lt_mul_right _ pt.le
  field_simp
  linarith only [r]

#print axioms payout


end PriceBounds
end

noncomputable section
namespace PriceBounds
open Cell Replay Real Finset FourFive Transition
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def good (x : I → ℕ) (z : Atom) : ℕ := low 625 + ∑ i, z i*low (x i)
def cost (D : ℕ) (z : Atom) : ℕ := high (denom z) + ∑ i, z i * high D
def vec (x : I → ℕ) (D : ℕ) : Point := fun i => (x i:ℝ)/D
def grid (M : Mat) (D : ℕ) : Simplex := fun k => vec (M k) D

lemma logMass (x : I → ℕ) {D : ℕ} (d : 0<D) (px : ∀ i, 0<x i) (z : Atom) :
    (good x z:ℝ) - cost D z + K*log (24/625) ≤
      K*log (Rounding.multinomial 4 (vec x D) z) := by
  have pd : 0<denom z := by unfold denom;positivity
  have pos : ∀ i, (0:ℝ)<x i := by intro i;exact_mod_cast px i
  have dp : (0:ℝ)<D := by exact_mod_cast d
  have eq : Rounding.multinomial 4 (vec x D) z =
      24*((∏ i, (vec x D i)^z i)/(denom z:ℝ)) := by
    have f : (∏ i, ((z i).factorial:ℝ)) = denom z := by
      simp [denom, Fin.prod_univ_succ]
    unfold Rounding.multinomial
    rw [prod_div_distrib,f]
    norm_num [Nat.factorial]
  have vp (i : I) : 0<vec x D i := div_pos (pos i) dp
  have pr : 0 < ∏ i, vec x D i ^ z i := prod_pos (fun i _ => pow_pos (vp i) _)
  have pq : (0:ℝ)<denom z := by exact_mod_cast pd
  rw [eq,log_mul (by norm_num) (div_pos pr pq).ne',log_div pr.ne' pq.ne',
    log_prod (fun i _ => (pow_pos (vp i) _).ne'),log_div (by norm_num) (by norm_num)]
  have e : ∀ i, log ((vec x D i)^z i) = z i * (log (x i)-log D) := by
    intro i
    rw [log_pow,vec,log_div (pos i).ne' dp.ne']
  simp_rw [e]
  have s : (∑ i, (z i:ℝ)*↑(low (x i))) - (∑ i, (z i:ℝ)*↑(high D)) ≤
      K * ∑ i, (z i:ℝ)*(log (x i)-log D) := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sub,mul_left_comm K,mul_sub K]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (lower _ (px i)) (upper _ d)) (by positivity)
  unfold good cost
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
  have a := lower 625 (by decide)
  rw [Nat.cast_ofNat] at a
  linarith only [a,upper _ pd,s]

def sumN (f : Atom → ℕ) : ℕ := ((counts 5 4).map f).sum

lemma sumEq : sumN = fun f => ∑ z ∈ Direct.outcomes (Fin 5) 4, f z := by
  funext f
  have full : Direct.outcomes (Fin 5) 4 = (counts 5 4).toFinset := by
    ext z
    rw [Direct.memOut,List.mem_toFinset,countsMem]
    rfl
  rw [full,List.sum_toFinset _ (countsNodup 5 4)]
  rfl

def paid (w : Atom → ℕ) (M : Mat) (D l h t : ℕ) : Bool :=
  decide (0<D ∧ 0<t ∧ 0<sumN w) && five fun k =>
    (five fun i => decide (0<M k i)) &&
    test w (good (M k)) (cost D) l t sumN &&
    test w (good (M k)) (cost D) h t sumN

theorem paidPrice {w : Atom → ℕ} {M : Mat} {D l h t : ℕ}
    (ok : paid w M D l h t = true) :
    Replay.Price (grid M D) ((l:ℝ)/t) ((h:ℝ)/t) := by
  rw [paid,Bool.and_eq_true,decide_eq_true_eq,sumEq] at ok
  obtain ⟨⟨d,pt,pw⟩,rows⟩ := ok
  let W := ∑ z ∈ Direct.outcomes (Fin 5) 4, w z
  have pp : (0:ℝ)<W := by exact_mod_cast pw
  refine ⟨fun z => (w z:ℝ)/W,⟨by intros;positivity,?_⟩,?_⟩
  · rw [← sum_div,← Nat.cast_sum]
    exact div_self pp.ne'
  rintro _ ⟨k,rfl⟩ a ha
  have row := unpack rows k
  rw [Bool.and_eq_true,Bool.and_eq_true] at row
  have pos (i : I) : 0<M k i := of_decide_eq_true (unpack row.1.1 i)
  obtain ⟨n,rfl,e⟩ : ∃ n : ℕ, a=(n:ℝ)/t ∧
      test w (good (M k)) (cost D) n t (fun f => ∑ z ∈ Direct.outcomes (Fin 5) 4, f z) = true := by
    rcases ha with rfl|ha
    · exact ⟨l,rfl,row.1.2⟩
    exact ⟨h,ha,row.2⟩
  have uni : Direct.powerSum ((n:ℝ)/t) (List.replicate 4 u) =
      (24/625:ℝ)^((n:ℝ)/t) * U ((n:ℝ)/t) := by
    change Direct.powerSum _ (draws 1 1) = _
    rw [exactPower,uniformScore]
    rfl
  rw [uni]
  exact payout _ w _ _ _ pt pw (fun z _ => logMass (M k) d pos z) e

#print axioms paidPrice

/-- Reverse-lexicographic address of a weak composition. The checker accepts
any natural function on counts, so injectivity is not needed for soundness. -/
def index (z : Atom) : ℕ :=
  (z 1+z 2+z 3+z 4+3).choose 4 + (z 2+z 3+z 4+2).choose 3 +
    (z 3+z 4+1).choose 2 + z 4
def word (code : ℕ) (z : Atom) := (code >>> (50*index z)) % (2^50)

def size (p : Plan) := tally 1 0 0 p

/-- Weighted leaves use zero-based preorder ranks. Only time splits change
the endpoints. A spatial split doubles the shared denominator. -/
def checkAt : Plan → Mat → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .W, M, D, l, h, t, j, code => decide (j=0) && paid (word code) M D l h t
  | .L, _, _, _, _, _, _, _ => false
  | .B, _, _, _, _, _, _, _ => false
  | .cut op x y, M, D, l, h, t, j, code =>
    if timed op then
      if j < size x then checkAt x M D (2*l) (l+h) (2*t) j code
      else checkAt y M D (l+h) (2*h) (2*t) (j-size x) code
    else
      if j < size x then checkAt x (half M (pair op).1 (pair op).2) (2*D) l h t j code
      else checkAt y (half M (pair op).2 (pair op).1) (2*D) l h t (j-size x) code

def Bills (p : Plan) (M : Mat) (D l h t : ℕ) :=
  ∀ j, j<size p → ∃ code, checkAt p M D l h t j code = true

lemma fork (x y : Plan) (F G : ℕ → ℕ → Bool)
    (ok : ∀ j, j<size x+size y →
       ∃ code, (if j<size x then F j code else G (j-size x) code) = true) :
    (∀ j, j<size x → ∃ code, F j code = true) ∧
    (∀ j, j<size y → ∃ code, G j code = true) := by
  constructor
  · intro j hj
    obtain ⟨c,hc⟩ := ok j (by omega)
    exact ⟨c,by rwa [ite_eq_left hj] at hc⟩
  intro j hj
  obtain ⟨c,hc⟩ := ok (j+size x) (by omega)
  rw [ite_eq_right (by omega),Nat.add_sub_cancel] at hc
  exact ⟨c,hc⟩

lemma gridHalf (M : Mat) (D : ℕ) (i j : I) :
    halfCell (grid M D) i j = grid (half M i j) (2*D) := by
  funext k a
  unfold halfCell grid vec Replay.half
  split <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div_swap] <;> ring

lemma cutSize (op : Split) (x y : Plan) : size (.cut op x y) = size x + size y := rfl

theorem bills_sound (p : Plan) (M : Mat) (D l h t : ℕ) (ok : Bills p M D l h t) :
    Prices p (grid M D) ((l:ℝ)/t) ((h:ℝ)/t) := by
  induction p generalizing M D l h t with
  | L => trivial
  | B => trivial
  | W =>
    obtain ⟨c,hc⟩ := ok 0 (by decide)
    rw [checkAt,Bool.and_eq_true] at hc
    exact paidPrice hc.2
  | cut op x y ix iy =>
    unfold Bills at ok
    simp only [cutSize,checkAt] at ok
    rw [Prices]
    by_cases e : timed op = true
    · simp only [e,ite_true] at ok ⊢
      have z := fork x y (checkAt x M D (2*l) (l+h) (2*t))
        (checkAt y M D (l+h) (2*h) (2*t)) ok
      have fst := ix _ _ _ _ _ z.1
      have snd := iy _ _ _ _ _ z.2
      have eq (j : ℕ) : (↑(2*j:ℕ):ℝ) / ↑(2*t:ℕ) = (j:ℝ)/t := by
        rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by norm_num)]
      have mid : (↑(l+h:ℕ):ℝ)/↑(2*t:ℕ) = ((l:ℝ)/t+h/t)/2 := by
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div_swap]
        ring
      rw [eq,mid] at fst
      rw [eq,mid] at snd
      exact ⟨fst,snd⟩
    simp only [ite_eq_right e] at ok ⊢
    have z := fork x y (checkAt x (half M (pair op).1 (pair op).2) (2*D) l h t)
      (checkAt y (half M (pair op).2 (pair op).1) (2*D) l h t) ok
    rw [gridHalf,gridHalf]
    exact ⟨ix _ _ _ _ _ z.1,iy _ _ _ _ _ z.2⟩
#print axioms bills_sound

lemma gridOrigin : grid origin 1920 = Cell.root := by
  funext k i
  have e : ((1620 / (k.val+1) : ℕ):ℝ) = 1620 / ((k.val:ℝ)+1) := by
    rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 by omega)
      with e|e|e|e|e <;> norm_num [e]
  unfold grid vec origin Cell.root
  split
  · rw [Nat.cast_add,e]; push_cast; field_simp; ring
  norm_num

def lowerAt := checkAt Replay.Lower.root origin 1920 445000000 1362064664 100000000
def windowAt := checkAt Replay.Window.root origin 1920 1362064664 1362064665 100000000

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

structure Remaining : Prop where
  lower : ∀ j, j < 36112 → j ≠ 34424 → ∃ code, lowerAt j code = true
  window : ∀ j, j < 1228 → j ≠ 782 → ∃ code, windowAt j code = true




def windowCode : ℕ := 77257209585497672166064234062191976536348018660050389679224707693850007942856713566591260512912373210480349992812184279653377231027111391015441296022249105860312924885940300971709726934021929767889656634952537636226855380716168644959834220161637089093486214395797870713594760825101395347545274354863873217085090105703575344561402318882603391744907592780365137135209279714323654632597818419087724698195478176371214947310148074844775696752561631435155765749755162086346576393260498658179644546387317927737178791975492484190345975549264867793517462528847982528691712224476091400305126003118672063341565103670825116017161311625512693750620223405037509363616975507850315364830501162515791360285901129752366512842865316014078395745371556421202934694885628356870066906962378103465017434935801234254876976893671598334860974467018919230442992473101082605556360263939791006260589013399249502347355189147963618960909389136769829633275992047994275680777366667269
theorem windowAccepted : windowAt 782 windowCode = true := by decide +kernel
#print axioms windowAccepted

def lowerCode : ℕ := 107106586016258119115723904968841883911100514213818023335735310205706489027143371264412215727724506611529036539082868119214356301547031756457403927894938115870032619350243107074346234256523737896487784236233369236213462638881721749579488369792087621134850496618111239094569193547283580027791046828816436959764318464514268872324442343953260019369614503828933092235697980535491120846489039670988308225863576472881759067263557378628148815711389053218026432595918841044821155532065794952282574099860535094767853179542868806911772890982647297218475729172930676417828400592530091499641763602527868066995823753369510027061228934010408086397884933448984457074167769824712084521228153975159041494900364428701391683232302019829104929524021374487970057298583675377863323559095820347493098597363026618960581256342569602871439748465807353804718143316932686931656071390928764188281569814027190444541470179414891803277939315178645984199270251264656856878566564954117
theorem lowerAccepted : lowerAt 34424 lowerCode = true := by decide +kernel
#print axioms lowerAccepted

theorem toWeighted (data : Remaining) : Replay.Weighted := by
  have lb : Bills Replay.Lower.root origin 1920 445000000 1362064664 100000000 := by
    intro j hj
    rw [size,Replay.Lower.shape.2.1] at hj
    by_cases he : j=34424
    · subst j; exact ⟨lowerCode,lowerAccepted⟩
    exact data.lower j hj he
  have wb : Bills Replay.Window.root origin 1920 1362064664 1362064665 100000000 := by
    intro j hj
    rw [size,Replay.Window.shape.2.1] at hj
    by_cases he : j=782
    · subst j; exact ⟨windowCode,windowAccepted⟩
    exact data.window j hj he
  have l := bills_sound _ _ _ _ _ _ lb
  have h := bills_sound _ _ _ _ _ _ wb
  have el : (1362064664:ℕ)/(100000000:ℝ) = left := by norm_num [left]
  have eh : (1362064665:ℕ)/(100000000:ℝ) = right := by norm_num [right]
  have eb : (445000000:ℕ)/(100000000:ℝ) = (4.45:ℝ) := by norm_num
  rw [gridOrigin,show (↑(100000000:ℕ):ℝ)=100000000 by norm_num,eb,el] at l
  rw [gridOrigin,show (↑(100000000:ℕ):ℝ)=100000000 by norm_num,el,eh] at h
  exact ⟨l,h⟩
#print axioms toWeighted
end PriceBounds
end


noncomputable section
namespace Replay
open Transition FourFive

theorem fromIntegers (data : PriceBounds.Remaining) :
    (left < order nLo ∧ order nLo < firstLoss ∧ firstLoss < order nHi ∧ order nHi < right) ∧
    (∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (six x) ∧
      ∀ xs : List Q5, Optimal firstLoss xs ↔ ∃ i : Option (Fin 5), xs = six x i) ∧
    (∀ a : ℝ, 3≤a → a<firstLoss → ∀ xs : List Q5, Optimal a xs ↔ xs = uniform) ∧
    (∀ a : ℝ, firstLoss<a → a≤right →
      ∃ x : ℝ, 1/5 < x ∧ x < 1 ∧ Function.Injective (spike x) ∧
        ∀ xs : List Q5, Optimal a xs ↔ ∃ i : Fin 5, xs = List.replicate 4 (spike x i)) ∧
    (∃ q : Q5, Contact firstLoss q ∧
      ∀ (a : ℝ) (p : Q5), Contact a p → a = firstLoss ∧ p = q) :=
  fromPrices (PriceBounds.toWeighted data)
#print axioms fromIntegers
end Replay
end
