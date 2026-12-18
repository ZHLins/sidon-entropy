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
namespace Growth
open Finset Real Filter Topology Rounding
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
def c (j : ℕ) := (j:ℝ) * log (((j:ℝ)+1)/j)
def L (j : ℕ) (x : ℝ) := log (b j) + (x-j)*c j
def B (x : ℝ) := L ⌊x⌋₊ x
def F (r x : ℝ) := B x - r*log x
lemma bp (j : ℕ) : 0<b j := by
  by_cases h : j=0
  · norm_num [h,b]
  exact bpos _ (Nat.pos_of_ne_zero h)

lemma step (j : ℕ) : log (b (j+1)) = log (b j)+c j := by
  by_cases h : j=0
  · norm_num [h,b,c]
  have p : (0:ℝ)<j := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [Direct.bStep j (Nat.pos_of_ne_zero h),log_mul (bp _).ne' (by positivity),log_pow,c]

lemma cb (j : ℕ) (h : 0<j) : (j:ℝ)/(j+1)<c j ∧ c j<1 := by
  have p : (0:ℝ)<j := by exact_mod_cast h
  let x := ((j:ℝ)+1)/j
  have hx : 1<x := (one_lt_div p).mpr (by linarith)
  have a := log_lt_sub_one_of_pos (by linarith : 0<x) hx.ne'
  have d := log_lt_sub_one_of_pos (by positivity : 0<x⁻¹) (by simpa using hx.ne')
  rw [log_inv] at d
  unfold c
  constructor
  · have u := mul_lt_mul_of_pos_left d p
    unfold x at u
    rw [inv_div] at u
    field_simp at u ⊢
    linarith
  have u := mul_lt_mul_of_pos_left a p
  unfold x at u
  field_simp at u
  linarith

lemma cm : StrictMono c := by
  intro j k h
  have pk : 0<k := Nat.zero_lt_of_lt h
  by_cases e : j=0
  · rw [e,show c 0=0 by simp [c]]
    exact lt_trans (by positivity) (cb k pk).1
  have pj := Nat.pos_of_ne_zero e
  have a := log_lt_log (by positivity) (Direct.grow pj h)
  rw [log_pow,log_pow] at a
  exact a
lemma c0 (j : ℕ) : 0≤c j := by simpa [show c 0=0 by simp [c]] using cm.monotone (Nat.zero_le j)
lemma c1 (j : ℕ) : c j<1 := by
  by_cases h : j=0
  · simp [h,c]
  exact (cb j (Nat.pos_of_ne_zero h)).2


lemma jump (j : ℕ) (x : ℝ) : L (j+1) x - L j x = (x-(j+1))*(c (j+1)-c j) := by
  unfold L
  rw [step,Nat.cast_add,Nat.cast_one]
  ring

lemma line_le (j : ℕ) {x : ℝ} (hx : 0≤x) : L j x ≤ B x := by
  let k := ⌊x⌋₊
  have a : (k:ℝ) ≤ x := Nat.floor_le hx
  have d : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  change L j x ≤ L k x
  rcases le_total j k with h|h
  · refine Nat.decreasingInduction (motive:=fun i _ => L i x ≤ L k x) ?_ le_rfl h
    intro i hi ih
    have v : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    apply le_trans _ ih
    rw [← sub_nonneg,jump]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (cm.monotone (Nat.le_succ _)))
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have v : (k:ℝ)≤ i := by exact_mod_cast hi
    apply le_trans _ ih
    rw [← sub_nonpos,jump]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (cm.monotone (Nat.le_succ _)))

lemma segment {j : ℕ} {x : ℝ} (l : (j:ℝ)≤x) (h : x≤(j:ℝ)+1) : B x = L j x := by
  rcases h.eq_or_lt with e|e
  · subst x
    have f : ⌊(j:ℝ)+1⌋₊ = j+1 := by rw [← Nat.cast_succ,Nat.floor_natCast]
    unfold B
    rw [f,← sub_eq_zero,jump,sub_self,zero_mul]
  unfold B
  rw [(Nat.floor_eq_iff ((Nat.cast_nonneg j).trans l)).mpr ⟨l,e⟩]

lemma Bnat (j : ℕ) : B j = log (b j) := by simp [B,L]
lemma BL {x y : ℝ} (px : 0≤x) (py : 0≤y) : |B x-B y| ≤ |x-y| := by
  have one {u v : ℝ} (p : 0≤v) : B u-B v ≤ |u-v| := by
    have h := line_le ⌊u⌋₊ p
    have e : B u - L ⌊u⌋₊ v = (u-v)*c ⌊u⌋₊ := by unfold B L;ring
    exact (sub_le_sub_left h _).trans (e.le.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (c0 _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (c1 _).le)))
  exact abs_sub_le_iff.mpr ⟨one py, by rw [abs_sub_comm];exact one px⟩

structure Center (r x : ℝ) : Prop where
  pos : 0<x
  lo : ∀ j : ℕ, (j:ℝ)<x → c j ≤ r/x
  hi : ∀ j : ℕ, x<(j:ℝ)+1 → r/x ≤ c j

lemma flat {r : ℝ} {j : ℕ} (l : ((j:ℝ)+1)*c j ≤ r)
    (u : r ≤ ((j:ℝ)+1)*c (j+1)) : Center r (j+1) := by
  refine ⟨by positivity,fun i h => ?_,fun i h => ?_⟩
  · have v : i<j+1 := by exact_mod_cast h
    apply (cm.monotone (show i≤j by omega)).trans
    rw [le_div_iff₀ (by positivity),mul_comm]; exact l
  have v : j+1< i+1 := by exact_mod_cast h
  apply le_trans _ (cm.monotone (show j+1≤ i by omega))
  rw [div_le_iff₀ (by positivity),mul_comm];exact u

lemma rising {r : ℝ} {j : ℕ} (l : (j:ℝ)*c j < r)
    (u : r < ((j:ℝ)+1)*c j) :
    Center r (r/c j) ∧ (j:ℝ)<r/c j ∧ r/c j<(j:ℝ)+1 := by
  have p : 0<c j := by linarith
  have ll := (lt_div_iff₀ p).mpr l
  have uu := (div_lt_iff₀ p).mpr u
  have pr : 0<r := (by positivity : (0:ℝ)≤j*c j).trans_lt l
  have e : r/(r/c j)=c j := by field_simp
  refine ⟨⟨by positivity, fun i h => ?_,fun i h => ?_⟩,ll,uu⟩
  · rw [e]
    have q : i<j+1 := by exact_mod_cast h.trans uu
    exact cm.monotone (by omega)
  rw [e]
  have q : j< i+1 := by exact_mod_cast ll.trans h
  exact cm.monotone (by omega)

lemma bands {r : ℝ} (hr : 0<r) :
    (∃ j : ℕ, ((j:ℝ)+1)*c j ≤ r ∧ r ≤ ((j:ℝ)+1)*c (j+1)) ∨
    (∃ j : ℕ, (j:ℝ)*c j < r ∧ r < ((j:ℝ)+1)*c j) := by
  classical
  have witness : ∃ j : ℕ, r ≤ (j:ℝ)*c j := by
    obtain ⟨j,h⟩ := exists_nat_gt (r+1)
    have p : (0:ℝ)<j := by linarith
    have u := (cb j (by exact_mod_cast p)).1
    have e := (div_lt_iff₀ (by positivity)).mp u
    exact ⟨j,by linarith [c1 j]⟩
  have q := Nat.find_spec witness
  obtain ⟨j,hj⟩ : ∃ j, Nat.find witness = j+1 := by
    cases e : Nat.find witness with
    | zero => rw [e,Nat.cast_zero,zero_mul] at q;linarith
    | succ j => exact ⟨j,rfl⟩
  have l := lt_of_not_ge (Nat.find_min witness (show j<Nat.find witness by omega))
  rw [hj,Nat.cast_succ] at q
  rcases le_or_gt (((j:ℝ)+1)*c j) r with h|h
  · exact Or.inl ⟨j,h,q⟩
  exact Or.inr ⟨j,l,h⟩

lemma existsCenter {r : ℝ} (hr : 0<r) : ∃ x, Center r x := by
  rcases bands hr with ⟨j,h,q⟩ | ⟨j,l,h⟩
  · exact ⟨_,flat h q⟩
  exact ⟨_,(rising l h).1⟩


variable {r t x y z : ℝ}
lemma Center.cross (a : Center r x) (d : Center t y) (h : x<y) : r/x ≤ t/y :=
  (a.hi _ (Nat.lt_floor_add_one x)).trans (d.lo _ ((Nat.floor_le a.pos.le).trans_lt h))

lemma Center.bound (a : Center r x) (d : Center t y) (pr : 0<r) (h : x<y) :
    y ≤ t*x/r := (le_div_iff₀ pr).mpr (by
      rw [mul_comm]; exact (div_le_div_iff₀ a.pos d.pos).mp (a.cross d h))

lemma Center.unique (a : Center r x) (d : Center r y) (pr : 0<r) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have e := a.bound d pr h
    rw [mul_div_cancel_left₀ _ pr.ne'] at e;linarith
  · exact h
  have e := d.bound a pr h
  rw [mul_div_cancel_left₀ _ pr.ne'] at e;linarith

def center (r : ℝ) := if h : 0<r then (existsCenter h).choose else 0
lemma ctr (p : 0<r) : Center r (center r) := by
  rw [center,dite_eq_left p];exact (existsCenter p).choose_spec

theorem flatBand {j : ℕ} (pr : 0<r) (lo : ((j:ℝ)+1)*c j ≤ r)
    (hi : r ≤ ((j:ℝ)+1)*c (j+1)) : center r = j+1 := (ctr pr).unique (flat lo hi) pr
theorem slopedBand {j : ℕ} (lo : (j:ℝ)*c j < r)
    (hi : r < ((j:ℝ)+1)*c j) :
    center r = r/c j ∧ (j:ℝ)<center r ∧ center r<(j:ℝ)+1 := by
  have pr := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) (c0 j)) lo
  obtain ⟨a,b,d⟩ := rising lo hi
  rw [(ctr pr).unique a pr]
  exact ⟨rfl,b,d⟩

lemma before (pz : 0<z) : ∃ k : ℕ, (k:ℝ)<z ∧ z≤(k:ℝ)+1 := by
  have p : 0<⌈z⌉₊ := Nat.ceil_pos.mpr pz
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have a := Nat.le_ceil z
  have b := Nat.ceil_lt_add_one pz.le
  rw [h,Nat.cast_succ] at a b
  exact ⟨k,by linarith,a⟩

lemma Center.range (a : Center r x) (pr : 0<r) : r<x ∧ x<r+1 := by
  have v := a.hi _ (Nat.lt_floor_add_one x)
  have h := (div_lt_one a.pos).mp (v.trans_lt (c1 _))
  obtain ⟨j,b,d⟩ := before a.pos
  have w := (le_div_iff₀ a.pos).mp (a.lo _ b)
  by_cases e : j=0
  · simp [e] at d;exact ⟨h,by linarith⟩
  have g := (div_lt_iff₀ (by positivity)).mp (cb j (Nat.pos_of_ne_zero e)).1
  exact ⟨h,by nlinarith only [g,w,mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr (c1 j).le)]⟩

lemma right (pr : 0<r) (a : Center r x) (h : x≤y) (lt : y<z) : F r y < F r z := by
  have py := a.pos.trans_le h
  have pz := py.trans lt
  have b := a.hi _ (h.trans_lt (Nat.lt_floor_add_one y))
  have e := (div_le_div_of_nonneg_left pr.le a.pos h).trans b
  have l := log_lt_sub_one_of_pos (div_pos pz py) ((one_lt_div py).mpr lt).ne'
  rw [log_div pz.ne' py.ne',div_sub_one py.ne'] at l
  have g := mul_lt_mul_of_pos_left l pr
  rw [← mul_div_assoc,mul_comm r (z-y),mul_div_assoc] at g
  have k := g.trans_le (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr lt.le))
  have f := line_le ⌊y⌋₊ pz.le
  unfold F
  rw [show B y = L ⌊y⌋₊ y from rfl]
  unfold L at f ⊢
  linarith only [k,f]

lemma left (pr : 0<r) (a : Center r x) (py : 0<y) (lt : y<z) (h : z≤x) :
    F r z < F r y := by
  have pz := py.trans lt
  obtain ⟨j,b,d⟩ := before pz
  have e := (a.lo j (b.trans_le h)).trans (div_le_div_of_nonneg_left pr.le pz h)
  have l := log_lt_sub_one_of_pos (div_pos py pz) ((div_lt_one pz).mpr lt).ne
  rw [log_div py.ne' pz.ne',div_sub_one pz.ne'] at l
  have g := mul_lt_mul_of_pos_left l pr
  rw [← mul_div_assoc,mul_comm r (y-z),mul_div_assoc] at g
  have k := g.trans_le (mul_le_mul_of_nonpos_left e (sub_nonpos.mpr lt.le))
  have f := line_le j py.le
  unfold F
  rw [segment b.le d]
  unfold L at f ⊢
  linarith only [k,f]

theorem strictMin (pr : 0<r) (py : 0<y) (ne : y ≠ center r) :
    F r (center r) < F r y := by
  rcases ne.lt_or_gt with h|h
  · exact left pr (ctr pr) py h le_rfl
  exact right pr (ctr pr) le_rfl h
#print axioms flatBand
#print axioms slopedBand
#print axioms strictMin


def Grid (r n : ℝ) (s : ℕ) : Prop :=
  0<s ∧ ∀ m : ℕ, 0<m → F r (s/n) ≤ F r (m/n)

theorem close {n : ℝ} {s : ℕ} (pr : 0<r) (pn : 0<n) (g : Grid r n s) :
    |(s:ℝ)/n-center r| < 1/n := by
  have p := (ctr pr).pos
  have ps : (0:ℝ)<s := by exact_mod_cast g.1
  rw [abs_lt]
  constructor
  · by_contra! h
    have e : (↑(s+1:ℕ):ℝ)/n ≤ center r := by rw [Nat.cast_succ,add_div];linarith
    exact (left pr (ctr pr) (div_pos ps pn)
      (div_lt_div_of_pos_right (by push_cast;linarith) pn) e).not_ge (g.2 _ (by omega))
  by_contra! h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.1.ne'
  rw [Nat.cast_succ,add_div] at h
  have e : center r ≤ (k:ℝ)/n := by linarith
  have pk : 0<k := by
    by_contra! a
    rw [show k=0 by omega,Nat.cast_zero,zero_div] at e;linarith
  exact (right pr (ctr pr) e (div_lt_div_of_pos_right
    (show (k:ℝ) < ↑(k+1:ℕ) by push_cast;linarith) pn)).not_ge (g.2 _ pk)

theorem adjacent {n : ℝ} {s : ℕ} (pr : 0<r) (pn : 0<n) (g : Grid r n s) :
    s = ⌊n*center r⌋₊ ∨ s = ⌈n*center r⌉₊ := by
  have h := close pr pn g
  rw [div_sub' pn.ne',abs_div,abs_of_pos pn,div_lt_div_iff_of_pos_right pn] at h
  have a := (ctr pr).pos
  have b := abs_lt.mp h
  rcases le_total (s:ℝ) (n*center r) with l|l
  · exact Or.inl ((Nat.floor_eq_iff (by positivity)).mpr ⟨l,by linarith⟩).symm
  right
  symm
  apply le_antisymm (Nat.ceil_le.mpr l)
  have u : (s:ℝ)< ↑⌈n*center r⌉₊+1 := by linarith [Nat.le_ceil (n*center r)]
  have v : s<⌈n*center r⌉₊+1 := by exact_mod_cast u
  omega

#print axioms adjacent

lemma limCenter {f : ℕ → ℝ} (pr : 0<r) (hf : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun k => center (f k)) atTop (𝓝 (center r)) := by
  have a : Tendsto (fun k => f k*center r/r) atTop (𝓝 (center r)) := by
    simpa only [mul_div_cancel_left₀ _ pr.ne'] using
      (hf.mul (tendsto_const_nhds (x:=center r))).div_const r
  have ev := hf.eventually (lt_mem_nhds pr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun k => min (center r) (f k*center r/r)) atTop (𝓝 (center r)) by
      simpa using (tendsto_const_nhds (x:=center r)).min a)
    (show Tendsto (fun k => max (center r) (f k*center r/r)) atTop (𝓝 (center r)) by
      simpa using (tendsto_const_nhds (x:=center r)).max a) ?_ ?_
  · filter_upwards [ev] with k pk
    rcases le_or_gt (center r) (center (f k)) with h|h
    · exact min_le_of_left_le h
    apply min_le_of_right_le
    have b := (div_le_div_iff₀ (ctr pk).pos (ctr pr).pos).mp
      ((ctr pk).cross (ctr pr) h)
    rw [div_le_iff₀ pr,mul_comm _ r]
    exact b
  filter_upwards [ev] with k pk
  rcases le_or_gt (center (f k)) (center r) with h|h
  · exact le_max_of_le_left h
  exact le_max_of_le_right ((ctr pr).bound (ctr pk) pr h)


lemma limB {f : ℕ → ℝ} (pr : 0<r) (hf : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun k => B (f k)) atTop (𝓝 (B r)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp hf) (Eventually.of_forall fun i => dist_nonneg) ?_
  filter_upwards [hf.eventually (lt_mem_nhds pr)] with i hi
  rw [Real.dist_eq,Real.dist_eq]
  exact BL hi.le pr.le

theorem factorialLimit : Tendsto (fun j : ℕ => log (b j)/j) atTop (𝓝 1) := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-a))
    have pk := (div_pos (by norm_num : (0:ℝ)<1) (by linarith : 0<1-a)).trans hk
    have e := (div_lt_iff₀ (by linarith : 0<1-a)).mp hk
    have ac : a<c k := lt_trans ((lt_div_iff₀ (by positivity)).mpr (by nlinarith))
      (cb k (by exact_mod_cast pk)).1
    have t := (tendsto_const_nhds (x:=log (b k) - k*c k)).div_atTop h
    have ev := t.eventually (lt_mem_nhds (show a-c k<0 by linarith))
    filter_upwards [ev,eventually_gt_atTop 0] with j hj pj
    have p : (0:ℝ)<j := by exact_mod_cast pj
    have l := line_le k p.le
    rw [Bnat,L] at l
    rw [lt_div_iff₀ p] at hj ⊢
    linarith only [hj,l]
  intro a ha
  filter_upwards [eventually_gt_atTop 0] with j pj
  have p : (0:ℝ)<j := by exact_mod_cast pj
  have e := BL p.le (le_refl 0)
  rw [Bnat,show B 0=0 by norm_num [B,L,b],sub_zero,sub_zero,abs_of_pos p] at e
  exact lt_of_le_of_lt ((div_le_one p).mpr ((le_abs_self _).trans e)) ha

def rate (r : ℝ) := (r*(1+log (center r/r))-B (center r))/log 2
def value (h n : ℕ) (x : ℝ) := (log (b h)/n + ((h:ℝ)/n)*log (x/((h:ℝ)/n))-B x)/log 2

variable {H N S : ℕ → ℕ}

lemma limFactor (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r) :
    Tendsto (fun i => log (b (H i))/N i) atTop (𝓝 r) := by
  have hh : Tendsto (fun i => (H i:ℝ)) atTop atTop := by
    apply (hr.pos_mul_atTop pr hn).congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i pi
    exact div_mul_cancel₀ _ pi.ne'
  have a : Tendsto H atTop atTop := by
    refine tendsto_atTop.2 (fun k => ?_)
    filter_upwards [hh.eventually (eventually_ge_atTop (k:ℝ))] with i hi
    exact_mod_cast hi
  have d := (factorialLimit.comp a).mul hr
  rw [one_mul] at d
  apply d.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0),hn.eventually (eventually_gt_atTop 0)] with i pi qi
  change log (b (H i))/↑(H i) * (↑(H i)/↑(N i)) = _
  field_simp

lemma limGrid (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r)
    (g : ∀ᶠ i in atTop, Grid ((H i:ℝ)/N i) (N i) (S i)) :
    Tendsto (fun i => (S i:ℝ)/N i) atTop (𝓝 (center r)) := by
  have e := limCenter pr hr
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn
  have v := e.sub u
  have w := e.add u
  rw [sub_zero] at v
  rw [add_zero] at w
  have p := hr.eventually (lt_mem_nhds pr)
  have q := hn.eventually (eventually_gt_atTop 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v w
  · filter_upwards [p,q,g] with i a b d
    linarith only [abs_lt.mp (close a b d)]
  filter_upwards [p,q,g] with i a b d
  linarith only [abs_lt.mp (close a b d)]

theorem gridLimit (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r)
    (g : ∀ᶠ i in atTop, Grid ((H i:ℝ)/N i) (N i) (S i)) :
    Tendsto (fun i => value (H i) (N i) ((S i:ℝ)/N i)) atTop (𝓝 (rate r)) := by
  have x := limGrid hn hr pr g
  have p := (ctr pr).pos
  have t := (limFactor hn hr pr).add (hr.mul ((x.div hr pr.ne').log (div_pos p pr).ne'))
  unfold rate
  rw [mul_add,mul_one]
  exact (t.sub (limB p x)).div_const _
#print axioms factorialLimit
#print axioms gridLimit


variable {h n : ℕ}
abbrev Counts (n : ℕ) := Fin n → ℕ
def sum (l : Counts n) := ∑ i, l i
def Balanced (l : Counts n) := ∀ i j, l i ≤ l j+1

lemma make {s k : ℕ} (a : n*k ≤ s) (b : s ≤ n*(k+1)) :
    ∃ l : Counts n, sum l = s ∧ ∀ i, l i = k ∨ l i = k+1 := by
  have u : s-n*k ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    rw [Nat.mul_add,Nat.mul_one] at b
    omega
  obtain ⟨J,_,card⟩ := exists_subset_card_eq u
  refine ⟨fun i => k + if i ∈ J then 1 else 0,?_,?_⟩
  · simp [sum,sum_add_distrib,card];omega
  intro i
  dsimp only
  split <;> omega

lemma makeAny (pn : 0<n) (s : ℕ) :
    ∃ l : Counts n, sum l = s ∧ Balanced l := by
  have e := Nat.div_add_mod s n
  have v := Nat.mod_lt s pn
  obtain ⟨l,eq,p⟩ := make (Nat.mul_div_le s n)
    (show s ≤ n*(s/n+1) by rw [Nat.mul_add,Nat.mul_one];omega)
  exact ⟨l,eq,fun i j => by have := p i;have := p j;omega⟩

lemma levels (pn : 0<n) {l : Counts n} (bl : Balanced l) :
    ∃ k : ℕ, (∀ i, l i = k ∨ l i = k+1) ∧
      (k:ℝ) ≤ (sum l:ℝ)/n ∧ (sum l:ℝ)/n ≤ (k:ℝ)+1 := by
  have : Nonempty (Fin n) := ⟨⟨0,pn⟩⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ l univ_nonempty
  have p : (0:ℝ)<n := by exact_mod_cast pn
  refine ⟨l a,fun i => ?_,(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩
  · have := ha i (mem_univ _)
    have := bl i a
    omega
  · have e : n*l a ≤ sum l := by
      simpa [sum] using sum_le_sum (s:=univ) (f:=fun _ => l a) (g:=l) ha
    rw [mul_comm];exact_mod_cast e
  have e : sum l ≤ n*(l a+1) := by
    simpa [sum] using sum_le_sum (s:=univ) (f:=l) (g:=fun _ => l a+1) (fun i _ => bl i a)
  rw [mul_comm]; exact_mod_cast e

lemma logProduct (pn : 0<n) {l : Counts n} (bl : Balanced l) :
    log (∏ i, b (l i)) = n*B ((sum l:ℝ)/n) := by
  obtain ⟨k,u,a,d⟩ := levels pn bl
  have p : (0:ℝ)<n := by exact_mod_cast pn
  have e (i : Fin n) : log (b (l i)) = log (b k)+((l i:ℝ)-k)*c k := by
    rcases u i with h|h
    · simp [h]
    rw [h,step,Nat.cast_succ];ring
  rw [log_prod (fun i _ => (bp (l i)).ne'),segment a d,L]
  simp_rw [e]
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,← Nat.cast_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold sum
  field_simp

def raw (h : ℕ) (l : Counts n) :=
  ((h.factorial:ℝ)/(sum l:ℝ)^h)*∏ i,b (l i)

lemma rawPos (h : ℕ) {l : Counts n} (p : 0<sum l) : 0<raw h l :=
  mul_pos (div_pos (by positivity) (by positivity)) (prod_pos fun i _ => bp _)

lemma logRaw (ph : 0<h) (pn : 0<n) {l : Counts n} (bl : Balanced l) (ps : 0<sum l) :
    log (raw h l) = n*F ((h:ℝ)/n) ((sum l:ℝ)/n) -
        (log (b h) + h*log ((n:ℝ)/h)) := by
  have p : (0:ℝ)<n := by exact_mod_cast pn
  have q : (0:ℝ)<h := by exact_mod_cast ph
  have v : (0:ℝ)<sum l := by exact_mod_cast ps
  have f : (0:ℝ)<h.factorial := by positivity
  rw [raw,log_mul (by positivity) (prod_pos (fun i _ => bp (l i))).ne',
    log_div f.ne' (pow_pos v _).ne', log_pow,logProduct pn bl,F,
    log_div v.ne' p.ne',log_div p.ne' q.ne',b,log_div (pow_pos q _).ne' f.ne',log_pow]
  field_simp
  ring

lemma bitsRaw (ph : 0<h) (pn : 0<n) {l : Counts n} (bl : Balanced l) (ps : 0<sum l) :
    -log (raw h l)/log 2/n = value h n ((sum l:ℝ)/n) := by
  have p : (0:ℝ)<n := by exact_mod_cast pn
  have q : (0:ℝ)<h := by exact_mod_cast ph
  have v : (0:ℝ)<sum l := by exact_mod_cast ps
  rw [logRaw ph pn bl ps,value,F,log_div (div_pos v p).ne' (div_pos q p).ne',
      log_div p.ne' q.ne',log_div q.ne' p.ne']
  have : 0<log 2 := log_pos (by norm_num)
  field_simp
  ring

lemma toGrid (ph : 0<h) (pn : 0<n) {l : Counts n} (bl : Balanced l) (ps : 0<sum l)
    (best : ∀ m : Counts n, 0<sum m → raw h l ≤ raw h m) :
    Grid ((h:ℝ)/n) n (sum l) := by
  refine ⟨ps,fun s hs => ?_⟩
  obtain ⟨m,e,bm⟩ := makeAny pn s
  subst s
  have e := log_le_log (rawPos _ ps) (best m hs)
  rw [logRaw ph pn bl ps,logRaw ph pn bm hs] at e
  exact le_of_mul_le_mul_left (by linarith only [e]) (by positivity : (0:ℝ)<n)
#print axioms toGrid


def uni (n : ℕ) : Direct.Vec (Fin n) := fun _ => (n:ℝ)⁻¹
variable [NeZero n]

lemma np (n : ℕ) [NeZero n] : 0<n := Nat.pos_of_ne_zero (NeZero.ne _)
lemma lawU : Direct.Law (uni n) := by
  have p : (0:ℝ)<n := by exact_mod_cast np n
  exact ⟨fun _ => (inv_pos.mpr p).le,by simp [uni,p.ne']⟩

omit [NeZero n] in
lemma rawScore (h : ℕ) (l : Counts n) : score l (Direct.costs l) h = raw h l := by
  rw [Direct.costsNat];rfl

theorem optimum {q : Direct.Vec (Fin n)} (ph : 0<h) (o : Direct.best h q) :
    ∃ l : Counts n, Balanced l ∧ Grid ((h:ℝ)/n) n (sum l) ∧
      q=Direct.normInt l ∧ Direct.minBits (List.replicate h q)/n = value h n ((sum l:ℝ)/n) := by
  obtain ⟨l,_,lo,_,bal,eq,e,w⟩ := Direct.balancedBest ph o
  have p : 0<sum l := by
    rw [Direct.costsNat] at lo
    exact ph.trans_le (by exact_mod_cast lo)
  refine ⟨l,bal,toGrid ph (np n) bal p ?_,eq,?_⟩
  · intro m hm
    rw [← rawScore,← rawScore]
    apply w
    rw [Direct.costsNat]
    exact_mod_cast hm
  rw [Direct.minBits,e,rawScore,bitsRaw ph (np n) bal p]

theorem integerRule {q : Direct.Vec (Fin n)} (ph : 0<h) (o : Direct.best h q) :
    ∃ l : Counts n, Balanced l ∧ q=Direct.normInt l ∧
      (sum l=⌊(n:ℝ)*center ((h:ℝ)/n)⌋₊ ∨ sum l=⌈(n:ℝ)*center ((h:ℝ)/n)⌉₊) := by
  obtain ⟨l,a,g,e,_⟩ := optimum ph o
  have := np n
  exact ⟨l,a,e,adjacent (by positivity) (by positivity) g⟩
#print axioms integerRule

omit [NeZero n] in
lemma constantLevels {l : Counts n} {k : ℕ} (bl : Balanced l)
    (e : sum l=n*k) : ∀ i,l i=k := by
  intro i
  by_contra h
  rcases (show l i ≠ k from h).lt_or_gt with u|u
  · have d : sum l < ∑ _ : Fin n, k := by
      exact sum_lt_sum (fun j _ => by have := bl j i;omega) ⟨i,mem_univ _,u⟩
    simp [e] at d
  have d : (∑ _ : Fin n, k) < sum l :=
    sum_lt_sum (fun j _ => by have := bl i j;omega) ⟨i,mem_univ _,u⟩
  simp [e] at d

theorem uniformBand {q : Direct.Vec (Fin n)} {j : ℕ} (ph : 0<h)
    (lo : ((j:ℝ)+1)*c j ≤ (h:ℝ)/n)
    (hi : (h:ℝ)/n ≤ ((j:ℝ)+1)*c (j+1)) : Direct.best h q ↔ q=uni n := by
  have pn := np n
  have a (v : Direct.Vec (Fin n)) (o : Direct.best h v) : v=uni n := by
    obtain ⟨l,bl,eq,dis⟩ := integerRule ph o
    rw [flatBand (by positivity) lo hi,← Nat.cast_succ,← Nat.cast_mul,Nat.floor_natCast,
      Nat.ceil_natCast] at dis
    have e := dis.elim id id
    funext i
    rw [eq,Direct.normInt,Direct.costsNat]
    change (l i:ℝ)/↑(sum l) = (n:ℝ)⁻¹
    rw [constantLevels bl e i,e,Nat.cast_mul]
    field_simp
  refine ⟨a q,fun eq => ?_⟩
  obtain ⟨v,o⟩ := Direct.bestExists (I:=Fin n) h
  rwa [eq,← a v o]
#print axioms uniformBand

lemma uniformScore (ph : 0<h) {k : ℕ} (lo : n*k ≤ h) (hi : h ≤ n*(k+1)) :
    Direct.minBits (List.replicate h (uni n))/n = value h n (k+1) := by
  have pn := np n
  let l : Counts n := fun _ => k+1
  have e : sum l=n*(k+1) := by simp [sum,l]
  have v : (sum l:ℝ)/n=(k:ℝ)+1 := by rw [e,Nat.cast_mul,Nat.cast_succ];field_simp
  have p : 0<sum l := ph.trans_le (by rw [e];exact hi)
  have sp : (0:ℝ)<Direct.costs l := by rw [Direct.costsNat];exact_mod_cast p
  have y : uni n = fun i => (l i:ℝ)/Direct.costs l := by
    funext i
    rw [Direct.costsNat]
    change (n:ℝ)⁻¹ = (↑(k+1:ℕ):ℝ)/↑(sum l)
    rw [e,Nat.cast_mul];field_simp
  have eq : Direct.peak (List.replicate h (uni n)) = raw h l := by
    rw [y,← rawScore]
    apply le_antisymm (Direct.peakBound _ _ sp)
    obtain ⟨z,sz,pr⟩ := make lo hi
    have hz : z ∈ Direct.outcomes (Fin n) h := (Direct.memOut _ _).mpr sz
    have eq := (exact_mode h l _ z sz sp).2 (fun i => by
      rcases pr i with f|f <;> simp [l,f])
    rw [Direct.repPeak,← eq,← Direct.repValue _ _ _ sz]
    exact le_sup' _ hz
  rw [Direct.minBits,eq,bitsRaw ph pn (show Balanced l by intro i j; simp [l]) p,v]
#print axioms uniformScore


/-- The absent order denotes infinity. -/
def entropy (a : Option ℝ) (xs : List (Direct.Vec (Fin n))) :=
  match a with
  | none => Direct.minBits xs
  | some v => Direct.renyiBits v xs

def valid : Option ℝ → Prop
  | none => True
  | some a => 1<a

def factor : Option ℝ → ℝ
  | none => 1
  | some a => 1+1/(a-1)

lemma factorPos {a : Option ℝ} (v : valid a) : 0<factor a := by
  cases a with
  | none => exact one_pos
  | some a =>
    change 1<a at v
    rw [factor]
    have := sub_pos.mpr v
    positivity

lemma bounds {a : Option ℝ} (ha : valid a) {xs : List (Direct.Vec (Fin n))}
    (law : ∀ x ∈ xs, Direct.Law x) :
    Direct.minBits xs ≤ entropy a xs ∧ entropy a xs ≤ factor a * Direct.minBits xs := by
  cases a with
  | none => simp [entropy,factor]
  | some a =>
    change 1<a at ha
    have pos := sub_pos.mpr ha
    have p := Direct.peakPos law
    have q := Direct.powerPos law a
    have t : 0<log 2 := log_pos (by norm_num)
    have low : Direct.peak xs ^ a ≤ Direct.powerSum a xs := by
      obtain ⟨z,hz,e⟩ := exists_mem_eq_sup' (Direct.nonemptyOut (I:=Fin n) xs.length) (Direct.mass xs)
      rw [Direct.peak,e]
      exact single_le_sum (f:=fun w => Direct.mass xs w ^ a)
        (fun w _ => rpow_nonneg (Direct.nonnegMass law w) _) hz
    have high : Direct.powerSum a xs ≤ Direct.peak xs ^ (a-1) := by
      calc
        _ ≤ ∑ z ∈ Direct.outcomes (Fin n) xs.length,
            Direct.mass xs z * Direct.peak xs ^ (a-1) := by
          apply sum_le_sum
          intro z hz
          have l := Direct.nonnegMass law z
          have e : Direct.mass xs z ≤ Direct.peak xs := le_sup' _ hz
          have m := mul_le_mul_of_nonneg_left (rpow_le_rpow l e pos.le) l
          rw [mul_comm (Direct.mass xs z),← Real.rpow_add_one' l (by linarith : a-1+1 ≠ 0),sub_add_cancel] at m
          exact m
        _ = _ := by rw [← sum_mul,Direct.unitMass law,one_mul]
    have lo := log_le_log (rpow_pos_of_pos p a) low
    have hi := log_le_log q high
    rw [log_rpow p] at lo hi
    rw [entropy,Direct.renyiBits,Direct.minBits,factor]
    constructor <;> field_simp <;> linarith only [lo,hi]

def per (h n : ℕ) [NeZero n] (a : Option ℝ) :=
  sSup {y : ℝ | ∃ xs : List (Direct.Vec (Fin n)), xs.length=h ∧
      (∀ x ∈ xs, Direct.Law x) ∧ y=entropy a xs/n}

lemma perBounds {q : Direct.Vec (Fin n)} (bq : Direct.best h q)
    {a : Option ℝ} (ha : valid a) :
    Direct.minBits (List.replicate h q)/n ≤ per h n a ∧
    per h n a ≤ factor a*(Direct.minBits (List.replicate h q)/n) := by
  let Y := {y : ℝ | ∃ xs : List (Direct.Vec (Fin n)), xs.length=h ∧
      (∀ x ∈ xs, Direct.Law x) ∧ y=entropy a xs/n}
  have mem : entropy a (List.replicate h q)/n ∈ Y :=
    ⟨_,List.length_replicate ..,Direct.repLaw _ bq.1,rfl⟩
  have top : ∀ y ∈ Y, y ≤ factor a*(Direct.minBits (List.replicate h q)/n) := by
    rintro _ ⟨xs,len,law,rfl⟩
    have e := log_le_log (Direct.peakPos (Direct.repLaw h bq.1)) (Direct.bestGlobal bq xs len law)
    have m : Direct.minBits xs ≤ Direct.minBits (List.replicate h q) :=
      div_le_div_of_nonneg_right (neg_le_neg e) (log_pos (by norm_num : (1:ℝ)<2)).le
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((bounds ha law).2.trans
      (mul_le_mul_of_nonneg_left m (factorPos ha).le)) (by positivity)
  exact ⟨(div_le_div_of_nonneg_right (bounds ha (Direct.repLaw h bq.1)).1
      (Nat.cast_nonneg n)).trans (le_csSup ⟨_,top⟩ mem),csSup_le ⟨_,mem⟩ top⟩

def High (A : ℕ → Option ℝ) :=
  ∀ m : ℝ, ∀ᶠ i in atTop, ∀ a, A i = some a → m<a

variable {A : ℕ → Option ℝ}

lemma validity (u : High A) : ∀ᶠ i in atTop, valid (A i) := by
  filter_upwards [u 1] with i hi
  cases e : A i with
  | none => trivial
  | some a => exact hi _ e

lemma limFactorOrder (u : High A) : Tendsto (fun i => factor (A i)) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [u 1] with i hi
    cases e : A i with
    | none => exact ha
    | some v =>
      have := sub_pos.mpr (hi _ e)
      rw [factor]
      exact ha.trans (lt_add_of_pos_right _ (by positivity))
  intro a ha
  have p := sub_pos.mpr ha
  filter_upwards [u (1+1/(a-1))] with i hi
  cases e : A i with
  | none => exact ha
  | some v =>
    have t := hi _ e
    have q : 0<1/(a-1) := by positivity
    have w : 0<v-1 := by linarith
    have r := (div_lt_iff₀ p).mp (show 1/(a-1) < v-1 by linarith)
    rw [factor]
    exact (lt_sub_iff_add_lt'.mp ((div_lt_iff₀ w).mpr (by linarith)))

#print axioms bounds
#print axioms perBounds
#print axioms limFactorOrder


variable [∀ i, NeZero (N i)]
def uniformPer (h n : ℕ) [NeZero n] (a : Option ℝ) :=
  entropy a (List.replicate h (uni n))/n

lemma squeezeOrder {f g : ℕ → ℝ} (u : High A)
    (t : Tendsto g atTop (𝓝 x))
    (b : ∀ᶠ i in atTop, g i ≤ f i ∧ f i ≤ factor (A i)*g i) :
    Tendsto f atTop (𝓝 x) := by
  have l := (limFactorOrder u).mul t
  rw [one_mul] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t l
    (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

theorem optimalLimit (ph : ∀ i, 0<H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r) (u : High A) :
    Tendsto (fun i => per (H i) (N i) (A i)) atTop (𝓝 (rate r)) := by
  choose q hq using fun i => Direct.bestExists (I:=Fin (N i)) (H i)
  choose l hl using fun i => optimum (ph i) (hq i)
  have t := gridLimit (S:=fun i => sum (l i)) hn hr pr
    (Eventually.of_forall fun i => (hl i).2.1)
  apply squeezeOrder u t
  filter_upwards [validity u] with i vi
  have a := perBounds (hq i) vi
  rw [(hl i).2.2.2] at a
  exact a
#print axioms optimalLimit

def uniformRate (r : ℝ) := (r*(1+log ((⌊r⌋₊+1:ℝ)/r))-B (⌊r⌋₊+1))/log 2

lemma shift (j : ℕ) (p : 0<j) : F j (j+1) = F j j := by
  have q : (0:ℝ)<j := by exact_mod_cast p
  have a : B (j+1)=log (b (j+1)) := by rw [← Nat.cast_succ,Bnat]
  rw [F,F,a,Bnat,step,c,log_div (by positivity) q.ne']
  ring

lemma evalRate (pr : 0<r) (px : 0<x) :
    (r*(1+log (x/r))-B x)/log 2 = (r-r*log r-F r x)/log 2 := by
  rw [F,log_div px.ne' pr.ne']
  ring

omit [∀ i, NeZero (N i)] in
lemma fixedValue (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r)
    (px : 0<x) : Tendsto (fun i => value (H i) (N i) x) atTop
      (𝓝 ((r-r*log r-F r x)/log 2)) := by
  rw [← evalRate pr px,mul_add,mul_one]
  exact (((limFactor hn hr pr).add
    (hr.mul (((tendsto_const_nhds (x:=x)).div hr pr.ne').log (div_pos px pr).ne'))).sub
    tendsto_const_nhds).div_const _

lemma uniEq {k : ℕ} (ph : 0<h) (l : (k:ℝ)≤ (h:ℝ)/n) (d : (h:ℝ)/n ≤ k+1) :
    uniformPer h n none = value h n (k+1) := by
  have p : (0:ℝ)<n := by exact_mod_cast np n
  rw [le_div_iff₀ p,mul_comm] at l
  rw [div_le_iff₀ p,mul_comm] at d
  exact uniformScore ph (by exact_mod_cast l) (by exact_mod_cast d)

lemma uniformLimitInf (ph : ∀ i, 0<H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r) :
    Tendsto (fun i => uniformPer (H i) (N i) none) atTop (𝓝 (uniformRate r)) := by
  unfold uniformRate
  rw [evalRate pr (by positivity)]
  have hi := hr.eventually (gt_mem_nhds (Nat.lt_floor_add_one r))
  have t := fixedValue hn hr pr (show 0<(⌊r⌋₊:ℝ)+1 by positivity)
  rcases (Nat.floor_le pr.le).eq_or_lt with e|e
  · obtain ⟨j,k⟩ : ∃ j : ℕ, ⌊r⌋₊ = j+1 := Nat.exists_eq_succ_of_ne_zero
      (by intro h;rw [h,Nat.cast_zero] at e;linarith)
    have v : (j:ℝ)+1=r := by rw [k,Nat.cast_add,Nat.cast_one] at e; exact e
    have same : F r (j+1) = F r (⌊r⌋₊+1) := by
      have w := shift (j+1) (by omega)
      rw [← k,e] at w
      rw [v,e];exact w.symm
    have s := fixedValue hn hr pr (show 0<(j:ℝ)+1 by positivity)
    rw [same] at s
    have lo := hr.eventually (lt_mem_nhds (show (j:ℝ)<r by linarith))
    have event : ∀ᶠ i in atTop, uniformPer (H i) (N i) none =
        value (H i) (N i) (j+1) ∨ uniformPer (H i) (N i) none =
        value (H i) (N i) (⌊r⌋₊+1) := by
      filter_upwards [lo,hi] with i l h
      rcases le_total ((H i:ℝ)/N i) (j+1:ℝ) with a|a
      · exact Or.inl (uniEq (ph i) l.le a)
      rw [v,← e] at a
      exact Or.inr (uniEq (ph i) a h.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using s.min t)
      (by simpa using s.max t) ?_ ?_
    · filter_upwards [event] with i eq
      rcases eq with a|a <;> rw [a]
      · exact min_le_left _ _
      exact min_le_right _ _
    filter_upwards [event] with i eq
    rcases eq with a|a <;> rw [a]
    · exact le_max_left _ _
    exact le_max_right _ _
  apply t.congr'
  filter_upwards [hr.eventually (lt_mem_nhds e),hi] with i a b
  exact (uniEq (ph i) a.le b.le).symm

theorem uniformLimit (ph : ∀ i, 0<H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r) (u : High A) :
    Tendsto (fun i => uniformPer (H i) (N i) (A i)) atTop (𝓝 (uniformRate r)) := by
  apply squeezeOrder u (uniformLimitInf ph hn hr pr)
  filter_upwards [validity u] with i vi
  obtain ⟨a,b⟩ := bounds vi (Direct.repLaw (H i) (lawU (n:=N i)))
  have p := Nat.cast_nonneg (α:=ℝ) (N i)
  exact ⟨div_le_div_of_nonneg_right a p,by
    unfold uniformPer
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right b p⟩
#print axioms uniformLimit


def gap (r : ℝ) := (F r ⌈r⌉₊-F r (center r))/log 2

lemma gapEq (p : 0<r) : rate r - uniformRate r = gap r := by
  have e : F r (⌊r⌋₊+1) = F r ⌈r⌉₊ := by
    rcases (Nat.floor_le p.le).eq_or_lt with h|h
    · have c : ⌈r⌉₊ = ⌊r⌋₊ := by conv_lhs => rw [← h,Nat.ceil_natCast]
      have u := shift ⌊r⌋₊ (by exact_mod_cast (show (0:ℝ)<⌊r⌋₊ by rw [h];exact p))
      rw [c,← h]; simp only [Nat.floor_natCast]
      exact u
    have t : ⌈r⌉₊ = ⌊r⌋₊+1 := by
      have k := Nat.lt_ceil.mpr h
      have l : ⌈r⌉₊ ≤ ⌊r⌋₊+1 := Nat.ceil_le.mpr (by push_cast;exact (Nat.lt_floor_add_one r).le)
      omega
    rw [t,Nat.cast_add,Nat.cast_one]
  rw [rate,uniformRate,evalRate p (ctr p).pos,evalRate p (by positivity),e,gap]
  ring

theorem gainLimit (ph : ∀ i, 0<H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r) (u : High A) :
    Tendsto (fun i => per (H i) (N i) (A i)-uniformPer (H i) (N i) (A i))
      atTop (𝓝 (gap r)) := by
  rw [← gapEq pr]
  exact (optimalLimit ph hn hr pr u).sub (uniformLimit ph hn hr pr u)

theorem zeroOnFlat {j : ℕ} (p : 0<r) (lo : ((j:ℝ)+1)*c j ≤ r)
    (hi : r ≤ ((j:ℝ)+1)*c (j+1)) : gap r=0 := by
  have w := (ctr p).range p
  have a := flatBand p lo hi
  rw [a] at w
  have e : ⌈r⌉₊=j+1 := by
    have t : j<⌈r⌉₊ := Nat.lt_ceil.mpr (by linarith [w.2])
    exact le_antisymm (Nat.ceil_le.mpr (by push_cast;exact w.1.le)) t
  rw [gap,e,a,Nat.cast_add,Nat.cast_one,sub_self,zero_div]

theorem positiveOnSlope {j : ℕ} (lo : (j:ℝ)*c j < r)
    (hi : r < ((j:ℝ)+1)*c j) : 0<gap r := by
  have p := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) (c0 j)) lo
  obtain ⟨_,l,h⟩ := slopedBand lo hi
  have ne : (⌈r⌉₊:ℝ) ≠ center r := by
    intro e
    rw [← e] at l h
    have a : j<⌈r⌉₊ := by exact_mod_cast l
    have b : ⌈r⌉₊<j+1 := by exact_mod_cast h
    omega
  exact div_pos (sub_pos.mpr (strictMin p (p.trans_le (Nat.le_ceil r)) ne)) (log_pos (by norm_num))

theorem oneValue : gap 1 = (log 2-1-log (log 2))/log 2 := by
  have e : c 1=log 2 := by norm_num [c]
  obtain ⟨a,b⟩ := cb 1 (by decide)
  have l : (↑(1:ℕ):ℝ)*c 1<1 := by simpa
  have h : (1:ℝ)<(↑(1:ℕ)+1)*c 1 := by norm_num at a ⊢;linarith
  obtain ⟨eq,ll,hh⟩ := slopedBand l h
  have p : 0<log 2 := log_pos (by norm_num)
  rw [gap,F,F,segment ll.le hh.le,L,eq,e,Nat.ceil_one,Bnat]
  norm_num [Rounding.b,log_inv]
  field_simp
  ring

theorem densityOne (ph : ∀ i, 0<H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 1)) (u : High A) :
    Tendsto (fun i => per (H i) (N i) (A i)-uniformPer (H i) (N i) (A i))
      atTop (𝓝 ((log 2-1-log (log 2))/log 2)) := by
  rw [← oneValue]
  exact gainLimit ph hn hr one_pos u
#print axioms zeroOnFlat
#print axioms positiveOnSlope
#print axioms gainLimit
#print axioms densityOne


/- Explicit bounds for the numerical constant, using only the tangent
at zero and integer squaring with downward rounding. -/
def scale : ℕ := 2^96
def sqDown : ℕ → ℕ → ℕ
  | 0,v => v
  | n+1,v => sqDown n v * sqDown n v / scale

lemma ps : (0:ℝ)<scale := by unfold scale;positivity
lemma sqSound (v : ℕ) (t : ℝ) (h : (v:ℝ)/scale ≤ 1+t) (k : ℕ) :
    (sqDown k v:ℝ)/scale ≤ exp (2^k*t) := by
  induction k with
  | zero =>
    rw [sqDown,pow_zero,one_mul]
    exact h.trans (by linarith [add_one_le_exp t])
  | succ k ih =>
    have e : (↑(sqDown k v*sqDown k v/scale:ℕ):ℝ)*scale ≤
        (sqDown k v:ℝ)*sqDown k v := by exact_mod_cast Nat.div_mul_le_self _ _
    rw [sqDown,show (2:ℝ)^(k+1)*t=2^k*t+2^k*t by ring,exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) ih)
    have := ps
    field_simp
    simpa only [sq] using e

lemma lowerExp (v a b : ℕ) (x : ℝ) (pb : 0<b)
    (h : (v:ℝ)/scale ≤ 1+x/2^40)
    (ok : a*scale < b*sqDown 40 v) : (a:ℝ)/b < exp x := by
  have u := sqSound v _ h 40
  rw [mul_div_cancel₀ _ (by positivity)] at u
  exact lt_of_lt_of_le ((div_lt_div_iff₀ (by exact_mod_cast pb) ps).mpr
    (by rw [mul_comm _ (b:ℝ)];exact_mod_cast ok)) u

theorem decimal : 86071332/1000000000 < (log 2-1-log (log 2))/log 2 ∧
    (log 2-1-log (log 2))/log 2 < 86071333/1000000000 := by
  have w0 := lowerExp 79228162514214391075399344097 1 2 (-69314718055/100000000000)
    (by decide) (by norm_num [scale]) (by decide +kernel)
  have w1 := lowerExp 79228162514314284111689997726 2 1 (69314718057/100000000000)
    (by decide) (by norm_num [scale]) (by decide +kernel)
  have w2 := lowerExp 79228162514237927554304582524 69314718057 100000000000 (-36651292056/100000000000)
    (by decide) (by norm_num [scale]) (by decide +kernel)
  have w3 := lowerExp 79228162514290747632786921026 100000000000 69314718055 (36651292061/100000000000)
    (by decide) (by norm_num [scale]) (by decide +kernel)
  have p : 0<log 2 := log_pos (by norm_num)
  have rev {a y : ℝ} (py : 0<y) (e : 1/y < exp (-a)) : a<log y := by
    rw [exp_neg,one_div,inv_lt_inv₀ py (exp_pos _)] at e
    exact (lt_log_iff_exp_lt py).mpr e
  have l : 69314718055/100000000000 < log 2 := rev (by norm_num) (by
    push_cast at w0
    rw [neg_div] at w0
    exact w0)
  have u : log 2 < 69314718057/100000000000 := (log_lt_iff_lt_exp (by norm_num)).mpr
    (by simpa using w1)
  have x : log (log 2) < -36651292056/100000000000 := (log_lt_iff_lt_exp p).mpr
    (u.trans (by push_cast at w2;exact w2))
  have y : -(36651292061/100000000000)<log (log 2) := by
    apply rev p
    rw [neg_neg]
    exact lt_trans (one_div_lt_one_div_of_lt (by norm_num) l) (by
      push_cast at w3
      rw [one_div,inv_div]
      exact w3)
  rw [lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [l,u,x,y]
#print axioms decimal


def larger (j : ℕ) (l : Counts n) := ((univ.filter fun i => l i = j+1).card:ℝ)/n

lemma share {l : Counts n} {j : ℕ} (bl : Balanced l)
    (a : (j:ℝ)<(sum l:ℝ)/n) (d : (sum l:ℝ)/n<(j:ℝ)+1) :
    (∀ i, l i=j ∨ l i=j+1) ∧ larger j l=(sum l:ℝ)/n-j := by
  obtain ⟨k,h,p,q⟩ := levels (np n) bl
  have k1 : (k:ℝ)<(j:ℝ)+1 := p.trans_lt d
  have k2 : (j:ℝ)<(k:ℝ)+1 := a.trans_le q
  have kj : k<j+1 := by exact_mod_cast k1
  have jk : j<k+1 := by exact_mod_cast k2
  have eq : k=j := by omega
  subst k
  refine ⟨h,?_⟩
  have e : sum l = n*j+(univ.filter fun i => l i=j+1).card := by
    have r (i : Fin n) : l i = j + if l i = j+1 then 1 else 0 := by
      have := h i
      split <;> omega
    calc
      sum l = ∑ i, (j + if l i = j+1 then 1 else 0) := sum_congr rfl fun i _ => r i
      _ = _ := by simp [sum_add_distrib]
  have p := np n
  rw [larger,e,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem biasedLevels (ph : ∀ i, 0<H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r)
    {j : ℕ} (lo : (j:ℝ)<center r) (hi : center r<(j:ℝ)+1)
    (q : ∀ i, Direct.Vec (Fin (N i))) (o : ∀ i, Direct.best (H i) (q i)) :
    ∃ l : ∀ i, Counts (N i), (∀ i, q i=Direct.normInt (l i)) ∧
      (∀ᶠ i in atTop, (∀ k, l i k=j ∨ l i k=j+1) ∧ 0<larger j (l i) ∧ larger j (l i)<1) ∧
      Tendsto (fun i => larger j (l i)) atTop (𝓝 (center r-j)) := by
  choose l hl using fun i => optimum (ph i) (o i)
  have t := limGrid (S:=fun i => sum (l i)) hn hr pr
    (Eventually.of_forall fun i => (hl i).2.1)
  have e := t.eventually (lt_mem_nhds lo)
  have f := t.eventually (gt_mem_nhds hi)
  refine ⟨l,fun i => (hl i).2.2.1,?_,?_⟩
  · filter_upwards [e,f] with i a d
    obtain ⟨v,w⟩ := share (hl i).1 a d
    rw [w]
    exact ⟨v,by linarith,by linarith⟩
  apply (t.sub (tendsto_const_nhds (x:=(j:ℝ)))).congr'
  filter_upwards [e,f] with i a d
  exact (share (hl i).1 a d).2.symm
#print axioms biasedLevels


/-- The plateau statement in the original optimization over independent users. -/
theorem uniformTuples (xs : List (Direct.Vec (Fin n))) {j : ℕ}
    (len : 2 ≤ xs.length) (law : ∀ x ∈ xs, Direct.Law x)
    (lo : ((j:ℝ)+1)*c j ≤ (xs.length:ℝ)/n)
    (hi : (xs.length:ℝ)/n ≤ ((j:ℝ)+1)*c (j+1)) :
    (∀ ys : List (Direct.Vec (Fin n)), ys.length = xs.length → (∀ y ∈ ys, Direct.Law y) →
        Direct.peak xs ≤ Direct.peak ys) ↔ xs = List.replicate xs.length (uni n) := by
  rw [Direct.allMaximizers xs len law]
  have p : 0<xs.length := by omega
  constructor
  · rintro ⟨q,o,e⟩
    rwa [(uniformBand p lo hi).mp o] at e
  intro e
  exact ⟨uni n,(uniformBand p lo hi).mpr rfl,e⟩

theorem highNone : High (fun _ => none) := by
  intro m
  exact Eventually.of_forall fun i a e => by cases e

theorem finiteHigh {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) : High (fun i => some (a i)) := by
  intro m
  filter_upwards [ha.eventually (eventually_gt_atTop m)] with i hi
  intro b hb
  cases hb
  exact hi

/-- Any strict lower approximation to the limiting lower bound works eventually. -/
theorem fixedLoss (ph : ∀ i, 0<H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r)
    {a : ℝ} (ha : 1<a) (pg : 0<gap r) (big : rate r/gap r<a) :
    0<rate r-factor (some a)*uniformRate r ∧
    ∀ d : ℝ, d<rate r-factor (some a)*uniformRate r →
      ∀ᶠ i in atTop, d<per (H i) (N i) (some a)-uniformPer (H i) (N i) (some a) := by
  constructor
  · have e := (div_lt_iff₀ pg).mp big
    rw [← gapEq pr] at e
    have p := sub_pos.mpr ha
    rw [factor]
    field_simp
    linarith
  intro d hd
  have l := (optimalLimit ph hn hr pr highNone).sub
    ((uniformLimit ph hn hr pr highNone).const_mul (factor (some a)))
  filter_upwards [l.eventually (lt_mem_nhds hd)] with i hi
  obtain ⟨q,o⟩ := Direct.bestExists (I:=Fin (N i)) (H i)
  have v : valid (some a) := ha
  have b := (perBounds o (a:=none) trivial).2
  rw [factor,one_mul] at b
  apply lt_of_lt_of_le hi
  apply sub_le_sub (b.trans (perBounds o v).1)
  rw [uniformPer,uniformPer,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bounds v (Direct.repLaw _ lawU)).2 (Nat.cast_nonneg _)

#print axioms uniformTuples
#print axioms highNone
#print axioms finiteHigh
#print axioms fixedLoss

theorem classification (pr : 0<r) :
    (gap r=0 ↔ ∃ j : ℕ, ((j:ℝ)+1)*c j ≤ r ∧ r ≤ ((j:ℝ)+1)*c (j+1)) ∧
    (0<gap r ↔ ∃ j : ℕ, (j:ℝ)*c j < r ∧ r < ((j:ℝ)+1)*c j) := by
  refine ⟨⟨fun h => ?_,?_⟩,⟨fun h => ?_,?_⟩⟩
  · exact (bands pr).resolve_right (fun ⟨_,a,b⟩ => (positiveOnSlope a b).ne' h)
  · rintro ⟨_,a,b⟩
    exact zeroOnFlat pr a b
  · exact (bands pr).resolve_left (fun ⟨_,a,b⟩ => h.ne' (zeroOnFlat pr a b))
  · rintro ⟨_,a,b⟩
    exact positiveOnSlope a b

/-- The optimal tuple itself has the two-level form, for any choice of optimizers. -/
theorem biasedTuples (ph : ∀ i, 2≤H i)
    (hn : Tendsto (fun i => (N i:ℝ)) atTop atTop)
    (hr : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 r)) (pr : 0<r)
    {j : ℕ} (lo : (j:ℝ)<center r) (hi : center r<(j:ℝ)+1)
    (xs : ∀ i, List (Direct.Vec (Fin (N i)))) (len : ∀ i, (xs i).length=H i)
    (law : ∀ i, ∀ x ∈ xs i, Direct.Law x)
    (opt : ∀ i, ∀ ys : List (Direct.Vec (Fin (N i))), ys.length=H i →
      (∀ y ∈ ys, Direct.Law y) → Direct.peak (xs i) ≤ Direct.peak ys) :
    ∃ l : ∀ i, Counts (N i), (∀ i, xs i=List.replicate (H i) (Direct.normInt (l i))) ∧
      (∀ᶠ i in atTop, (∀ k, l i k=j ∨ l i k=j+1) ∧ 0<larger j (l i) ∧ larger j (l i)<1) ∧
      Tendsto (fun i => larger j (l i)) atTop (𝓝 (center r-j)) := by
  have m (i : ℕ) : ∃ q, Direct.best (H i) q ∧ xs i=List.replicate (H i) q := by
    have e := Direct.allMaximizers (xs i) (by rw [len];exact ph i) (law i)
    rw [len] at e
    exact e.mp (opt i)
  choose q b eq using m
  obtain ⟨l,el,a,t⟩ := biasedLevels (fun i => lt_of_lt_of_le (by decide : 0<2) (ph i))
    hn hr pr lo hi q b
  exact ⟨l,fun i => by rw [eq,el],a,t⟩
#print axioms classification
#print axioms biasedTuples
end Growth
end

