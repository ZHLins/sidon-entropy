import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

namespace Sidon
noncomputable section
open Finset

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]

def IsSidon (add : I → I → G) : Prop :=
  ∀ k l i j, add k l = add i j ↔ (k=i ∧ l=j) ∨ (k=j ∧ l=i)

def mass (add : I → I → G) (p q : I → ℝ) (z : G) :=
  ∑ k, ∑ l, if add k l=z then p k*q l else 0

def edge (p q : I → ℝ) (i j : I) := p i*q j+q i*p j

theorem fiber (add : I → I → G) (ha : IsSidon add) (p q : I → ℝ) (i j : I) :
    mass add p q (add i j) = if i=j then p i*q i else edge p q i j := by
  unfold mass
  by_cases e : i=j
  · subst j
    have e1 : ∀ k l, (if add k l=add i i then p k*q l else 0) = (if l=i then if k=i then p k*q l else 0 else 0) := by
      intro k l; have h := ha k l i i; split_ifs <;> grind
    simp [e1]
  rw [ite_eq_right e]
  have h : ∀ k l, (if add k l=add i j then p k*q l else 0) =
      (if l=j then if k=i then p k*q l else 0 else 0) +
      (if l=i then if k=j then p k*q l else 0 else 0) := by
    intro k l
    have hh := ha k l i j
    split_ifs <;> grind
  simp_rw [h, sum_add_distrib]
  simp [edge,mul_comm]

def outputs (add : I → I → G) : Finset G :=
  (univ : Finset (I × I)).image (fun ij => add ij.1 ij.2)

theorem transform (add : I → I → G) (ha : IsSidon add) (p q : I → ℝ) (f : ℝ → ℝ)
    :
    (∑ z ∈ outputs add, f (mass add p q z)) =
    ∑ i, (f (p i*q i) + (∑ j ∈ univ.erase i, f (edge p q i j))/2) := by
  let w := fun i j : I => if i=j then (1:ℝ) else 1/2
  have count : ∀ z ∈ outputs add, ∑ i, ∑ j, (if add i j=z then w i j else 0) = 1 := by
    intro z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
    change ∑ k, ∑ l, (if add k l=add i j then w k l else 0) = 1
    by_cases e : i=j
    · subst j
      have e1 : ∀ k l, (if add k l=add i i then w k l else 0) = (if l=i then if k=i then (1:ℝ) else 0 else 0) := by
        intro k l; have h := ha k l i i; unfold w; split_ifs <;> grind
      simp [e1]
    have h : ∀ k l, (if add k l=add i j then w k l else 0) =
        (if l=j then if k=i then (1:ℝ)/2 else 0 else 0) +
        (if l=i then if k=j then (1:ℝ)/2 else 0 else 0) := by
      intro k l
      have hh := ha k l i j
      unfold w
      split_ifs <;> grind
    simp_rw [h, sum_add_distrib]
    norm_num
  let y := fun i j z => if add i j=z then w i j * f (mass add p q z) else 0
  have one : ∀ z ∈ outputs add, f (mass add p q z) = ∑ i, ∑ j, y i j z := by
    intro z hz
    simpa only [sum_mul,ite_mul,zero_mul,one_mul,y] using
      (congrArg (fun t => t*f (mass add p q z)) (count z hz)).symm
  rw [sum_congr rfl one, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have hy : ∀ j, ∑ z ∈ outputs add, y i j z = w i j * f (mass add p q (add i j)) := by
    intro j
    have mem : add i j ∈ outputs add := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
    simp [y, mem]
  simp_rw [hy]
  rw [← sum_erase_add _ _ (mem_univ i), fiber add ha p q i i]
  have diag : w i i = 1 := by simp [w]
  rw [diag,ite_eq_left rfl,one_mul,add_comm]
  congr 1
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro j hj
  have n := (mem_erase.mp hj).1.symm
  rw [fiber add ha,ite_eq_right n]
  simp [w,n,mul_comm]

theorem fullSupport (add : I → I → G) (ha : IsSidon add)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ((outputs add).filter (fun z => 0 < mass add p q z)).card = (outputs add).card ↔
      ∀ i, 0 < p i ∧ 0 < q i := by
  rw [card_filter_eq_iff]
  constructor
  · intro h i
    have v := h (add i i) (mem_image.mpr ⟨(i,i),mem_univ _,rfl⟩)
    rw [fiber add ha p q i i, ite_eq_left rfl] at v
    exact ⟨pos_of_mul_pos_left v (hq i),pos_of_mul_pos_right v (hp i)⟩
  · intro h z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
    rw [fiber add ha]
    split
    · exact mul_pos (h i).1 (h i).2
    · exact add_pos (mul_pos (h i).1 (h j).2) (mul_pos (h i).2 (h j).1)

theorem cap (add : I → I → G) (ha : IsSidon add) (p q : I → ℝ) (b : ℝ) :
    (∀ z ∈ outputs add, mass add p q z ≤ b) ↔
      (∀ i, p i*q i ≤ b) ∧ (∀ i j, i ≠ j → p i*q j + q i*p j ≤ b) := by
  have m : ∀ i j, add i j ∈ outputs add :=
    fun i j => mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  constructor
  · intro h
    constructor
    · intro i
      simpa only [fiber add ha,ite_true] using h _ (m i i)
    · intro i j e
      simpa only [fiber add ha,ite_eq_right e,edge] using h _ (m i j)
  · intro h z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
    change mass add p q (add i j) ≤ b
    rw [fiber add ha]
    split
    · exact h.1 i
    · exact h.2 i j (by assumption)


end
open Finset

set_option autoImplicit false


variable {I : Type} [Fintype I] [DecidableEq I]

/-- All the possible output atoms when distinct unordered pairs have distinct sums. -/
def Cap (p q : I → ℝ) (B : ℝ) : Prop :=
  (∀ i, p i * q i ≤ B) ∧ (∀ i j, i ≠ j → p i * q j + q i * p j ≤ B)

theorem scaled_unique (p q : I → ℝ) (hn : 3 ≤ (Fintype.card I : ℝ))
    (hp : ∑ i, p i = (Fintype.card I : ℝ)) (hq : ∑ i, q i = (Fintype.card I : ℝ))
    (hc : Cap p q 2) : ∀ i, p i = 1 ∧ q i = 1 := by
  let n : ℝ := Fintype.card I
  have hn' : 3 ≤ n := hn
  have h : ∀ i, n*(p i + q i) - 2*(n-1) ≤ 2*p i*q i := by
    intro i
    have hi : i ∈ (univ : Finset I) := mem_univ i
    have a : (∑ j ∈ univ.erase i, (p i*q j + q i*p j)) ≤ ∑ _j ∈ univ.erase i, (2:ℝ) :=
      sum_le_sum (fun j hj => hc.2 i j (mem_erase.mp hj).1.symm)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
        card_univ, Nat.cast_one] at a
    have b := sum_erase_add univ (fun j => p i*q j + q i*p j) hi
    conv_rhs at b => rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq, hp]
    unfold n
    linarith
  have le : ∀ i, p i + q i ≤ 2 := by
    intro i
    by_contra! bad
    have big : 2*(n-1) ≤ p i + q i := by
      by_contra! small
      have neg := mul_pos (sub_pos.mpr bad) (sub_pos.mpr small)
      nlinarith [h i, sq_nonneg (p i - q i)]
    have := mul_le_mul_of_nonneg_left big (show 0 ≤ n by linarith)
    nlinarith [h i, hc.1 i, mul_nonneg (show 0 ≤ n - 3 by linarith) (show 0 ≤ n+1 by linarith)]
  have eq : ∑ i, (p i + q i) = ∑ _i : I, (2:ℝ) := by
    rw [sum_add_distrib, hp, hq, sum_const, card_univ, nsmul_eq_mul]
    ring
  intro i
  have a := (sum_eq_sum_iff_of_le (fun j _ => le j)).mp eq i (mem_univ i)
  have e := h i
  rw [a] at e
  have z : p i = q i := by
    have : (p i-q i)^2 ≤ 0 := by nlinarith [congrArg (fun t : ℝ => t^2) a]
    nlinarith [sq_nonneg (p i-q i)]
  constructor <;> linarith

theorem minEntropy_ge_three (p q : I → ℝ) (hn : 3 ≤ (Fintype.card I : ℝ))
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    let n : ℝ := Fintype.card I
    Cap p q (2/n^2) ↔ ∀ i, p i = 1/n ∧ q i = 1/n := by
  intro n
  have pos : 0 < n := by change 3 ≤ n at hn; linarith
  constructor
  · intro c
    have sc : Cap (fun i => n*p i) (fun i => n*q i) 2 := by
      constructor
      · intro i
        have := (le_div_iff₀ (sq_pos_of_pos pos)).mp (c.1 i)
        linarith
      · intro i j hij
        have := (le_div_iff₀ (sq_pos_of_pos pos)).mp (c.2 i j hij)
        linarith
    have he := scaled_unique (fun i => n*p i) (fun i => n*q i) hn
      (by rw [← mul_sum, hp, mul_one]) (by rw [← mul_sum, hq, mul_one]) sc
    intro i
    constructor <;> apply (eq_div_iff pos.ne').mpr <;> linarith [(he i).1, (he i).2]
  · intro e
    constructor
    · intro i
      rw [(e i).1, (e i).2]
      field_simp
      norm_num
    · intro i j _
      rw [(e i).1, (e i).2, (e j).1, (e j).2]
      field_simp
      norm_num

#print axioms minEntropy_ge_three

theorem minEntropy_binary (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ((1-p)*(1-q) ≤ 4/9 ∧ p*(1-q)+q*(1-p) ≤ 4/9 ∧ p*q ≤ 4/9) ↔
      (p = 1/3 ∧ q = 1/3) ∨ (p = 2/3 ∧ q = 2/3) := by
  constructor
  · rintro ⟨a,b,c⟩
    let x := (1-p)*(1-q)
    let y := p*(1-q)+q*(1-p)
    let z := p*q
    change x ≤ 4/9 at a
    change y ≤ 4/9 at b
    change z ≤ 4/9 at c
    have total : x+y+z=1 := by unfold x y z; ring
    have nn : 0 ≤ y := add_nonneg (mul_nonneg hp (sub_nonneg.mpr hq'))
      (mul_nonneg hq (sub_nonneg.mpr hp'))
    have disc : y^2 - 4*x*z = (p-q)^2 := by unfold x y z; ring
    have lo : 4/81 ≤ x*z := by
      nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]
    have hi : y^2 ≤ 16/81 := by nlinarith
    have eq : y=4/9 := by nlinarith [sq_nonneg (p-q)]
    have one : p=q := by nlinarith [sq_nonneg (p-q)]
    have split : (p-1/3)*(p-2/3)=0 := by unfold y at eq; rw [← one] at eq; linarith
    rcases mul_eq_zero.mp split with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num

#print axioms minEntropy_binary

variable {G : Type} [DecidableEq G]
theorem minEntropy_sidon (add : I → I → G) (ha : IsSidon add)
    (p q : I → ℝ) (hn : 3 ≤ Fintype.card I)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    let n : ℝ := Fintype.card I
    (∀ z ∈ outputs add, mass add p q z ≤ 2/n^2) ↔
      ∀ i, p i = 1/n ∧ q i = 1/n := by
  intro n
  rw [cap add ha]
  exact minEntropy_ge_three p q (by exact_mod_cast hn) hp hq

theorem sharp (add : I → I → G) (ha : IsSidon add)
    (p q : I → ℝ) (hn : 3 ≤ Fintype.card I)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    ∃ z ∈ outputs add, 2/(Fintype.card I : ℝ)^2 ≤ mass add p q z := by
  by_contra! bad
  have eq := (minEntropy_sidon add ha p q hn hp hq).mp (fun z hz => (bad z hz).le)
  let _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  have e := bad (add i j) (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  rw [fiber add ha, ite_eq_right ne] at e
  unfold edge at e
  rw [(eq i).1, (eq j).1, (eq i).2, (eq j).2] at e
  have h : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (show 0 < Fintype.card I by omega)
  field_simp at e
  linarith

#print axioms minEntropy_sidon
#print axioms sharp
#print axioms fullSupport
end Sidon
