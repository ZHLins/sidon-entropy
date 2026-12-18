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
