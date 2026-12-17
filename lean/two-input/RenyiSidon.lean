import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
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
namespace High

theorem aux3_4R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x^2)^3-1-6*(x-1)) + 16 * ((x*(3-x)/2)^3-1-3*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x^2)^3-1-6*(x-1)) + 16 * ((x*(3-x)/2)^3-1-3*(x-1)/2) = (2*x-2)^2 * (
      384 * (2*x-2)^0 * (3-2*x)^4 +
      1408 * (2*x-2)^1 * (3-2*x)^3 +
      2592 * (2*x-2)^2 * (3-2*x)^2 +
      2688 * (2*x-2)^3 * (3-2*x)^1 +
      1112 * (2*x-2)^4 * (3-2*x)^0) / 512 := by ring
  rw [eq]
  positivity

theorem aux3_4L (x : ℝ) (h : 0 < x) (j : x < 1) :
    0 < ((x^2)^3-1-6*(x-1)) + 16 * ((x*(3-x)/2)^3-1-3*(x-1)/2) := by
  have hd : 0 < (1-x) := by linarith
  have hy : 0 < x := by linarith
  have eq : ((x^2)^3-1-6*(x-1)) + 16 * ((x*(3-x)/2)^3-1-3*(x-1)/2) = (1-x)^2 * (
      1536 * (1-x)^0 * x^4 +
      7168 * (1-x)^1 * x^3 +
      23040 * (1-x)^2 * x^2 +
      24576 * (1-x)^3 * x^1 +
      6656 * (1-x)^4 * x^0) / 512 := by ring
  rw [eq]
  positivity


theorem aux4_5R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x^2)^4-1-8*(x-1)) + 32 * ((x*(3-x)/2)^4-1-4*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x^2)^4-1-8*(x-1)) + 32 * ((x*(3-x)/2)^4-1-4*(x-1)/2) = (2*x-2)^2 * (
      12288 * (2*x-2)^0 * (3-2*x)^6 +
      61440 * (2*x-2)^1 * (3-2*x)^5 +
      141312 * (2*x-2)^2 * (3-2*x)^4 +
      208896 * (2*x-2)^3 * (3-2*x)^3 +
      210432 * (2*x-2)^4 * (3-2*x)^2 +
      125952 * (2*x-2)^5 * (3-2*x)^1 +
      32304 * (2*x-2)^6 * (3-2*x)^0) / 4096 := by ring
  rw [eq]
  positivity

theorem aux4_5L (x : ℝ) (h : 0 < x) (j : x < 1) :
    0 < ((x^2)^4-1-8*(x-1)) + 32 * ((x*(3-x)/2)^4-1-4*(x-1)/2) := by
  have hd : 0 < (1-x) := by linarith
  have hy : 0 < x := by linarith
  have eq : ((x^2)^4-1-8*(x-1)) + 32 * ((x*(3-x)/2)^4-1-4*(x-1)/2) = (1-x)^2 * (
      49152 * (1-x)^0 * x^6 +
      393216 * (1-x)^1 * x^5 +
      1523712 * (1-x)^2 * x^4 +
      2752512 * (1-x)^3 * x^3 +
      2408448 * (1-x)^4 * x^2 +
      983040 * (1-x)^5 * x^1 +
      159744 * (1-x)^6 * x^0) / 4096 := by ring
  rw [eq]
  positivity


theorem aux5_6R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x^2)^5-1-10*(x-1)) + 64 * ((x*(3-x)/2)^5-1-5*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x^2)^5-1-10*(x-1)) + 64 * ((x*(3-x)/2)^5-1-5*(x-1)/2) = (2*x-2)^2 * (
      368640 * (2*x-2)^0 * (3-2*x)^8 +
      2457600 * (2*x-2)^1 * (3-2*x)^7 +
      7188480 * (2*x-2)^2 * (3-2*x)^6 +
      12589056 * (2*x-2)^3 * (3-2*x)^5 +
      15452160 * (2*x-2)^4 * (3-2*x)^4 +
      14330880 * (2*x-2)^5 * (3-2*x)^3 +
      9636480 * (2*x-2)^6 * (3-2*x)^2 +
      4021760 * (2*x-2)^7 * (3-2*x)^1 +
      753504 * (2*x-2)^8 * (3-2*x)^0) / 32768 := by ring
  rw [eq]
  positivity


theorem aux6_7R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x^2)^6-1-12*(x-1)) + 128 * ((x*(3-x)/2)^6-1-6*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x^2)^6-1-12*(x-1)) + 128 * ((x*(3-x)/2)^6-1-6*(x-1)/2) = (2*x-2)^2 * (
      10616832 * (2*x-2)^0 * (3-2*x)^10 +
      92405760 * (2*x-2)^1 * (3-2*x)^9 +
      356106240 * (2*x-2)^2 * (3-2*x)^8 +
      806879232 * (2*x-2)^3 * (3-2*x)^7 +
      1214668800 * (2*x-2)^4 * (3-2*x)^6 +
      1318920192 * (2*x-2)^5 * (3-2*x)^5 +
      1101911040 * (2*x-2)^6 * (3-2*x)^4 +
      725084160 * (2*x-2)^7 * (3-2*x)^3 +
      355313664 * (2*x-2)^8 * (3-2*x)^2 +
      111642624 * (2*x-2)^9 * (3-2*x)^1 +
      16315584 * (2*x-2)^10 * (3-2*x)^0) / 262144 := by ring
  rw [eq]
  positivity


theorem aux7_9R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x^2)^7-1-14*(x-1)) + 512 * ((x*(3-x)/2)^7-1-7*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x^2)^7-1-14*(x-1)) + 512 * ((x*(3-x)/2)^7-1-7*(x-1)/2) = (2*x-2)^2 * (
      517472256 * (2*x-2)^0 * (3-2*x)^12 +
      5483003904 * (2*x-2)^1 * (3-2*x)^11 +
      25909395456 * (2*x-2)^2 * (3-2*x)^10 +
      71672659968 * (2*x-2)^3 * (3-2*x)^9 +
      127870009344 * (2*x-2)^4 * (3-2*x)^8 +
      152350949376 * (2*x-2)^5 * (3-2*x)^7 +
      120643117056 * (2*x-2)^6 * (3-2*x)^6 +
      60322848768 * (2*x-2)^7 * (3-2*x)^5 +
      16377489408 * (2*x-2)^8 * (3-2*x)^4 +
      1353547776 * (2*x-2)^9 * (3-2*x)^3 +
      92155392 * (2*x-2)^10 * (3-2*x)^2 +
      318162432 * (2*x-2)^11 * (3-2*x)^1 +
      91532928 * (2*x-2)^12 * (3-2*x)^0) / 2097152 := by ring
  rw [eq]
  positivity


theorem aux9_10R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x^2)^9-1-18*(x-1)) + 1024 * ((x*(3-x)/2)^9-1-9*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x^2)^9-1-18*(x-1)) + 1024 * ((x*(3-x)/2)^9-1-9*(x-1)/2) = (2*x-2)^2 * (
      159752650752 * (2*x-2)^0 * (3-2*x)^16 +
      2440883601408 * (2*x-2)^1 * (3-2*x)^15 +
      17342977277952 * (2*x-2)^2 * (3-2*x)^14 +
      76023236395008 * (2*x-2)^3 * (3-2*x)^13 +
      230021746655232 * (2*x-2)^4 * (3-2*x)^12 +
      509319384662016 * (2*x-2)^5 * (3-2*x)^11 +
      854093095501824 * (2*x-2)^6 * (3-2*x)^10 +
      1108135944650752 * (2*x-2)^7 * (3-2*x)^9 +
      1127988571668480 * (2*x-2)^8 * (3-2*x)^8 +
      909723242594304 * (2*x-2)^9 * (3-2*x)^7 +
      585950408343552 * (2*x-2)^10 * (3-2*x)^6 +
      303434584621056 * (2*x-2)^11 * (3-2*x)^5 +
      126591674351616 * (2*x-2)^12 * (3-2*x)^4 +
      41971014008832 * (2*x-2)^13 * (3-2*x)^3 +
      10520358561792 * (2*x-2)^14 * (3-2*x)^2 +
      1767353573376 * (2*x-2)^15 * (3-2*x)^1 +
      147059095040 * (2*x-2)^16 * (3-2*x)^0) / 134217728 := by ring
  rw [eq]
  positivity


theorem aux10_12R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x^2)^10-1-20*(x-1)) + 4096 * ((x*(3-x)/2)^10-1-10*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x^2)^10-1-20*(x-1)) + 4096 * ((x*(3-x)/2)^10-1-10*(x-1)/2) = (2*x-2)^2 * (
      6922950410240 * (2*x-2)^0 * (3-2*x)^18 +
      120642946990080 * (2*x-2)^1 * (3-2*x)^17 +
      986374471680000 * (2*x-2)^2 * (3-2*x)^16 +
      5024250058506240 * (2*x-2)^3 * (3-2*x)^15 +
      17854340781834240 * (2*x-2)^4 * (3-2*x)^14 +
      46970752204800000 * (2*x-2)^5 * (3-2*x)^13 +
      94728047013396480 * (2*x-2)^6 * (3-2*x)^12 +
      149619445071872000 * (2*x-2)^7 * (3-2*x)^11 +
      187468777116401664 * (2*x-2)^8 * (3-2*x)^10 +
      187607371365744640 * (2*x-2)^9 * (3-2*x)^9 +
      150274537158082560 * (2*x-2)^10 * (3-2*x)^8 +
      96194102757949440 * (2*x-2)^11 * (3-2*x)^7 +
      48985514720624640 * (2*x-2)^12 * (3-2*x)^6 +
      19713871819309056 * (2*x-2)^13 * (3-2*x)^5 +
      6220314333757440 * (2*x-2)^14 * (3-2*x)^4 +
      1522048340951040 * (2*x-2)^15 * (3-2*x)^3 +
      281358640291840 * (2*x-2)^16 * (3-2*x)^2 +
      36149982535680 * (2*x-2)^17 * (3-2*x)^1 +
      2447362184192 * (2*x-2)^18 * (3-2*x)^0) / 1073741824 := by ring
  rw [eq]
  positivity


theorem aux12_0R (x : ℝ) (h : 1 < x) (j : x ≤ 3/2) :
    0 < ((x*(3-x)/2)^12-1-12*(x-1)/2) := by
  have hd : 0 < (2*x-2) := by linarith
  have hy : 0 ≤ (3-2*x) := by linarith
  have eq : ((x*(3-x)/2)^12-1-12*(x-1)/2) = (2*x-2)^2 * (
      180388626432 * (2*x-2)^0 * (3-2*x)^22 +
      3921305141248 * (2*x-2)^1 * (3-2*x)^21 +
      40527042969600 * (2*x-2)^2 * (3-2*x)^20 +
      264829830955008 * (2*x-2)^3 * (3-2*x)^19 +
      1227474071453696 * (2*x-2)^4 * (3-2*x)^18 +
      4290827249516544 * (2*x-2)^5 * (3-2*x)^17 +
      11742403944775680 * (2*x-2)^6 * (3-2*x)^16 +
      25774137904463872 * (2*x-2)^7 * (3-2*x)^15 +
      46115047527284736 * (2*x-2)^8 * (3-2*x)^14 +
      67977310977196032 * (2*x-2)^9 * (3-2*x)^13 +
      83099197796716544 * (2*x-2)^10 * (3-2*x)^12 +
      84515117483925504 * (2*x-2)^11 * (3-2*x)^11 +
      71526123244038144 * (2*x-2)^12 * (3-2*x)^10 +
      50232625372813312 * (2*x-2)^13 * (3-2*x)^9 +
      29099916576808704 * (2*x-2)^14 * (3-2*x)^8 +
      13768869831754752 * (2*x-2)^15 * (3-2*x)^7 +
      5242453778633984 * (2*x-2)^16 * (3-2*x)^6 +
      1571187935167488 * (2*x-2)^17 * (3-2*x)^5 +
      358592025892848 * (2*x-2)^18 * (3-2*x)^4 +
      59157981288736 * (2*x-2)^19 * (3-2*x)^3 +
      6449320931688 * (2*x-2)^20 * (3-2*x)^2 +
      387397539096 * (2*x-2)^21 * (3-2*x)^1 +
      7551629537 * (2*x-2)^22 * (3-2*x)^0) / 68719476736 := by ring
  rw [eq]
  positivity

theorem aux5_0L (x : ℝ) (h : 0 < x) (j : x < 1) :
    0 < ((x*(3-x)/2)^5-1-5*(x-1)/2) := by
  have hd : 0 < (1-x) := by linarith
  have hy : 0 < x := by linarith
  have eq : ((x*(3-x)/2)^5-1-5*(x-1)/2) = (1-x)^2 * (
      122880 * (1-x)^1 * x^7 +
      829440 * (1-x)^2 * x^6 +
      2313216 * (1-x)^3 * x^5 +
      3440640 * (1-x)^4 * x^4 +
      2949120 * (1-x)^5 * x^3 +
      1474560 * (1-x)^6 * x^2 +
      409600 * (1-x)^7 * x^1 +
      49152 * (1-x)^8 * x^0) / 32768 := by ring
  rw [eq]
  positivity


/-- The secant slope in the exponent is increasing, including when the base vanishes. -/
theorem exponent (x a : ℝ) (k : ℕ) (hx : 0 ≤ x) (hk : 0 < (k:ℝ)) (ha : (k:ℝ) ≤ a) :
    a*(x^k-1) ≤ (k:ℝ)*(x^a-1) := by
  have ap : 0 < a := by linarith
  have kp : k ≠ 0 := by exact_mod_cast hk.ne'
  rcases hx.eq_or_lt with e|h
  · subst x
    rw [Real.zero_rpow ap.ne', zero_pow kp]
    linarith
  have cv : ConvexOn ℝ Set.univ (fun t : ℝ => x^t) := by
    refine ⟨convex_univ, ?_⟩
    intro r _ s _ u v hu hv huv
    have := convexOn_exp.2 (Set.mem_univ (Real.log x*r)) (Set.mem_univ (Real.log x*s)) hu hv huv
    simp only [smul_eq_mul, Real.rpow_def_of_pos h]
    simp only [smul_eq_mul] at this
    rw [show Real.log x*(u*r+v*s)=u*(Real.log x*r)+v*(Real.log x*s) by ring]
    exact this
  have e := cv.secant_mono (Set.mem_univ 0) (Set.mem_univ (k:ℝ)) (Set.mem_univ a) hk.ne' ap.ne' ha
  simp only [Real.rpow_natCast, Real.rpow_zero, sub_zero] at e
  linarith [(div_le_div_iff₀ hk ap).mp e]

noncomputable def gap (a x : ℝ) := (x^2)^a - 1 - 2*a*(x-1) +
    (2:ℝ)^a*((x*(3-x)/2)^a-1-a*(x-1)/2)

theorem tangentX (x a : ℝ) (ha : 1 ≤ a) :
    0 ≤ (x^2)^a - 1 - 2*a*(x-1) := by
  have hh := exponent (x^2) a 1 (sq_nonneg _) (by norm_num) (by simpa using ha)
  norm_num at hh
  linarith [mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg (x-1))]

theorem certificate (x a : ℝ) (k l : ℕ)
    (hx : 0 ≤ x) (hx' : x ≤ 3/2) (hk : 1 ≤ (k:ℝ)) (ha : (k:ℝ) ≤ a) (hl : a ≤ (l:ℝ))
    (good : 0 < ((x^2)^k - 1 - 2*(k:ℝ)*(x-1)) +
          (2:ℝ)^l*((x*(3-x)/2)^k-1-(k:ℝ)*(x-1)/2)) : 0 < gap a x := by
  have ap : 0 < a := by linarith
  have kp : 0 < (k:ℝ) := by linarith
  have h1 := exponent (x^2) a k (sq_nonneg _) kp ha
  have h2 := exponent (x*(3-x)/2) a k (by nlinarith) kp ha
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2:ℝ)^a by positivity)
  have z := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hl
  rw [Real.rpow_natCast] at z
  have h4 : 0 < ((x^2)^k - 1 - 2*(k:ℝ)*(x-1)) +
          (2:ℝ)^a*((x*(3-x)/2)^k-1-(k:ℝ)*(x-1)/2) := by
    have t := tangentX x k hk
    rw [Real.rpow_natCast] at t
    rcases le_or_gt ((x*(3-x)/2)^k-1-(k:ℝ)*(x-1)/2) 0 with h|h
    · linarith [mul_le_mul_of_nonpos_right z h]
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos (by positivity) h)
  apply pos_of_mul_pos_right _ kp.le
  unfold gap
  linarith only [mul_pos ap h4, h1, h3]

theorem certificateG (x a : ℝ) (k : ℕ)
    (hx : 0 ≤ x) (hx' : x ≤ 3/2) (hk : 1 ≤ (k:ℝ)) (ha : (k:ℝ) ≤ a)
    (good : 0 < (x*(3-x)/2)^k-1-(k:ℝ)*(x-1)/2) : 0 < gap a x := by
  have ap : 0 < a := by linarith
  have kp : 0 < (k:ℝ) := by linarith
  have h2 := exponent (x*(3-x)/2) a k (by nlinarith) kp ha
  refine add_pos_of_nonneg_of_pos (tangentX x a (by linarith)) (mul_pos (by positivity) ?_)
  apply pos_of_mul_pos_right _ kp.le
  linarith only [mul_pos ap good,h2]

theorem positiveGap (x a : ℝ) (hx : 0 < x) (hj : x ≤ 3/2)
    (hne : x ≠ 1) (ha : 3 ≤ a) : 0 < gap a x := by
  rcases lt_or_gt_of_ne hne with left|right
  · by_cases h4 : a ≤ 4
    · exact certificate x a 3 4 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux3_4L x hx left])
    by_cases h5 : a ≤ 5
    · exact certificate x a 4 5 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux4_5L x hx left])
    exact certificateG x a 5 hx.le hj (by norm_num) (by norm_num; linarith)
      (by norm_num; linarith only [aux5_0L x hx left])
  · by_cases h4 : a ≤ 4
    · exact certificate x a 3 4 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux3_4R x right hj])
    by_cases h5 : a ≤ 5
    · exact certificate x a 4 5 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux4_5R x right hj])
    by_cases h6 : a ≤ 6
    · exact certificate x a 5 6 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux5_6R x right hj])
    by_cases h7 : a ≤ 7
    · exact certificate x a 6 7 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux6_7R x right hj])
    by_cases h9 : a ≤ 9
    · exact certificate x a 7 9 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux7_9R x right hj])
    by_cases h10 : a ≤ 10
    · exact certificate x a 9 10 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux9_10R x right hj])
    by_cases h12 : a ≤ 12
    · exact certificate x a 10 12 hx.le hj (by norm_num) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith only [aux10_12R x right hj])
    exact certificateG x a 12 hx.le hj (by norm_num) (by norm_num; linarith)
      (by norm_num; linarith only [aux12_0R x right hj])

noncomputable def line (a x : ℝ) := 1 + (2:ℝ)^a + a*(2 + (2:ℝ)^a/2)*(x-1)

theorem firstBranch (x a : ℝ) (hx : 0 ≤ x) (hj : x ≤ 3/2)
    (hne : x ≠ 1) (ha : 3 ≤ a) :
    line a x < (x^2)^a + (x*(3-x))^a := by
  rcases hx.eq_or_lt with hz|hp
  · subst x
    have b := Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) a
    unfold line
    have pos : 0 < a := by linarith
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, Real.zero_rpow pos.ne']
    nlinarith
  have g := positiveGap x a hp hj hne ha
  have fact : (x*(3-x))^a = (2:ℝ)^a*(x*(3-x)/2)^a := by
    rw [← Real.mul_rpow (by norm_num) (by nlinarith : 0 ≤ x*(3-x)/2)]
    congr 1
    ring
  rw [fact]
  unfold gap at g
  unfold line
  linarith


end High

def F (a x : ℝ) := (x^2)^a + (x*(3-x))^a
def D (a x : ℝ) := 2*x*(x^2)^(a-1) + (3-2*x)*(x*(3-x))^(a-1)
def curv (t z : ℝ) := 2*(2*t+1)*z^t + t*(1-z)^2/z-2

theorem below (t z : ℝ) (ht : 0 < t) (ht' : t ≤ 2) (hz : 0 < z) :
    0 < curv t z := by
  have bound : (2:ℝ)^t ≤ 1+2*t := by
    have cv := convexOn_exp.2 (Set.mem_univ (Real.log 2 * 2)) (Set.mem_univ 0)
      (show 0 ≤ t/2 by linarith) (show 0 ≤ 1-t/2 by linarith) (by ring)
    simp only [smul_eq_mul, Real.exp_zero] at cv
    rw [show t/2*(Real.log 2*2)+(1-t/2)*0 = Real.log 2*t by ring,
        ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_two] at cv
    linarith
  have tan : 1 + t - t/(2*z) ≤ (2*z)^t := by
    have e := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 2*z by positivity))
    rw [Real.log_inv] at e
    have d := Real.add_one_le_exp (Real.log (2*z)*t)
    rw [Real.rpow_def_of_pos (by positivity)]
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_right e ht.le]
  rw [Real.mul_rpow (by norm_num) hz.le] at tan
  have m := mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hz.le t)
  have r : 2*(1+t-t/(2*z))+t*(1-z)^2/z-2=t*z := by field_simp; ring
  unfold curv
  linarith [mul_pos ht hz]

theorem above (b z : ℝ) (hb : 0 < b) (hb' : b < 1) (hz : 0 < z) :
    curv (-b) z < 0 := by
  have k : ∀ w : ℝ, 0 < w → w^b ≤ 1+b*(w-1) := by
    intro w hw
    have h := convexOn_exp.2 (Set.mem_univ (Real.log w)) (Set.mem_univ 0)
      hb.le (show 0 ≤ 1-b by linarith) (by ring)
    simp only [smul_eq_mul, Real.exp_zero] at h
    rw [Real.exp_log hw, show b*Real.log w+(1-b)*0=Real.log w*b by ring] at h
    rw [Real.rpow_def_of_pos hw]
    linarith
  have nn : 0 ≤ (1-z)^2/z := by positivity
  have pp := Real.rpow_pos_of_pos hz (-b)
  unfold curv
  rw [mul_div_assoc]
  by_cases h : 0 ≤ 1-2*b
  · have j := k 2 (by norm_num)
    have jm := mul_le_mul_of_nonneg_left j h
    have lim : 1-2*b ≤ (2:ℝ)^(-b) := by
      rw [Real.rpow_neg (by norm_num), ← one_div, le_div_iff₀ (by positivity)]
      nlinarith
    have m := mul_le_mul_of_nonneg_right lim pp.le
    rw [← Real.mul_rpow (by norm_num) hz.le] at m
    have t := k (2*z)⁻¹ (by positivity)
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at t
    have u : 2*(1+b*((2*z)⁻¹-1))-b*((1-z)^2/z)-2 = -(b*z) := by field_simp; ring
    linarith only [m,t,u,mul_pos hb hz]
  · nlinarith [mul_nonneg (show 0 ≤ 2*b-1 by linarith) pp.le, mul_nonneg hb.le nn]

theorem curvSign (a z : ℝ) (ha : 0 < a) (ha' : a ≤ 3) (hne : a ≠ 1) (hz : 0 < z) :
    0 < (a-1)*curv (a-1) z := by
  rcases lt_or_gt_of_ne hne with h|h
  · apply mul_pos_of_neg_of_neg (by linarith)
    rw [show a-1 = -(1-a) by ring]
    exact above _ _ (by linarith) (by linarith) hz
  · exact mul_pos (by linarith) (below _ _ (by linarith) (by linarith) hz)

theorem dF (a x : ℝ) (hx : 0 < x) (hx' : x < 3) :
    HasDerivAt (F a) (a*D a x) x := by
  have i := hasDerivAt_id' x
  have xp : 0 < x*(3-x) := mul_pos hx (by linarith)
  have da := (i.pow 2).rpow_const (p:=a) (Or.inl (pow_ne_zero 2 hx.ne'))
  have db := (i.mul (i.const_sub 3)).rpow_const (p:=a) (Or.inl xp.ne')
  convert da.add db using 1 <;> try rfl
  unfold D
  norm_num
  ring

theorem dD (a x : ℝ) (hx : 0 < x) (hx' : x < 3) :
    HasDerivAt (D a) ((x*(3-x))^(a-1)*curv (a-1) (x/(3-x))) x := by
  have i := hasDerivAt_id' x
  have hp : 0 < 3-x := by linarith
  have xp := mul_pos hx hp
  have da := (i.const_mul 2).mul ((i.pow 2).rpow_const (p:=a-1) (Or.inl (pow_ne_zero 2 hx.ne')))
  have db := ((i.const_mul 2).const_sub 3).mul
    ((i.mul (i.const_sub 3)).rpow_const (p:=a-1) (Or.inl xp.ne'))
  convert da.add db using 1 <;> try rfl
  unfold curv
  have ratio : (x/(3-x))^(a-1) = (x^2)^(a-1) / (x*(3-x))^(a-1) := by
    rw [← Real.div_rpow (sq_nonneg _) xp.le]
    congr 1
    field_simp
  simp only [Pi.pow_apply, Pi.mul_apply]
  rw [ratio, Real.rpow_sub_one (pow_ne_zero 2 hx.ne') (a-1), Real.rpow_sub_one xp.ne' (a-1)]
  norm_num
  have t := Real.rpow_pos_of_pos xp (a-1)
  field_simp
  ring

theorem incD (a : ℝ) (ha : 0 < a) (ha' : a ≤ 3) (hne : a ≠ 1) :
    StrictMonoOn (fun x => (a-1)*D a x) (Set.Ioo (0:ℝ) 3) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x h
    exact ((dD a x h.1 h.2).const_mul (a-1)).continuousAt.continuousWithinAt
  intro x h
  rw [interior_Ioo] at h
  rw [((dD a x h.1 h.2).const_mul (a-1)).deriv]
  have b := sub_pos.mpr h.2
  have c := curvSign a (x/(3-x)) ha ha' hne (div_pos h.1 b)
  linarith only [mul_pos (Real.rpow_pos_of_pos (mul_pos h.1 b) (a-1)) c]

theorem lowBranch (x a : ℝ) (hx : 0 ≤ x) (hj : x ≤ 3/2)
    (hne : x ≠ 1) (ha : 0 < a) (ha' : a ≤ 3) (han : a ≠ 1) :
    0 < (a-1)*((x^2)^a+(x*(3-x))^a - (1+2^a + a*(2+2^a/2)*(x-1))) := by
  have cv : Continuous (F a) := by
    unfold F
    exact ((continuous_id'.pow 2).rpow_const (fun _ => Or.inr ha.le)).add
      ((continuous_id'.mul (continuous_const.sub continuous_id')).rpow_const (fun _ => Or.inr ha.le))
  have hh : ∀ u v : ℝ, 0 ≤ u → u < v → v < 3 →
      ∃ z ∈ Set.Ioo u v, a*D a z*(v-u) = F a v - F a u := by
    intro u v hu hv hv'
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (F a) (fun t => a*D a t) hv
      cv.continuousOn (fun y hy => dF a y (lt_of_le_of_lt hu hy.1) (lt_trans hy.2 hv'))
    exact ⟨z, hz, (eq_div_iff (sub_pos.mpr hv).ne').mp he⟩
  have f : F a 1 = 1 + 2^a := by unfold F; norm_num
  have d : D a 1 = 2+2^a/2 := by
    unfold D
    norm_num
    rw [Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  have a1 : (1:ℝ) ∈ Set.Ioo (0:ℝ) 3 := by constructor <;> norm_num
  change 0 < (a-1)*(F a x - _)
  rcases lt_or_gt_of_ne hne with hl|hr
  · obtain ⟨z,hz,e⟩ := hh x 1 hx hl (by norm_num)
    have h := incD a ha ha' han (show z ∈ Set.Ioo (0:ℝ) 3 from
      ⟨lt_of_le_of_lt hx hz.1, lt_trans hz.2 a1.2⟩) a1 hz.2
    dsimp only at h
    rw [d] at h
    rw [f] at e
    linarith only [mul_lt_mul_of_pos_right h (mul_pos ha (sub_pos.mpr hl)),
      congrArg (fun t => (a-1)*t) e]
  · obtain ⟨z,hz,e⟩ := hh 1 x (by norm_num) hr (by linarith)
    have h := incD a ha ha' han a1 (show z ∈ Set.Ioo (0:ℝ) 3 from
      ⟨lt_trans a1.1 hz.1, lt_trans hz.2 (by linarith)⟩) hz.1
    dsimp only at h
    rw [d] at h
    rw [f] at e
    linarith only [mul_lt_mul_of_pos_right h (mul_pos ha (sub_pos.mpr hr)),
      congrArg (fun t => (a-1)*t) e]


theorem tangent (x a : ℝ) (hx : 0 ≤ x) (hj : x ≤ 3/2) (hne : x ≠ 1)
    (ha : 0 < a) (han : a ≠ 1) :
    0 < (a-1)*((x^2)^a+(x*(3-x))^a - (1+2^a + a*(2+2^a/2)*(x-1))) := by
  rcases le_total a 3 with l|r
  · exact lowBranch x a hx hj hne ha l han
  · exact mul_pos (by linarith) (sub_pos.mpr (High.firstBranch x a hx hj hne r))

def φ (a z : ℝ) := (a-1)*z^a
def slope (a z : ℝ) := (a-1)*a*z^(a-1)
def line (a x : ℝ) := (a-1)*(1+2^a + a*(2+2^a/2)*(x-1))

theorem slopeMul (a z : ℝ) (hz : 0 < z) : slope a z * z = a*φ a z := by
  unfold slope φ
  rw [Real.rpow_sub hz, Real.rpow_one]
  field_simp
theorem slopeMono {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≤ y) :
    slope a x ≤ slope a y := by
  unfold slope
  rcases le_total 1 a with e|e
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h (by linarith))
      (mul_nonneg (by linarith) ha.le)
  · exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx h (by linarith))
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)

theorem support (a z y : ℝ) (ha : 0 < a) (hz : 0 < z) (hy : 0 ≤ y) :
    φ a z + slope a z*(y-z) ≤ φ a y := by
  have cv : Continuous (φ a) :=
    continuous_const.mul (continuous_id'.rpow_const (fun _ => Or.inr ha.le))
  have m : ∀ u v : ℝ, 0 ≤ u → u < v →
      ∃ r ∈ Set.Ioo u v, slope a r*(v-u) = φ a v - φ a u := by
    intro u v hu hv
    have der : ∀ x ∈ Set.Ioo u v, HasDerivAt (φ a) (slope a x) x := by
      intro x hx
      have d := ((hasDerivAt_id' x).rpow_const (p:=a)
        (Or.inl (lt_of_le_of_lt hu hx.1).ne')).const_mul (a-1)
      convert d using 1 <;> try rfl
      unfold slope
      ring
    obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope _ _ hv cv.continuousOn der
    exact ⟨r,hr,(eq_div_iff (sub_pos.mpr hv).ne').mp e⟩
  rcases lt_trichotomy y z with h|h|h
  · obtain ⟨r,hr,e⟩ := m y z hy h
    linarith [mul_le_mul_of_nonneg_right (slopeMono ha (lt_of_le_of_lt hy hr.1) hr.2.le)
      (sub_nonneg.mpr h.le)]
  · rw [h]; simp
  · obtain ⟨r,hr,e⟩ := m z y hz.le h
    linarith [mul_le_mul_of_nonneg_right (slopeMono ha hz hr.1.le) (sub_nonneg.mpr h.le)]

theorem atOne (a : ℝ) (ha : 0 < a) (ne : a ≠ 1) : (a-1)*a < slope a 2 := by
  unfold slope
  rcases lt_or_gt_of_ne ne with e|e
  · have b := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num)
      (show a-1 < 0 by linarith)
    rw [Real.rpow_zero] at b
    simpa using mul_lt_mul_of_neg_left b (mul_neg_of_neg_of_pos (sub_neg.mpr e) ha)
  · have b := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num)
      (show 0 < a-1 by linarith)
    rw [Real.rpow_zero] at b
    simpa using mul_lt_mul_of_pos_left b (mul_pos (sub_pos.mpr e) ha)
/-- A tangent at an intermediate point dominates the tangent at 2 at the far endpoint. -/
theorem extra (a b w : ℝ) (ha : 0 < a) (hw : 0 < w)
    (h : (b ≤ w ∧ w ≤ 2) ∨ (2 ≤ w ∧ w ≤ b)) :
    φ a 2 + slope a 2*(b-2) ≤ φ a w + slope a w*(b-w) := by
  have t := support a 2 w ha (by norm_num) hw.le
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · linarith [mul_nonneg (sub_nonneg.mpr (slopeMono ha hw h2)) (sub_nonneg.mpr h1)]
  · linarith [mul_nonneg (sub_nonneg.mpr (slopeMono ha (by norm_num) h1)) (sub_nonneg.mpr h2)]

noncomputable def affine (a c x : ℝ) :=
  (a-1)+c*φ a 2 + (2*(a-1)*a+(2*c-1)*slope a 2)*(x-1)

theorem reduce (a c x r t : ℝ) (ha : 0 < a) (ne : a ≠ 1) (hc : 1 ≤ c)
    (hr : 0 < r) (hr' : r ≤ 3/2) (hrx : r ≤ x)
    (hcse : r = x ∨ r = 3/2) :
    let z := r^2
    let w := r*(3-r)
    affine a c x - line a r + (slope a w-slope a z)*(z-t) ≤
      slope a z*(t-z) + (c-1)*φ a w + slope a w*((2*c+1)*x-t-c*w) := by
  intro z w
  have wp : 0 < w := by unfold w; nlinarith
  have ew : (2*r ≤ w ∧ w ≤ 2) ∨ (2 ≤ w ∧ w ≤ 2*r) := by
    unfold w
    rcases le_total r 1 with h|h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have ex := mul_le_mul_of_nonneg_left (extra a (2*r) w ha wp ew) (sub_nonneg.mpr hc)
  have inc : (2*(a-1)*a+(2*c-1)*slope a 2)*(x-r) ≤
      (2*c+1)*slope a w*(x-r) := by
    rcases hcse with h|h
    · rw [h]; simp
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hrx)
    have ww : 2 ≤ w := by unfold w; rw [h]; norm_num
    have g := mul_le_mul_of_nonneg_left (slopeMono ha (by norm_num) ww)
      (show 0 ≤ 2*c+1 by linarith)
    linarith [atOne a ha ne]
  have key := slopeMul a 2 (by norm_num)
  have eq : z+w = 3*r := by unfold z w; ring
  unfold affine line φ
  unfold φ at ex key
  linarith only [ex, inc, congrArg (fun v => slope a w*v) eq, congrArg (fun v : ℝ => v*(r-1)) key]

open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def edge (p q : I → ℝ) (i j : I) := p i*q j + q i*p j

noncomputable def localPower (a : ℝ) (p q : I → ℝ) (i : I) :=
  φ a (p i*q i) + (∑ j ∈ univ.erase i, φ a (edge p q i j))/2

theorem linearize (a n c : ℝ) (ha : 0 < a) (hn : (Fintype.card I : ℝ) = n)
    (hc : 2*c+1=n)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = n) (sq : ∑ i, q i = n)
    (i : I) (z w : ℝ) (hz : 0 < z) (hw : 0 < w) :
    let t := p i*q i
    let x := (p i+q i)/2
    φ a z + slope a z*(t-z)+c*φ a w + slope a w*((2*c+1)*x-t-c*w) ≤
      localPower a p q i := by
  intro t x
  have hcard : ((univ.erase i).card : ℝ) = 2*c := by
    rw [card_erase_of_mem (mem_univ i), Nat.cast_sub (card_pos.mpr ⟨i,mem_univ i⟩),
       card_univ, Nat.cast_one]
    linarith
  have hs : ∑ j ∈ univ.erase i, edge p q i j = 2*((2*c+1)*x-t) := by
    have b := sum_erase_add univ (edge p q i) (mem_univ i)
    unfold edge at b ⊢
    conv_rhs at b => rw [sum_add_distrib, ← mul_sum, ← mul_sum, sq, sp, ← hc]
    unfold x t
    linarith
  have r : (∑ j ∈ univ.erase i, (φ a w + slope a w*(edge p q i j-w))) ≤
      ∑ j ∈ univ.erase i, φ a (edge p q i j) := by
    apply sum_le_sum
    intro j _
    apply support a w _ ha hw
    exact add_nonneg (mul_nonneg (hp i) (hq j)) (mul_nonneg (hq i) (hp j))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sub_distrib, hs,
      sum_const, nsmul_eq_mul, hcard] at r
  have d := support a z (p i*q i) ha hz (mul_nonneg (hp i) (hq i))
  unfold localPower
  unfold t at *
  linarith

theorem penalty (a r x t : ℝ) (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 3/2)
    (hs : r=x ∨ r=3/2) (ht : t ≤ x^2) :
    0 ≤ (slope a (r*(3-r))-slope a (r^2))*(r^2-t) := by
  rcases hs with h|h
  · have le : r^2 ≤ r*(3-r) := by nlinarith
    exact mul_nonneg (sub_nonneg.mpr (slopeMono ha (pow_pos hr 2) le))
      (sub_nonneg.mpr (by rw [h]; exact ht))
  · rw [h, show (3/2:ℝ)*(3-3/2)=(3/2:ℝ)^2 by norm_num]
    simp
theorem localEstimate (a n c : ℝ) (ha : 0 < a) (ne : a ≠ 1) (hn : (Fintype.card I : ℝ) = n)
    (hc : 2*c+1=n) (cl : 1 ≤ c)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = n) (sq : ∑ i, q i = n) (i : I) :
    affine a c ((p i+q i)/2) ≤ localPower a p q i ∧
    (affine a c ((p i+q i)/2) = localPower a p q i → p i=1 ∧ q i=1) := by
  let x := (p i+q i)/2
  let t := p i*q i
  have hx : 0 ≤ x := by unfold x; linarith [hp i,hq i]
  have ht : t ≤ x^2 := by unfold t x; nlinarith [sq_nonneg (p i-q i)]
  change affine a c x ≤ _ ∧ (affine a c x = _ → _)
  rcases hx.eq_or_lt with hz|pos
  · have ep : p i = 0 := by unfold x at hz; linarith [hp i,hq i]
    have eq : q i = 0 := by unfold x at hz; linarith [hp i,hq i]
    have le : localPower a p q i = 0 := by
      unfold localPower edge φ
      simp [ep, eq, Real.zero_rpow ha.ne']
    have ng := tangent 0 a (by norm_num) (by norm_num) (by norm_num) ha ne
    norm_num [Real.zero_rpow ha.ne'] at ng
    have ad := support a 2 0 ha (by norm_num) (by norm_num)
    unfold φ at ad
    rw [Real.zero_rpow ha.ne'] at ad
    have ex := mul_le_mul_of_nonneg_left ad (sub_nonneg.mpr cl)
    have key := slopeMul a 2 (by norm_num)
    unfold φ at key
    have neg : affine a c x < 0 := by
      rw [← hz]
      unfold affine φ
      linarith only [ng, ex, key]
    rw [le]
    exact ⟨neg.le, fun e => False.elim (neg.ne e)⟩
  let r := min x (3/2)
  have hr : 0 < r := lt_min pos (by norm_num)
  have hr' : r ≤ 3/2 := min_le_right _ _
  have hrx : r ≤ x := min_le_left _ _
  have hs : r=x ∨ r=3/2 := min_choice _ _
  have d := linearize a n c ha hn hc p q hp hq sp sq i (r^2) (r*(3-r))
    (by positivity) (by nlinarith)
  have e := reduce a c x r t ha ne cl hr hr' hrx hs
  have k : affine a c x + (φ a (r^2)+φ a (r*(3-r))-line a r) +
      (slope a (r*(3-r))-slope a (r^2))*(r^2-t) ≤ localPower a p q i := by
    unfold x t at *
    linarith only [d,e]
  have pe := penalty a r x t ha hr hr' hs ht
  by_cases h1 : r = 1
  · have hx1 : x=1 := by rcases hs with h|h <;> linarith
    rw [h1] at k pe
    have eql : φ a ((1:ℝ)^2)+φ a ((1:ℝ)*(3-1))-line a 1 = 0 := by
      unfold line φ
      norm_num
      ring
    rw [eql] at k
    constructor
    · linarith
    intro eq
    have tr : 0 < slope a (1*(3-1))-slope a (1^2) := by
      have := atOne a ha ne
      unfold slope at *
      norm_num
      linarith
    have ht1 : t=1 := by
      rw [hx1] at ht
      by_contra bad
      have st : t < 1 := lt_of_le_of_ne (by simpa using ht) bad
      have := mul_pos tr (show 0 < (1:ℝ)^2-t by linarith)
      linarith
    unfold t at ht1
    unfold x at hx1
    have : (p i-q i)^2 ≤ 0 := by nlinarith [congrArg (fun y : ℝ => y^2) hx1]
    have qe : p i = q i := by nlinarith [sq_nonneg (p i-q i)]
    constructor <;> linarith
  · have h : 0 < φ a (r^2)+φ a (r*(3-r))-line a r := by
      unfold φ line
      linarith only [tangent r a hr.le hr' h1 ha ne]
    have strict : affine a c x < localPower a p q i := by linarith only [k,pe,h]
    exact ⟨strict.le, fun eq => False.elim (strict.ne eq)⟩

/-- Power sum over unordered pairs. Every off-diagonal mass occurs in two rows. -/
noncomputable def moment (a : ℝ) (p q : I → ℝ) := ∑ i, localPower a p q i

theorem totalEstimate (a n c : ℝ) (ha : 0 < a) (ne : a ≠ 1) (hn : (Fintype.card I : ℝ) = n)
    (hc : 2*c+1=n) (cl : 1 ≤ c)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = n) (sq : ∑ i, q i = n) :
    n*((a-1)+c*φ a 2) ≤ moment a p q ∧
    (n*((a-1)+c*φ a 2) = moment a p q → ∀ i, p i=1 ∧ q i=1) := by
  have he : ∑ i, affine a c ((p i+q i)/2) = n*((a-1)+c*φ a 2) := by
    unfold affine
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sub_distrib,
      show ∑ i, (p i+q i)/2 = (∑ i, (p i+q i))/2 by simp_rw [div_eq_mul_inv, sum_mul], sum_add_distrib, sp, sq, sum_const, nsmul_eq_mul, card_univ, hn]
    ring
  rw [← he]
  have h := localEstimate a n c ha ne hn hc cl p q hp hq sp sq
  have le : ∀ i ∈ (univ : Finset I), affine a c ((p i+q i)/2) ≤ localPower a p q i :=
    fun i _ => (h i).1
  exact ⟨sum_le_sum le, fun eq i => (h i).2 ((sum_eq_sum_iff_of_le le).mp eq i (mem_univ i))⟩

theorem uniformMoment (I : Type) [Fintype I] [DecidableEq I] (a n c : ℝ) (hn : (Fintype.card I : ℝ) = n) (hc : 2*c+1=n) :
    moment a (fun _ : I => 1) (fun _ => 1) = n*((a-1)+c*φ a 2) := by
  have per : ∀ i : I, localPower a (fun _ => 1) (fun _ => 1) i = (a-1)+c*φ a 2 := by
    intro i
    unfold localPower edge
    simp only [one_mul, show (1:ℝ)+1=2 by norm_num, show φ a 1 = a-1 by simp [φ]]
    rw [sum_const, nsmul_eq_mul,
        card_erase_of_mem (mem_univ i), Nat.cast_sub (card_pos.mpr ⟨i,mem_univ i⟩),
        card_univ, Nat.cast_one, hn, ← hc]
    ring
  unfold moment
  simp_rw [per]
  rw [sum_const, nsmul_eq_mul, card_univ, hn]


theorem scaleMoment (a n : ℝ) (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    moment a (fun i => n*p i) (fun i => n*q i) = (n^2)^a * moment a p q := by
  unfold moment
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have ed : ∀ j, φ a (edge (fun i => n*p i) (fun i => n*q i) i j) =
      (n^2)^a * φ a (edge p q i j) := by
    intro j
    have eq : edge (fun i => n*p i) (fun i => n*q i) i j = n^2*edge p q i j := by
      unfold edge; ring
    unfold φ
    rw [eq, Real.mul_rpow (sq_nonneg _) (show 0 ≤ edge p q i j from
      add_nonneg (mul_nonneg (hp i) (hq j)) (mul_nonneg (hq i) (hp j)))]
    ring
  unfold localPower
  simp_rw [ed]
  rw [← mul_sum, show n*p i*(n*q i) = n^2*(p i*q i) by ring]
  unfold φ
  rw [Real.mul_rpow (sq_nonneg _) (mul_nonneg (hp i) (hq i))]
  ring

theorem signedBound (a : ℝ) (ha : 0 < a) (ne : a ≠ 1) (hn : 3 ≤ (Fintype.card I : ℝ))
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    let n : ℝ := Fintype.card I
    let u : I → ℝ := fun _ => 1/n
    moment a u u ≤ moment a p q ∧
    (moment a u u = moment a p q → ∀ i, p i = u i ∧ q i = u i) := by
  intro n u
  change 3 ≤ n at hn
  have np : 0 < n := by linarith
  let c := (n-1)/2
  have hc : 2*c+1=n := by unfold c; ring
  have cl : 1 ≤ c := by linarith
  have hu : ∀ i, 0 ≤ u i := fun _ => by unfold u; positivity
  have eq : (fun i => n*u i) = (fun _ : I => (1:ℝ)) := by
    funext i
    unfold u
    field_simp
  have a1 := totalEstimate a n c ha ne rfl hc cl (fun i => n*p i) (fun i => n*q i)
    (fun i => mul_nonneg np.le (hp i)) (fun i => mul_nonneg np.le (hq i))
    (by rw [← mul_sum, sp, mul_one]) (by rw [← mul_sum, sq, mul_one])
  have au := scaleMoment a n u u hu hu
  rw [eq, uniformMoment I a n c rfl hc] at au
  rw [au, scaleMoment a n p q hp hq] at a1
  refine ⟨le_of_mul_le_mul_left a1.1 (by positivity), ?_⟩
  intro e i
  have d := a1.2 (by rw [e]) i
  unfold u
  constructor <;> apply (eq_div_iff np.ne').mpr <;> linarith [d.1,d.2]

def raw (a : ℝ) (p q : I → ℝ) :=
  ∑ i, ((p i*q i)^a + (∑ j ∈ univ.erase i, (edge p q i j)^a)/2)

theorem signedRaw (a : ℝ) (p q : I → ℝ) : moment a p q = (a-1)*raw a p q := by
  unfold moment raw localPower φ
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  ring

theorem rawPos (a : ℝ) (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) : 0 < raw a p q := by
  have pick : ∀ f : I → ℝ, ∑ i, f i = 1 → ∃ i, 0 < f i := by
    intro f hs
    by_contra! h
    have t := sum_nonpos (s:=univ) (fun i _ => h i)
    linarith
  obtain ⟨i,pi⟩ := pick p sp
  obtain ⟨j,qj⟩ := pick q sq
  have ed : ∀ k l, 0 ≤ (edge p q k l)^a := fun k l =>
    Real.rpow_nonneg (add_nonneg (mul_nonneg (hp k) (hq l)) (mul_nonneg (hq k) (hp l))) _
  have di : ∀ k, 0 ≤ (p k*q k)^a := fun k => Real.rpow_nonneg (mul_nonneg (hp k) (hq k)) _
  unfold raw
  apply sum_pos'
  · exact fun k _ => add_nonneg (di k) (div_nonneg (sum_nonneg fun l _ => ed k l) (by norm_num))
  refine ⟨i, mem_univ i, ?_⟩
  by_cases e : j=i
  · subst j
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (mul_pos pi qj) _)
      (div_nonneg (sum_nonneg fun l _ => ed i l) (by norm_num))
  refine add_pos_of_nonneg_of_pos (di i) (div_pos ?_ (by norm_num))
  apply sum_pos' (fun l _ => ed i l)
  exact ⟨j, mem_erase.mpr ⟨e,mem_univ _⟩,
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (mul_pos pi qj) (mul_nonneg (hq i) (hp j))) _⟩

def renyi (a : ℝ) (p q : I → ℝ) := Real.log (raw a p q) / (1-a)

theorem renyi_pair (a : ℝ) (ha : 0 < a) (ne : a ≠ 1)
    (hn : 3 ≤ (Fintype.card I : ℝ))
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    let n : ℝ := Fintype.card I
    let u : I → ℝ := fun _ => 1/n
    renyi a p q ≤ renyi a u u ∧
    (renyi a p q = renyi a u u → ∀ i, p i = u i ∧ q i = u i) := by
  intro n u
  have h := signedBound a ha ne hn p q hp hq sp sq
  change moment a u u ≤ moment a p q ∧ (moment a u u = moment a p q → _) at h
  by_cases eq : moment a u u = moment a p q
  · have d := h.2 eq
    have e : p = u := funext (fun i => (d i).1)
    have f : q = u := funext (fun i => (d i).2)
    exact ⟨by rw [e,f], fun _ => d⟩
  have strict := lt_of_le_of_ne h.1 eq
  rw [signedRaw, signedRaw] at strict
  have v : renyi a p q < renyi a u u := by
    unfold renyi
    rcases lt_or_gt_of_ne ne with l|l
    · have b : raw a p q < raw a u u := by
        by_contra! bad
        exact strict.not_ge (mul_le_mul_of_nonpos_left bad (by linarith))
      exact div_lt_div_of_pos_right (Real.log_lt_log (rawPos a p q hp hq sp sq) b) (by linarith)
    · have b : raw a u u < raw a p q := lt_of_mul_lt_mul_left strict (by linarith)
      have np : 0 < n := by change 3 ≤ n at hn; linarith
      have up : ∀ i, 0 ≤ u i := fun _ => by unfold u; positivity
      have us : ∑ i, u i = 1 := by
        unfold u
        rw [sum_const, nsmul_eq_mul, card_univ]
        change n*(1/n) = 1
        field_simp
      exact div_lt_div_of_neg_of_lt (by linarith) (Real.log_lt_log (rawPos a u u up up us us) b)
  exact ⟨v.le, fun e => False.elim (v.ne e)⟩


end

noncomputable section
open Finset

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]

def IsSidon (add : I → I → G) : Prop :=
  ∀ k l i j, add k l = add i j ↔ (k=i ∧ l=j) ∨ (k=j ∧ l=i)

def mass (add : I → I → G) (p q : I → ℝ) (z : G) :=
  ∑ k, ∑ l, if add k l=z then p k*q l else 0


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


def outputRenyi (add : I → I → G) (a : ℝ) (p q : I → ℝ) :=
  Real.log (∑ z ∈ outputs add, (mass add p q z)^a) / (1-a)

theorem identify (add : I → I → G) (ha : IsSidon add) (a : ℝ) (p q : I → ℝ) :
    outputRenyi add a p q = renyi a p q := by
  unfold outputRenyi renyi raw
  rw [transform add ha p q (fun x => x^a)]

theorem renyi_sidon (add : I → I → G) (hs : IsSidon add)
    (a : ℝ) (ha : 0 < a) (ne : a ≠ 1) (hn : 3 ≤ Fintype.card I)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    let u : I → ℝ := fun _ => 1/(Fintype.card I : ℝ)
    outputRenyi add a p q ≤ outputRenyi add a u u ∧
    (outputRenyi add a p q = outputRenyi add a u u ↔
      ∀ i, p i = u i ∧ q i = u i) := by
  intro u
  rw [identify add hs a p q, identify add hs a u u]
  have r := renyi_pair a ha ne (by exact_mod_cast hn) p q hp hq sp sq
  refine ⟨r.1, r.2, ?_⟩
  intro e
  have eqp : p = u := funext fun i => (e i).1
  have eqq : q = u := funext fun i => (e i).2
  rw [eqp,eqq]

#print axioms tangent
#print axioms renyi_sidon
#print axioms fullSupport
#print axioms cap
end
end Sidon
