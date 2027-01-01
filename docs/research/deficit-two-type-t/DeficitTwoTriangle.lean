-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib

namespace DeficitTwoTriangle

/-- On [0, 1], the exponential loss divided by the adjunction denominator
is nonincreasing. -/
theorem exp_loss_antitone {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.exp (-y) / (2 - y) ≤ Real.exp (-x) / (2 - x) := by
  have hxpos : 0 < 2 - x := by linarith
  have hypos : 0 < 2 - y := by linarith
  have hfac : 2 - x ≤ Real.exp (y - x) * (2 - y) := by
    calc
      2 - x ≤ ((y - x) + 1) * (2 - y) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hypos.le
  apply (div_le_div_iff₀ hypos hxpos).2
  calc
    Real.exp (-y) * (2 - x) ≤ Real.exp (-y) * (Real.exp (y - x) * (2 - y)) :=
      mul_le_mul_of_nonneg_left hfac (Real.exp_nonneg _)
    _ = Real.exp (-x) * (2 - y) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The exact numeric comparison at the left edge of the verified range. -/
theorem endpoint_bound :
    (1 - Real.exp (-1)) ^ 2 <
      (11 / 16 : ℝ) * (1 - Real.exp (-(81 / 200)) / (2 - 81 / 200)) := by
  let x : ℝ := 81 / 200
  let c : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6
  have hc : 0 < c := by norm_num [c, x]
  have hx : 0 ≤ x := by norm_num [x]
  have hce : c ≤ Real.exp x := by
    simpa [c, Finset.sum_range_succ, Nat.factorial] using (Real.sum_le_exp_of_nonneg hx 4)
  have he : Real.exp (-x) ≤ 1 / c := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hc hce
  have hp0 : 0 ≤ 1 - Real.exp (-1) := by
    have := Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)
    linarith
  have hp : 1 - Real.exp (-1) ≤ (63213 / 100000 : ℝ) := by
    linarith [Real.exp_neg_one_gt_d9]
  have hp2 := pow_le_pow_left₀ hp0 hp 2
  have hr : 0 < 2 - x := by norm_num [x]
  have hfactor :
      (11 / 16 : ℝ) * (1 - (1 / c) / (2 - x)) ≤
      (11 / 16 : ℝ) * (1 - Real.exp (-x) / (2 - x)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sub_le_sub_left (div_le_div_of_nonneg_right he hr.le) _
  apply lt_of_le_of_lt hp2
  apply lt_of_lt_of_le _ hfactor
  norm_num [c, x]

/-- The lower bounds from Allagan et al., Corollary 7.12, settle the
part of the type-T objective with external center mass at least 81/200. -/
theorem type_t_region {z w v : ℝ} (hz : (81 / 200 : ℝ) ≤ z) (hz₁ : z ≤ 1)
    (hw : (11 / 16 : ℝ) ≤ w) (hv : (1 - z) * w / (2 - z) ≤ v) :
    (1 - Real.exp (-1)) ^ 2 < w + (v - w) * Real.exp (-z) := by
  have hden : 0 < 2 - z := by linarith
  have hw₀ : 0 ≤ w := by linarith
  have hmono := exp_loss_antitone hz hz₁
  have hfac : 0 ≤ 1 - Real.exp (-(81 / 200)) / (2 - 81 / 200) := by
    apply sub_nonneg.mpr
    have h : Real.exp (-(81 / 200)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact (div_le_iff₀ (by norm_num)).2 (by linarith)
  have hweight :
      w * (1 - Real.exp (-z) / (2 - z)) ≤ w + (v - w) * Real.exp (-z) := by
    have h := mul_le_mul_of_nonneg_right hv (Real.exp_nonneg (-z))
    calc
      w * (1 - Real.exp (-z) / (2 - z)) =
          w + ((1 - z) * w / (2 - z) - w) * Real.exp (-z) := by
        field_simp
        ring
      _ ≤ _ := by nlinarith only [h]
  calc
    (1 - Real.exp (-1)) ^ 2 <
        (11 / 16 : ℝ) * (1 - Real.exp (-(81 / 200)) / (2 - 81 / 200)) := endpoint_bound
    _ ≤ w * (1 - Real.exp (-(81 / 200)) / (2 - 81 / 200)) :=
      mul_le_mul_of_nonneg_right hw hfac
    _ ≤ w * (1 - Real.exp (-z) / (2 - z)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hmono _) hw₀
    _ ≤ _ := hweight

/-- With nonempty shortened center and list size at most three, the
finite-size improvement in Lemma 7.9 settles all external masses. Here u
is the reciprocal of the full list size. -/
theorem type_t_small_list {u z w v : ℝ} (hu : (1 / 3 : ℝ) ≤ u) (hu₁ : u ≤ 1)
    (hz : 0 ≤ z) (hcenter : z ≤ 1 - u) (hw : (11 / 16 : ℝ) ≤ w)
    (hv : (1 - z) * w / (2 - u - z) ≤ v) :
    (1 - Real.exp (-1)) ^ 2 < w + (v - w) * Real.exp (-z) := by
  have hbase : (0 : ℝ) < 2 - u := by linarith
  have hden : (0 : ℝ) < 2 - u - z := by linarith
  have hcomp : 2 - u ≤ Real.exp z * (2 - u - z) := by
    calc
      2 - u ≤ (z + 1) * (2 - u - z) := by
        nlinarith only [mul_nonneg hz (sub_nonneg.mpr hcenter)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hden.le
  have hmono : Real.exp (-z) / (2 - u - z) ≤ 1 / (2 - u) := by
    apply (div_le_div_iff₀ hden hbase).2
    calc
      Real.exp (-z) * (2 - u) ≤ Real.exp (-z) * (Real.exp z * (2 - u - z)) :=
        mul_le_mul_of_nonneg_left hcomp (Real.exp_nonneg _)
      _ = 1 * (2 - u - z) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp₀ : 0 ≤ 1 - Real.exp (-1) := by
    have he := Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)
    linarith
  have hp : 1 - Real.exp (-1) ≤ (63213 / 100000 : ℝ) := by
    linarith [Real.exp_neg_one_gt_d9]
  have hratio : (3 / 5 : ℝ) ≤ 1 / (2 - u) := by
    exact (le_div_iff₀ hbase).2 (by linarith)
  have hwu : (33 / 80 : ℝ) ≤ w / (2 - u) := by
    calc
      (33 / 80 : ℝ) = (11 / 16 : ℝ) * (3 / 5 : ℝ) := by norm_num
      _ ≤ w * (1 / (2 - u)) := mul_le_mul hw hratio (by norm_num) (by linarith)
      _ = _ := (div_eq_mul_one_div w _).symm
  have hrel : w / (2 - u) ≤ w + (v - w) * Real.exp (-z) := by
    have hnonneg : 0 ≤ (1 - u) * w := mul_nonneg (sub_nonneg.mpr hu₁) (by linarith)
    have hm := mul_le_mul_of_nonneg_left hmono hnonneg
    have hv' := mul_le_mul_of_nonneg_right hv (Real.exp_nonneg (-z))
    calc
      w / (2 - u) = w - (1 - u) * w * (1 / (2 - u)) := by
        field_simp
        ring
      _ ≤ w - (1 - u) * w * (Real.exp (-z) / (2 - u - z)) :=
        sub_le_sub_left hm _
      _ = w + ((1 - z) * w / (2 - u - z) - w) * Real.exp (-z) := by
        field_simp
        ring
      _ ≤ _ := by nlinarith only [hv']
  exact (lt_of_le_of_lt (pow_le_pow_left₀ hp₀ hp 2)
    (by norm_num : (63213 / 100000 : ℝ) ^ 2 < 33 / 80)).trans_le (hwu.trans hrel)

#print axioms type_t_region
#print axioms type_t_small_list

end DeficitTwoTriangle
