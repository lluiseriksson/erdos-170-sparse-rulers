import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pure Finite-Sum Concentration (Chebyshev + Markov + Averaging) on `Fin k → Fin T`

Avoids heavy `MeasureTheory` imports by working directly with exact finite sums
over the uniform sample space `Ω := Fin k → Fin T` (`|Ω| = T ^ k`).
-/

noncomputable section

open scoped BigOperators

namespace SparseRulers.FiniteProb

section PiSums

variable {k T : ℕ}

/-- Splitting a sum over `Fin k → Fin T` at one coordinate `t : Fin k`. -/
lemma sum_pi_single_coord (t : Fin k) (f : Fin T → ℝ) :
    (∑ ω : Fin k → Fin T, f (ω t)) = (T ^ (k - 1) : ℝ) * (∑ x : Fin T, f x) := by
  classical
  have hk : 1 ≤ k := by have := t.isLt; omega
  -- Bijection (Fin k → Fin T) ≃ Fin T × ({i : Fin k // i ≠ t} → Fin T)
  let e : (Fin k → Fin T) ≃ Fin T × ({i : Fin k // i ≠ t} → Fin T) :=
    { toFun := fun ω => (ω t, fun i => ω i.1)
      invFun := fun p i => if h : i = t then p.1 else p.2 ⟨i, h⟩
      left_inv := fun ω => by funext i; by_cases h : i = t <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i i; simp [i.2] }
  rw [Fintype.sum_equiv e (fun ω => f (ω t)) (fun p => f p.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, Nat.cast_pow]

/-- Splitting a sum over `Fin k → Fin T` at two distinct coordinates `t1 ≠ t2`. -/
lemma sum_pi_two_coords {t1 t2 : Fin k} (hne : t1 ≠ t2) (f1 f2 : Fin T → ℝ) :
    (∑ ω : Fin k → Fin T, f1 (ω t1) * f2 (ω t2)) =
      (T ^ (k - 2) : ℝ) * (∑ x : Fin T, f1 x) * (∑ y : Fin T, f2 y) := by
  classical
  have hk2 : 2 ≤ k := by
    have h1 := t1.2; have h2 := t2.2
    have : t1.1 ≠ t2.1 := fun h => hne (Fin.ext h)
    omega
  let e : (Fin k → Fin T) ≃ (Fin T × Fin T) × ({i : Fin k // i ≠ t1 ∧ i ≠ t2} → Fin T) :=
    { toFun := fun ω => ((ω t1, ω t2), fun i => ω i.1)
      invFun := fun p i =>
        if h1 : i = t1 then p.1.1
        else if h2 : i = t2 then p.1.2
        else p.2 ⟨i, h1, h2⟩
      left_inv := fun ω => by
        funext i
        by_cases h1 : i = t1
        · simp [h1]
        · by_cases h2 : i = t2 <;> simp [h1, h2, hne.symm]
      right_inv := fun p => by
        ext
        · simp
        · simp [hne.symm]
        · rename_i i; simp [i.2.1, i.2.2] }
  rw [Fintype.sum_equiv e (fun ω => f1 (ω t1) * f2 (ω t2)) (fun p => f1 p.1.1 * f2 p.1.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hprod : ∑ x : Fin T, ∑ y : Fin T, f1 x * f2 y = (∑ x : Fin T, f1 x) * (∑ y : Fin T, f2 y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hprod]
  have hcard : Fintype.card ({i : Fin k // i ≠ t1 ∧ i ≠ t2} → Fin T) = T ^ (k - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hsub : (Finset.univ.filter (fun i : Fin k => i ≠ t1 ∧ i ≠ t2)) = Finset.univ \ {t1, t2} := by
      ext i; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hne]
  rw [hcard, Nat.cast_pow]
  ring

/-- Binomial variance bound: for `A ⊆ Fin T`, `Z(ω) = #{t | ω t ∈ A}` has variance `≤ μ = k |A| / T`. -/
lemma sum_sq_sub_mean_le (k T : ℕ) (hT : 1 ≤ T) (A : Finset (Fin T)) :
    let μ : ℝ := (k : ℝ) * (A.card : ℝ) / (T : ℝ)
    let Z : (Fin k → Fin T) → ℝ := fun ω => ∑ t : Fin k, if ω t ∈ A then (1 : ℝ) else 0
    (∑ ω : Fin k → Fin T, (Z ω - μ) ^ 2) ≤ ((T ^ k : ℕ) : ℝ) * μ := by
  classical
  intro μ Z
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  let pA : ℝ := (A.card : ℝ) / (T : ℝ)
  let g : Fin T → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - pA
  have hg_sum : ∑ x : Fin T, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, pA]
    field_simp [hT_pos.ne']
    ring
  have hg_sq_sum : ∑ x : Fin T, (g x) ^ 2 ≤ (A.card : ℝ) := by
    have h1 : ∑ x : Fin T, (g x) ^ 2 = (A.card : ℝ) * (1 - pA) := by
      have hexp : ∀ x : Fin T, (g x) ^ 2 = (if x ∈ A then (1 : ℝ) else 0) - 2 * pA * (if x ∈ A then 1 else 0) + pA ^ 2 := by
        intro x
        by_cases hx : x ∈ A
        · simp [g, hx]; ring
        · simp [g, hx]
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin, pA]
      field_simp [hT_pos.ne']
      ring
    rw [h1]
    have hpA_nn : 0 ≤ pA := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  have hZ_sub : ∀ ω : Fin k → Fin T, Z ω - μ = ∑ t : Fin k, g (ω t) := by
    intro ω
    simp only [Z, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μ, pA]
    ring
  simp_rw [hZ_sub, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t1 : Fin k,
      (∑ ω : Fin k → Fin T, ∑ t2 : Fin k, g (ω t1) * g (ω t2)) ≤ (T ^ (k - 1) : ℝ) * (A.card : ℝ) := by
    intro t1
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t1]
    · have h1 := sum_pi_single_coord t1 (fun x => g x * g x)
      rw [h1]
      have hsq : ∑ x : Fin T, g x * g x ≤ (A.card : ℝ) := by simpa [sq] using hg_sq_sum
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    · intro t2 _ hne
      rw [sum_pi_two_coords hne.symm g g, hg_sum, mul_zero]
    · intro h; exact absurd (Finset.mem_univ t1) h
  calc ∑ t1 : Fin k, ∑ ω : Fin k → Fin T, ∑ t2 : Fin k, g (ω t1) * g (ω t2)
      ≤ ∑ _t1 : Fin k, ((T ^ (k - 1) : ℝ) * (A.card : ℝ)) := Finset.sum_le_sum fun t1 _ => hterm t1
    _ = (k : ℝ) * ((T ^ (k - 1) : ℝ) * (A.card : ℝ)) := by simp
    _ = ((T ^ k : ℕ) : ℝ) * μ := by
        cases k with
        | zero => simp [μ]
        | succ k' =>
          simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_mul, Nat.cast_pow, μ]
          field_simp [hT_pos.ne']

/-- Exact sum of ordered collisions `Z_b(ω) * (Z_b(ω) - 1)` over `Ω = Fin k → Fin T`. -/
lemma sum_collisions_eq (k T : ℕ) (hT : 1 ≤ T) (Ab : Finset (Fin T)) :
    let Zb : (Fin k → Fin T) → ℕ := fun ω => (Finset.univ.filter (fun t : Fin k => ω t ∈ Ab)).card
    (∑ ω : Fin k → Fin T, ((Zb ω * (Zb ω - 1) : ℕ) : ℝ)) =
      ((T ^ k : ℕ) : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((Ab.card : ℝ) / (T : ℝ)) ^ 2 := by
  classical
  intro Zb
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  -- Rewrite Zb(ω) * (Zb(ω) - 1) as ∑ t1, ∑ t2 ≠ t1, 1_{ω t1 ∈ Ab} * 1_{ω t2 ∈ Ab}
  let ind : Fin T → ℝ := fun x => if x ∈ Ab then 1 else 0
  have hind_sum : ∑ x : Fin T, ind x = (Ab.card : ℝ) := by
    simp [ind]
  have hpair : ∀ ω : Fin k → Fin T,
      ((Zb ω * (Zb ω - 1) : ℕ) : ℝ) =
        ∑ t1 : Fin k, ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2) := by
    intro ω
    let S := Finset.univ.filter (fun t : Fin k => ω t ∈ Ab)
    have h1 : ∑ t1 : Fin k, ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2) =
        ((S.offDiag).card : ℝ) := by
      have hcard_off : (S.offDiag).card = ∑ t1 ∈ S, (S.erase t1).card := by
        rw [Finset.offDiag_card]
        have hsum : ∑ t1 ∈ S, (S.erase t1).card = ∑ _t1 ∈ S, (S.card - 1) :=
          Finset.sum_congr rfl fun t1 ht1 => Finset.card_erase_of_mem ht1
        rw [hsum, Finset.sum_const, smul_eq_mul, mul_tsub, mul_one]
      rw [hcard_off, Nat.cast_sum]
      have hrewrite : ∀ t1 : Fin k,
          ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2) =
            if t1 ∈ S then ((S.erase t1).card : ℝ) else 0 := by
        intro t1
        by_cases h1 : t1 ∈ S
        · have h1' : ω t1 ∈ Ab := (Finset.mem_filter.mp h1).2
          simp only [if_pos h1, ind, if_pos h1', one_mul]
          have hfilt : (Finset.univ.erase t1).filter (fun t2 => ω t2 ∈ Ab) = S.erase t1 := by
            ext t2; simp [S, and_comm]
          rw [Finset.sum_boole, hfilt]
        · have h1' : ω t1 ∉ Ab := fun hm => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ t1, hm⟩)
          simp [if_neg h1, ind, h1']
      simp_rw [hrewrite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Finset.offDiag_card]
    have hle : Zb ω ≤ Zb ω * Zb ω := Nat.le_mul_self _
    have hmul_sub : Zb ω * (Zb ω - 1) = Zb ω * Zb ω - Zb ω := Nat.mul_sub_one _ _
    rw [hmul_sub]
  simp_rw [hpair]
  rw [Finset.sum_comm]
  have hinner : ∀ t1 : Fin k,
      (∑ ω : Fin k → Fin T, ∑ t2 ∈ Finset.univ.erase t1, ind (ω t1) * ind (ω t2)) =
        ((k - 1 : ℕ) : ℝ) * ((T ^ (k - 2) : ℝ) * (Ab.card : ℝ) * (Ab.card : ℝ)) := by
    intro t1
    rw [Finset.sum_comm]
    have hconst : ∀ t2 ∈ Finset.univ.erase t1,
        (∑ ω : Fin k → Fin T, ind (ω t1) * ind (ω t2)) =
          (T ^ (k - 2) : ℝ) * (Ab.card : ℝ) * (Ab.card : ℝ) := by
      intro t2 ht2
      have hne : t1 ≠ t2 := (Finset.ne_of_mem_erase ht2).symm
      rw [sum_pi_two_coords hne ind ind, hind_sum]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t1),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases k with _ | _ | k'
  · simp
  · simp
  · have hsub2 : k' + 1 + 1 - 2 = k' := by omega
    have hsub1 : k' + 1 + 1 - 1 = k' + 1 := by omega
    rw [hsub2, hsub1]
    simp only [Nat.cast_pow]
    have hpow : (T : ℝ) ^ (k' + 1 + 1) = (T : ℝ) ^ k' * (T : ℝ) ^ 2 := by rw [pow_succ, pow_succ]; ring
    rw [hpow]
    field_simp [hT_pos.ne']

/-- Finite averaging / pigeonhole: if the average of `f` over a nonempty finite type is `≤ c`,
then some `ω` achieves `f ω ≤ c`. -/
lemma exists_le_of_sum_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (h : (∑ ω : α, f ω) ≤ (Fintype.card α : ℝ) * c) : ∃ ω : α, f ω ≤ c := by
  by_contra hall
  push Not at hall
  have hlt : (∑ _ω : α, c) < ∑ ω : α, f ω :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => hall ω)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith

end PiSums

end SparseRulers.FiniteProb
