import SparseRulers.Weights
import SparseRulers.HyperplaneCover
import SparseRulers.FiniteProb
import SparseRulers.CarryFolding
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Section 2: Lifted Erdős–Turán Parabola, LP-Weighted Sampling, and Hyperplane Labeling

Formalizes the optimal `(R = 7/2, a = 5/4, M = 120)` construction:
- Baseline `B ⊆ [n] × ZMod p` (`n = 420 * m`, parabola on `[150 * m, 420 * m)`, full fiber at `0`).
- Exact ticket-count inequality `120 * (H_D + 8 * R_max) ≥ 1200296 * p * ell` from `Weights.lp_bound`.
- Finite-sum Chebyshev + Markov averaging over `Ω := Fin k → Fin T` yielding a realization
  whose omitted target fraction is `≤ 10 ^ (-20)`.
- Application of Lemma 2 (`simultaneous_hyperplane_cover`) to enlarge the label group to
  `G = ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)` with `σ ≤ 1.70875` and `δ ≤ 10 ^ (-20)`.
-/

noncomputable section

open scoped BigOperators
open SparseRulers.Weights SparseRulers.HyperplaneCover SparseRulers.FiniteProb SparseRulers.CarryFolding

namespace SparseRulers.ParabolaSampling

section Construction

open Classical

/-- Parameters for primes `q ≥ 10^40`, `p ≥ 10^40 * q^2`. -/
def sParam (p : ℕ) : ℕ := p / (M * scale) + 1
def mParam (p : ℕ) : ℕ := scale * sParam p
def nParam (p : ℕ) : ℕ := N * mParam p
def ellParam (q : ℕ) : ℕ := q ^ 2
def kParam (q p : ℕ) : ℕ := kTot * sParam p * q

/-- Baseline mark set `B = ({0} × ZMod p) ∪ {(j, j^2 mod p) : 150*m ≤ j < 420*m}`. -/
def baseline (p : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  ({0} ×ˢ (Finset.univ : Finset (ZMod p))) ∪
    ((Finset.Ico (idxA * mParam p) (nParam p)).image fun j => (j, ((j : ZMod p) ^ 2)))

/-- Height-dependent ticket weight `t_j`. -/
def tWeight (q p j : ℕ) : ℕ :=
  ellParam q * w (j / mParam p) + extraCoeff * mParam p * (if j < ellParam q then 1 else 0)

/-- Maximum tickets at a single position. -/
def rMax (q p : ℕ) : ℕ :=
  wMax * ellParam q + extraCoeff * mParam p

/-- Total tickets `T = kTot * m * p * ell`. -/
def totalTickets (q p : ℕ) : ℕ :=
  kTot * mParam p * p * ellParam q

/-- Interior targets `(d, a)`: `d + ell ≤ n` and `¬ (p ∣ d)` (which implies `1 ≤ d`). -/
def isInterior (q p d : ℕ) : Prop :=
  d + ellParam q ≤ nParam p ∧ ¬ (p ∣ d)

lemma mParam_bounds (p : ℕ) : p ≤ M * mParam p ∧ M * mParam p ≤ p + M * scale := by
  unfold mParam sParam
  have hpos : 0 < M * scale := by decide
  have h1 : p < (p / (M * scale) + 1) * (M * scale) := by
    have := Nat.lt_div_mul_add (a := p) (b := M * scale) hpos
    linarith
  have h2 : (p / (M * scale)) * (M * scale) ≤ p := Nat.div_mul_le_self p (M * scale)
  have hmul : M * (scale * (p / (M * scale) + 1)) = (p / (M * scale) + 1) * (M * scale) := by ring
  rw [hmul]
  constructor
  · omega
  · have : (p / (M * scale) + 1) * (M * scale) = (p / (M * scale)) * (M * scale) + M * scale := by ring
    omega

lemma baseline_card_le (p : ℕ) [NeZero p] :
    (baseline p).card ≤ p + (N - idxA) * mParam p := by
  classical
  unfold baseline nParam
  calc (baseline p).card
      ≤ ({0} ×ˢ (Finset.univ : Finset (ZMod p))).card +
        ((Finset.Ico (idxA * mParam p) (N * mParam p)).image _).card := Finset.card_union_le _ _
    _ ≤ p + (Finset.Ico (idxA * mParam p) (N * mParam p)).card := by
        have h1 : ({0} ×ˢ (Finset.univ : Finset (ZMod p))).card = p := by
          simp [ZMod.card]
        rw [h1]
        exact Nat.add_le_add_left Finset.card_image_le p
    _ = p + (N - idxA) * mParam p := by
        rw [Nat.card_Ico, Nat.mul_sub_right_distrib]

/-- Every interior target `(d, a)` is represented in `B - B`. -/
lemma interior_in_baseline_diff (q p : ℕ) [Fact p.Prime] (hq1 : 1 ≤ q) (hp3 : 3 ≤ p)
    (d : ℕ) (a : ZMod p) (hd : isInterior q p d) :
    ∃ b1 ∈ baseline p, ∃ b2 ∈ baseline p, b2.1 + d = b1.1 ∧ b1.2 - b2.2 = a := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hell_pos : 1 ≤ ellParam q := by unfold ellParam; nlinarith
  have hd_lt_n : d < nParam p := by have := hd.1; omega
  by_cases hge : idxA * mParam p ≤ d
  · -- Use parabola mark at d and zero-fiber mark at (0, d^2 - a)
    refine ⟨(d, (d : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hge, hd_lt_n⟩)),
      (0, (d : ZMod p) ^ 2 - a),
      Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_univ _⟩),
      by omega, by ring⟩
  · -- d < 150 * m: lower indices [150*m, 150*m + p) ⊆ [150*m, 420*m - d) form a complete residue system!
    have hd_lt_a : d < idxA * mParam p := Nat.lt_of_not_ge hge
    have hp_le : p ≤ M * mParam p := (mParam_bounds p).1
    have h2d_ne : (2 * (d : ZMod p)) ≠ 0 := by
      intro h0
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega
      have hd0 : (d : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_left h2_ne
      exact hd.2 ((ZMod.natCast_eq_zero_iff d p).mp hd0)
    let j0 : ZMod p := (a - (d : ZMod p) ^ 2) / (2 * (d : ZMod p))
    -- Pick unique j ∈ [idxA * m, idxA * m + p) with (j : ZMod p) = j0
    let shift : ZMod p := j0 - ((idxA * mParam p : ℕ) : ZMod p)
    let j : ℕ := idxA * mParam p + shift.val
    have hj_ge : idxA * mParam p ≤ j := Nat.le_add_right _ _
    have hj_lt_bound : j + d < nParam p := by
      have hs_lt : shift.val < p := ZMod.val_lt shift
      have hN : N = idxA + idxA + M := by decide
      have hj_eq : j = idxA * mParam p + shift.val := rfl
      unfold nParam
      rw [hN, hj_eq]; nlinarith
    have hj_lt_n : j < nParam p := by omega
    have hj_mod : (j : ZMod p) = j0 := by
      simp only [j, Nat.cast_add, ZMod.natCast_zmod_val, shift]
      ring
    refine ⟨(j + d, ((j + d : ℕ) : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hj_lt_bound⟩)),
      (j, (j : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hj_ge, hj_lt_n⟩)),
      rfl, ?_⟩
    rw [Nat.cast_add]
    have hdiff : ((j : ZMod p) + (d : ZMod p)) ^ 2 - (j : ZMod p) ^ 2 =
        (2 * (d : ZMod p)) * (j : ZMod p) + (d : ZMod p) ^ 2 := by ring
    rw [hdiff, hj_mod]
    simp only [j0]
    rw [mul_div_cancel₀ _ h2d_ne]
    ring

/-- Exact total ticket count `∑_{y ∈ [n] × ZMod p} tWeight q p y.1 = totalTickets q p`. -/
lemma sum_tWeight_eq (q p : ℕ) [NeZero p] (hell : ellParam q ≤ nParam p) :
    (Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))).sum (fun y => tWeight q p y.1) =
      totalTickets q p := by
  classical
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [← Finset.mul_sum]
  -- Split tWeight into the two sums over Finset.range (nParam p)
  have hsum_j : (Finset.range (nParam p)).sum (tWeight q p) = kTot * mParam p * ellParam q := by
    unfold tWeight
    rw [Finset.sum_add_distrib]
    have h1 : (Finset.range (nParam p)).sum (fun j => ellParam q * w (j / mParam p)) =
        ellParam q * (mParam p * sumW) := by
      rw [← Finset.mul_sum]
      apply congrArg (ellParam q * ·)
      -- Group Finset.range (N * m) into N bins of size m
      have hbin : (Finset.range (N * mParam p)).sum (fun j => w (j / mParam p)) =
          (Finset.range N).sum (fun i => mParam p * w i) := by
        let e : Fin N × Fin (mParam p) ≃ Fin (N * mParam p) := finProdFinEquiv
        have hm_pos : 0 < mParam p := by
          change 0 < scale * (p / (M * scale) + 1)
          unfold scale
          positivity
        rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        rw [← Fintype.sum_equiv e (fun ij => w ((e ij).1 / mParam p)) (fun x => w (x.1 / mParam p)) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst : ∀ r : Fin (mParam p), w ((e (i, r)).1 / mParam p) = w i.1 := by
          intro r
          have hval : (e (i, r)).1 = mParam p * i.1 + r.1 := by
            simp [e, finProdFinEquiv, mul_comm, add_comm]
          rw [hval, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt r.2, add_zero]
        simp [hconst]
      unfold nParam
      rw [hbin, ← Finset.mul_sum, sum_w_eq]
    have h2 : (Finset.range (nParam p)).sum (fun j => extraCoeff * mParam p * (if j < ellParam q then 1 else 0)) =
        extraCoeff * mParam p * ellParam q := by
      rw [← Finset.mul_sum]
      have hfilt : (Finset.range (nParam p)).sum (fun j => if j < ellParam q then 1 else 0) = ellParam q := by
        rw [← Finset.sum_filter]
        have hf : (Finset.range (nParam p)).filter (fun j => j < ellParam q) = Finset.range (ellParam q) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]; simp
      rw [hfilt]
    rw [h1, h2]
    have hk : sumW + extraCoeff = kTot := by decide
    have : ellParam q * (mParam p * sumW) + extraCoeff * mParam p * ellParam q =
        (sumW + extraCoeff) * mParam p * ellParam q := by ring
    rw [this, hk]
  rw [hsum_j]
  unfold totalTickets
  ring

/-- Helper: at most `5` natural numbers `j < nParam p` can lie in a fixed residue class mod `p`
(since `nParam p = 420 * m ≤ 4 * p` for `p ≥ 10^10`). -/
lemma card_residue_lt_n_le_five (p : ℕ) (hp : 10 ^ 10 ≤ p) (r0 : ZMod p) :
    ((Finset.range (nParam p)).filter (fun j : ℕ => (j : ZMod p) = r0)).card ≤ 5 := by
  classical
  haveI : NeZero p := ⟨by omega⟩
  have hn_lt : nParam p < 5 * p := by
    have h2 := (mParam_bounds p).2
    unfold nParam N M scale at *
    omega
  have hsub : (Finset.range (nParam p)).filter (fun j : ℕ => (j : ZMod p) = r0) ⊆
      (Finset.range 5).image (fun q0 : ℕ => q0 * p + r0.val) := by
    intro j hj
    have hj_lt : j < nParam p := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_mod : (j : ZMod p) = r0 := (Finset.mem_filter.mp hj).2
    have hrem : j % p = r0.val := by
      have := congrArg ZMod.val hj_mod
      rwa [ZMod.val_natCast] at this
    have hq_lt : j / p < 5 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      omega
    refine Finset.mem_image.mpr ⟨j / p, Finset.mem_range.mpr hq_lt, ?_⟩
    rw [← hrem, Nat.div_add_mod' j p]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- Exact bin-shift sum identity for Section 2.1:
For `d = i * m + r` (`0 ≤ r < m`), shifting bins `[0, N)` by `+d` and `-d` yields
`(m - r) * S 0 i + r * S 1 i`. -/
lemma bin_shift_sum (p d : ℕ) (_hd : d < nParam p) :
    (Finset.range (nParam p)).sum (fun j =>
      w (j / mParam p) * ((if idxA * mParam p ≤ j + d ∧ j + d < nParam p then 1 else 0) +
                   (if idxA * mParam p + d ≤ j then 1 else 0))) =
      (mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p) := by
  set m := mParam p
  set i := d / m
  set r := d % m
  have hm_pos : 0 < m := by
    change 0 < scale * (p / (M * scale) + 1)
    unfold scale
    positivity
  have hr_lt : r < m := Nat.mod_lt d hm_pos
  have hd_eq : d = i * m + r := (Nat.div_add_mod' d m).symm
  -- Rewrite sum over Finset.range (N * m) as double sum over u < N and t < m (j = u * m + t)
  have hdouble : ∀ f : ℕ → ℕ,
      (Finset.range (nParam p)).sum f =
        (Finset.range N).sum (fun u => (Finset.range m).sum (fun t => f (u * m + t))) := by
    intro f
    unfold nParam
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rw [← Fintype.sum_equiv finProdFinEquiv (fun ut => f (finProdFinEquiv ut).1) (fun x => f x.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    simp [finProdFinEquiv, m]; ring
  rw [hdouble]
  -- Simplify each inner sum over t ∈ Finset.range m
  have hinner : ∀ u ∈ Finset.range N,
      (Finset.range m).sum (fun t =>
        w ((u * m + t) / m) *
          ((if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) +
           (if idxA * m + d ≤ u * m + t then 1 else 0))) =
      w u * ((m - r) * (bIndicator ((u : ℤ) + (i : ℤ) + 0) + bIndicator ((u : ℤ) - (i : ℤ) - 0)) +
             r * (bIndicator ((u : ℤ) + (i : ℤ) + 1) + bIndicator ((u : ℤ) - (i : ℤ) - 1))) := by
    intro u hu
    have hdiv : ∀ t ∈ Finset.range m, w ((u * m + t) / m) = w u := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [mul_comm u m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt ht', add_zero]
    have h1 : (Finset.range m).sum (fun t =>
        w ((u * m + t) / m) *
          ((if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) +
           (if idxA * m + d ≤ u * m + t then 1 else 0))) =
        w u * ((Finset.range m).sum (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) +
               (Finset.range m).sum (fun t => if idxA * m + d ≤ u * m + t then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hdiv t ht]
    rw [h1]
    apply congrArg (w u * ·)
    -- Split first sum at t < m - r vs t ≥ m - r
    have hup : (Finset.range m).sum (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
        (m - r) * bIndicator ((u : ℤ) + (i : ℤ) + 0) + r * bIndicator ((u : ℤ) + (i : ℤ) + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun t => t < m - r)]
      have hA : ((Finset.range m).filter (fun t => t < m - r)).sum
          (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
          (m - r) * bIndicator ((u : ℤ) + (i : ℤ) + 0) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => t < m - r),
            (if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
              bIndicator ((u : ℤ) + (i : ℤ) + 0) := by
          intro t ht
          have ht1 : t < m - r := (Finset.mem_filter.mp ht).2
          have hsum_eq : u * m + t + d = (u + i) * m + (t + r) := by rw [hd_eq]; ring
          have htr : t + r < m := by omega
          unfold bIndicator nParam
          have hlo : (idxA * m ≤ (u + i) * m + (t + r)) ↔ (idxA ≤ u + i) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          have hhi : ((u + i) * m + (t + r) < N * m) ↔ (u + i < N) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          rw [hsum_eq]
          by_cases hcond : idxA ≤ u + i ∧ u + i < N
          · rw [if_pos ⟨hlo.mpr hcond.1, hhi.mpr hcond.2⟩, if_pos ⟨by omega, by omega⟩]
          · rw [if_neg (fun h => hcond ⟨hlo.mp h.1, hhi.mp h.2⟩), if_neg (fun h => hcond ⟨by omega, by omega⟩)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hfilt : (Finset.range m).filter (fun t => t < m - r) = Finset.range (m - r) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
      have hB : ((Finset.range m).filter (fun t => ¬ t < m - r)).sum
          (fun t => if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
          r * bIndicator ((u : ℤ) + (i : ℤ) + 1) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => ¬ t < m - r),
            (if idxA * m ≤ u * m + t + d ∧ u * m + t + d < nParam p then 1 else 0) =
              bIndicator ((u : ℤ) + (i : ℤ) + 1) := by
          intro t ht
          have ht0 : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have ht1 : m - r ≤ t := Nat.le_of_not_lt (Finset.mem_filter.mp ht).2
          have hsum_eq : u * m + t + d = (u + i + 1) * m + (t + r - m) := by
            rw [hd_eq]; zify [show m ≤ t + r by omega]; ring
          have htr : t + r - m < m := by omega
          unfold bIndicator nParam
          have hlo : (idxA * m ≤ (u + i + 1) * m + (t + r - m)) ↔ (idxA ≤ u + i + 1) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          have hhi : ((u + i + 1) * m + (t + r - m) < N * m) ↔ (u + i + 1 < N) := by
            constructor <;> intro h <;> nlinarith only [hm_pos, htr, h]
          rw [hsum_eq]
          by_cases hcond : idxA ≤ u + i + 1 ∧ u + i + 1 < N
          · rw [if_pos ⟨hlo.mpr hcond.1, hhi.mpr hcond.2⟩, if_pos ⟨by omega, by omega⟩]
          · rw [if_neg (fun h => hcond ⟨hlo.mp h.1, hhi.mp h.2⟩), if_neg (fun h => hcond ⟨by omega, by omega⟩)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hcard : ((Finset.range m).filter (fun t => ¬ t < m - r)).card = r := by
          have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range m) (p := fun t => t < m - r)
          have hfilt : (Finset.range m).filter (fun t => t < m - r) = Finset.range (m - r) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.card_range, Finset.card_range] at hsum
          omega
        rw [hcard]
      rw [hA, hB]
    -- Split second sum at t ≥ r vs t < r
    have hdn : (Finset.range m).sum (fun t => if idxA * m + d ≤ u * m + t then 1 else 0) =
        (m - r) * bIndicator ((u : ℤ) - (i : ℤ) - 0) + r * bIndicator ((u : ℤ) - (i : ℤ) - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun t => r ≤ t)]
      have hA : ((Finset.range m).filter (fun t => r ≤ t)).sum
          (fun t => if idxA * m + d ≤ u * m + t then 1 else 0) =
          (m - r) * bIndicator ((u : ℤ) - (i : ℤ) - 0) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => r ≤ t),
            (if idxA * m + d ≤ u * m + t then 1 else 0) = bIndicator ((u : ℤ) - (i : ℤ) - 0) := by
          intro t ht
          have ht0 : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have ht1 : r ≤ t := (Finset.mem_filter.mp ht).2
          have hu_lt : u < N := Finset.mem_range.mp hu
          unfold bIndicator
          have hiff : (idxA * m + d ≤ u * m + t) ↔ ((idxA : ℤ) ≤ (u : ℤ) - (i : ℤ) - 0 ∧ (u : ℤ) - (i : ℤ) - 0 < (N : ℤ)) := by
            rw [hd_eq]
            constructor
            · intro h
              have hle : idxA + i ≤ u := by nlinarith only [hm_pos, ht0, ht1, h]
              have hu_z : (u : ℤ) < (N : ℤ) := by exact_mod_cast hu_lt
              have hi_nn : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
              exact ⟨by omega, by linarith⟩
            · intro ⟨h1, _⟩
              have h1' : idxA + i ≤ u := by omega
              nlinarith only [hm_pos, ht1, h1']
          by_cases hc : idxA * m + d ≤ u * m + t
          · rw [if_pos hc, if_pos (hiff.mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hcard : ((Finset.range m).filter (fun t => r ≤ t)).card = m - r := by
          have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range m) (p := fun t => t < r)
          have hfilt1 : (Finset.range m).filter (fun t => t < r) = Finset.range r := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hfilt2 : (Finset.range m).filter (fun t => ¬ t < r) = (Finset.range m).filter (fun t => r ≤ t) := by
            ext t; simp only [Finset.mem_filter, not_lt]
          rw [hfilt1, hfilt2, Finset.card_range, Finset.card_range] at hsum
          omega
        rw [hcard]
      have hB : ((Finset.range m).filter (fun t => ¬ r ≤ t)).sum
          (fun t => if idxA * m + d ≤ u * m + t then 1 else 0) =
          r * bIndicator ((u : ℤ) - (i : ℤ) - 1) := by
        have hconst : ∀ t ∈ (Finset.range m).filter (fun t => ¬ r ≤ t),
            (if idxA * m + d ≤ u * m + t then 1 else 0) = bIndicator ((u : ℤ) - (i : ℤ) - 1) := by
          intro t ht
          have ht1 : t < r := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2
          have hu_lt : u < N := Finset.mem_range.mp hu
          unfold bIndicator
          have hiff : (idxA * m + d ≤ u * m + t) ↔ ((idxA : ℤ) ≤ (u : ℤ) - (i : ℤ) - 1 ∧ (u : ℤ) - (i : ℤ) - 1 < (N : ℤ)) := by
            rw [hd_eq]
            constructor
            · intro h
              have hle : idxA + i + 1 ≤ u := by nlinarith only [hm_pos, ht1, hr_lt, h]
              have hu_z : (u : ℤ) < (N : ℤ) := by exact_mod_cast hu_lt
              have hi_nn : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
              exact ⟨by omega, by linarith⟩
            · intro ⟨h1, _⟩
              have h1' : idxA + i + 1 ≤ u := by omega
              nlinarith only [hm_pos, ht1, hr_lt, h1']
          by_cases hc : idxA * m + d ≤ u * m + t
          · rw [if_pos hc, if_pos (hiff.mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hfilt : (Finset.range m).filter (fun t => ¬ r ≤ t) = Finset.range r := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, not_le]
          exact ⟨fun h => h.2, fun h => ⟨lt_trans h hr_lt, h⟩⟩
        rw [hfilt, Finset.card_range]
      rw [hA, hB]
    rw [hup, hdn]; ring
  rw [Finset.sum_congr rfl hinner]
  unfold S
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Nat.cast_zero, Nat.cast_one]
  ring

/-- Eligible partner positions `y ∈ [n] × ZMod p` for target `D = (d, a)`. -/
def eligiblePos (p d : ℕ) [NeZero p] (a : ZMod p) : Finset (ℕ × ZMod p) :=
  (Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))).filter fun y =>
    ∃ b ∈ baseline p, (y.1 + d = b.1 ∧ b.2 - y.2 = a) ∨ (b.1 + d = y.1 ∧ y.2 - b.2 = a)

private abbrev E0Set (p d : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  ({d} : Finset ℕ) ×ˢ (Finset.univ : Finset (ZMod p))

private abbrev JupSet (p d : ℕ) : Finset ℕ :=
  (Finset.range (nParam p)).filter (fun j => idxA * mParam p ≤ j + d ∧ j + d < nParam p)

private abbrev JdnSet (p d : ℕ) : Finset ℕ :=
  (Finset.range (nParam p)).filter (fun j => idxA * mParam p + d ≤ j)

private abbrev EupSet (p d : ℕ) [NeZero p] (a : ZMod p) : Finset (ℕ × ZMod p) :=
  (JupSet p d).image (fun j => (j, ((j + d : ℕ) : ZMod p) ^ 2 - a))

private abbrev EdnSet (p d : ℕ) [NeZero p] (a : ZMod p) : Finset (ℕ × ZMod p) :=
  (JdnSet p d).image (fun j => (j, ((j - d : ℕ) : ZMod p) ^ 2 + a))

set_option diagnostics true in
private lemma eligiblePos_subsets (q p : ℕ) [Fact p.Prime]
    (d : ℕ) (a : ZMod p) (hd_lt_n : d < nParam p) :
    E0Set p d ⊆ eligiblePos p d a ∧
    EupSet p d a ⊆ eligiblePos p d a ∧
    EdnSet p d a ⊆ eligiblePos p d a ∧
    (∀ y ∈ Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p)), tWeight q p y.1 ≤ rMax q p) := by
  have hm_pos : 0 < mParam p := by
    change 0 < scale * (p / (M * scale) + 1)
    unfold scale
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨j, z⟩ hmem
    have hj : j = d := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
    subst hj
    unfold eligiblePos
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd_lt_n, Finset.mem_univ z⟩,
      (0, z - a), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_univ _⟩),
      Or.inr ⟨by omega, by ring⟩⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hj1 := Finset.mem_filter.mp hj
    unfold eligiblePos
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj1.1, Finset.mem_univ _⟩,
      (j + d, ((j + d : ℕ) : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr hj1.2)),
      Or.inl ⟨rfl, by ring⟩⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hj1 := Finset.mem_filter.mp hj
    have hj_lt : j < nParam p := Finset.mem_range.mp hj1.1
    unfold eligiblePos
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj1.1, Finset.mem_univ _⟩,
      (j - d, ((j - d : ℕ) : ZMod p) ^ 2),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)),
      Or.inr ⟨by omega, by ring⟩⟩
  · intro y hy
    have hy1 : y.1 < nParam p := Finset.mem_range.mp (Finset.mem_product.mp hy).1
    have hdiv : y.1 / mParam p < N := by
      rw [Nat.div_lt_iff_lt_mul hm_pos]
      simpa [nParam, mul_comm] using hy1
    have hw := w_le_max (y.1 / mParam p) hdiv
    unfold tWeight rMax
    have hif : (if y.1 < ellParam q then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : ellParam q * w (y.1 / mParam p) ≤ wMax * ellParam q := by
      rw [mul_comm (ellParam q)]; exact Nat.mul_le_mul_right _ hw
    have h2 : extraCoeff * mParam p * (if y.1 < ellParam q then 1 else 0) ≤ extraCoeff * mParam p := by
      calc extraCoeff * mParam p * (if y.1 < ellParam q then 1 else 0)
          ≤ extraCoeff * mParam p * 1 := Nat.mul_le_mul_left _ hif
        _ = extraCoeff * mParam p := mul_one _
    omega

private lemma eligiblePos_overlaps (p : ℕ) [Fact p.Prime]
    (hp10 : 10 ^ 10 ≤ p) (d : ℕ) (a : ZMod p) (hd_ndvd : ¬ (p ∣ d)) :
    (E0Set p d ∩ EupSet p d a).card ≤ 1 ∧
    (E0Set p d ∩ EdnSet p d a).card ≤ 1 ∧
    (EupSet p d a ∩ EdnSet p d a).card ≤ 5 := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.card_le_one.mpr fun y1 hy1 y2 hy2 => ?_
    have h1a : y1.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy1).1).1
    have h2a : y2.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy2).1).1
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy1).2
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy2).2
    dsimp only at h1a h2a; subst h1a; subst h2a; rfl
  · refine Finset.card_le_one.mpr fun y1 hy1 y2 hy2 => ?_
    have h1a : y1.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy1).1).1
    have h2a : y2.1 = d := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hy2).1).1
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy1).2
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy2).2
    dsimp only at h1a h2a; subst h1a; subst h2a; rfl
  · have h4d_ne : (4 * (d : ZMod p)) ≠ 0 := by
      intro h0
      have h4_ne : (4 : ZMod p) ≠ 0 := by
        intro h4
        have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
        have := Nat.le_of_dvd (by decide) hdvd; omega
      have hd0 := (mul_eq_zero.mp h0).resolve_left h4_ne
      exact hd_ndvd ((ZMod.natCast_eq_zero_iff d p).mp hd0)
    let r0 : ZMod p := (2 * a) / (4 * (d : ZMod p))
    have hinj : Set.InjOn Prod.fst ((EupSet p d a ∩ EdnSet p d a : Finset (ℕ × ZMod p)) : Set (ℕ × ZMod p)) := by
      intro y1 hy1 y2 hy2 hfst
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy1).1
      obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy2).1
      dsimp only at hfst; subst hfst; rfl
    have hmaps : (EupSet p d a ∩ EdnSet p d a).image Prod.fst ⊆
        (Finset.range (nParam p)).filter (fun j => (j : ZMod p) = r0) := by
      intro j hj
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨j1, hj1, hEq1⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
      obtain ⟨j2, hj2, hEq2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      have hj12 : j1 = j2 := (congrArg Prod.fst hEq1).trans (congrArg Prod.fst hEq2).symm
      subst hj12
      have hy1 : y.1 = j1 := (congrArg Prod.fst hEq1).symm
      rw [hy1]
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj1).1, ?_⟩
      have hz := (congrArg Prod.snd hEq1).trans (congrArg Prod.snd hEq2).symm
      have hj_ge_d : d ≤ j1 := by
        have := (Finset.mem_filter.mp hj2).2; omega
      have hcast : ((j1 - d : ℕ) : ZMod p) = (j1 : ZMod p) - (d : ZMod p) := Nat.cast_sub hj_ge_d
      rw [Nat.cast_add, hcast] at hz
      have hlin : (4 * (d : ZMod p)) * (j1 : ZMod p) = 2 * a := by linear_combination hz
      simp only [r0]
      rw [← hlin, mul_div_cancel_left₀ _ h4d_ne]
    calc (EupSet p d a ∩ EdnSet p d a).card
        = ((EupSet p d a ∩ EdnSet p d a).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range (nParam p)).filter (fun j : ℕ => (j : ZMod p) = r0)).card := Finset.card_le_card hmaps
      _ ≤ 5 := card_residue_lt_n_le_five p hp10 r0

private lemma eligiblePos_IE_overlap (q p : ℕ) [Fact p.Prime]
    (hp10 : 10 ^ 10 ≤ p) (d : ℕ) (a : ZMod p) (hd_lt_n : d < nParam p) (hd_ndvd : ¬ (p ∣ d)) :
    (E0Set p d).sum (fun y => tWeight q p y.1) +
      (EupSet p d a).sum (fun y => tWeight q p y.1) +
      (EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
      (eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p := by
  obtain ⟨hE0_sub, hEup_sub, hEdn_sub, ht_le⟩ := eligiblePos_subsets q p d a hd_lt_n
  obtain ⟨hI1, hI2, hI3⟩ := eligiblePos_overlaps p hp10 d a hd_ndvd
  have hIE : (E0Set p d).sum (fun y => tWeight q p y.1) +
      (EupSet p d a).sum (fun y => tWeight q p y.1) +
      (EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
      (eligiblePos p d a).sum (fun y => tWeight q p y.1) +
        (E0Set p d ∩ EupSet p d a).sum (fun y => tWeight q p y.1) +
        (E0Set p d ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) +
        (EupSet p d a ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) := by
    have h1 := Finset.sum_union_inter (s₁ := E0Set p d) (s₂ := EupSet p d a) (f := fun y => tWeight q p y.1)
    have h2 := Finset.sum_union_inter (s₁ := E0Set p d ∪ EupSet p d a) (s₂ := EdnSet p d a) (f := fun y => tWeight q p y.1)
    have hsub_u : E0Set p d ∪ EupSet p d a ∪ EdnSet p d a ⊆ eligiblePos p d a :=
      Finset.union_subset (Finset.union_subset hE0_sub hEup_sub) hEdn_sub
    have hle_u : (E0Set p d ∪ EupSet p d a ∪ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
        (eligiblePos p d a).sum (fun y => tWeight q p y.1) :=
      Finset.sum_le_sum_of_subset hsub_u
    have hsub_i : (E0Set p d ∪ EupSet p d a) ∩ EdnSet p d a ⊆
        (E0Set p d ∩ EdnSet p d a) ∪ (EupSet p d a ∩ EdnSet p d a) := by
      intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
      rcases hx.1 with h | h
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨h, hx.2⟩
    have hle_i : ((E0Set p d ∪ EupSet p d a) ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
        (E0Set p d ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) +
        (EupSet p d a ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) := by
      have hu2 := Finset.sum_union_inter (s₁ := E0Set p d ∩ EdnSet p d a)
        (s₂ := EupSet p d a ∩ EdnSet p d a) (f := fun y => tWeight q p y.1)
      have hsub2 : ((E0Set p d ∪ EupSet p d a) ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤
          ((E0Set p d ∩ EdnSet p d a) ∪ (EupSet p d a ∩ EdnSet p d a)).sum (fun y => tWeight q p y.1) :=
        Finset.sum_le_sum_of_subset hsub_i
      omega
    omega
  have hbnd : ∀ S : Finset (ℕ × ZMod p), S ⊆ eligiblePos p d a →
      S.sum (fun y => tWeight q p y.1) ≤ S.card * rMax q p := by
    intro S hS
    calc S.sum (fun y => tWeight q p y.1)
        ≤ S.sum (fun _ => rMax q p) := Finset.sum_le_sum fun y hy =>
          ht_le y (Finset.mem_filter.mp (hS hy)).1
      _ = S.card * rMax q p := by simp
  have h1' : (E0Set p d ∩ EupSet p d a).sum (fun y => tWeight q p y.1) ≤ 1 * rMax q p :=
    (hbnd _ (Finset.inter_subset_left.trans hE0_sub)).trans (Nat.mul_le_mul_right _ hI1)
  have h2' : (E0Set p d ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤ 1 * rMax q p :=
    (hbnd _ (Finset.inter_subset_left.trans hE0_sub)).trans (Nat.mul_le_mul_right _ hI2)
  have h3' : (EupSet p d a ∩ EdnSet p d a).sum (fun y => tWeight q p y.1) ≤ 5 * rMax q p :=
    (hbnd _ (Finset.inter_subset_left.trans hEup_sub)).trans (Nat.mul_le_mul_right _ hI3)
  omega

private lemma hextra_card_ge (q p d : ℕ) (hd_le : d + ellParam q ≤ nParam p) :
    ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) ≤
      ((JupSet p d).filter (fun j => j < ellParam q)).card := by
  unfold bIndicator
  split_ifs with hb
  · rw [mul_one]
    have hi_ge : idxA ≤ d / mParam p := by omega
    have hd_ge : idxA * mParam p ≤ d :=
      le_trans (Nat.mul_le_mul_right (mParam p) hi_ge) (Nat.div_mul_le_self d (mParam p))
    have hsub : Finset.range (ellParam q) ⊆ (JupSet p d).filter (fun j => j < ellParam q) := by
      intro j hj
      have hj' : j < ellParam q := Finset.mem_range.mp hj
      have hj_lt : j < nParam p := by omega
      have h1 : idxA * mParam p ≤ j + d := by omega
      have h2 : j + d < nParam p := by omega
      have hjup : j ∈ JupSet p d := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hjup, hj'⟩
    calc ellParam q = (Finset.range (ellParam q)).card := (Finset.card_range _).symm
      _ ≤ ((JupSet p d).filter (fun j => j < ellParam q)).card := Finset.card_le_card hsub
  · simp

private lemma hparab_sum_eq (p d : ℕ) (hd_lt_n : d < nParam p) :
    (JupSet p d).sum (fun j => w (j / mParam p)) + (JdnSet p d).sum (fun j => w (j / mParam p)) =
      (mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p) := by
  refine Eq.trans ?_ (bin_shift_sum p d hd_lt_n)
  dsimp only [JupSet, JdnSet]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : idxA * mParam p ≤ j + d ∧ j + d < nParam p
  · by_cases h2 : idxA * mParam p + d ≤ j
    · simp only [if_pos h1, if_pos h2, Nat.mul_add, mul_one]
    · simp only [if_pos h1, if_neg h2, add_zero, mul_one]
  · by_cases h2 : idxA * mParam p + d ≤ j
    · simp only [if_neg h1, if_pos h2, zero_add, mul_one]
    · simp only [if_neg h1, if_neg h2, add_zero, mul_zero]

private lemma Eup_Edn_sum_lower (q p : ℕ) [NeZero p] (d : ℕ) (a : ZMod p)
    (hd_le : d + ellParam q ≤ nParam p) (hd_lt_n : d < nParam p) :
    extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) +
        ellParam q * ((mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p)) ≤
      (EupSet p d a).sum (fun y => tWeight q p y.1) +
      (EdnSet p d a).sum (fun y => tWeight q p y.1) := by
  have hinj_up : Set.InjOn (fun j : ℕ => (j, ((j + d : ℕ) : ZMod p) ^ 2 - a)) (JupSet p d : Set ℕ) :=
    fun _ _ _ _ h => congrArg Prod.fst h
  have hinj_dn : Set.InjOn (fun j : ℕ => (j, ((j - d : ℕ) : ZMod p) ^ 2 + a)) (JdnSet p d : Set ℕ) :=
    fun _ _ _ _ h => congrArg Prod.fst h
  rw [Finset.sum_image hinj_up, Finset.sum_image hinj_dn]
  dsimp only
  have hEup_eq : (JupSet p d).sum (tWeight q p) =
      ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) +
      extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card := by
    unfold tWeight
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    simp only [Nat.cast_id]
  have hEdn_ge : ellParam q * (JdnSet p d).sum (fun j => w (j / mParam p)) ≤ (JdnSet p d).sum (tWeight q p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
  have hextra_ge := hextra_card_ge q p d hd_le
  have hparab := hparab_sum_eq p d hd_lt_n
  rw [hEup_eq]
  have hmul_ex : extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) ≤
      extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card := by
    rw [mul_assoc (extraCoeff * mParam p)]
    exact Nat.mul_le_mul_left _ hextra_ge
  have hmul_p : ellParam q * ((mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p)) =
      ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) + ellParam q * (JdnSet p d).sum (fun j => w (j / mParam p)) :=
    (congrArg (ellParam q * ·) hparab.symm).trans (mul_add _ _ _)
  calc extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) +
        ellParam q * ((mParam p - d % mParam p) * S 0 (d / mParam p) + (d % mParam p) * S 1 (d / mParam p))
      = extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) +
          (ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) +
            ellParam q * (JdnSet p d).sum (fun j => w (j / mParam p))) :=
          congrArg (extraCoeff * mParam p * ellParam q * bIndicator ((d / mParam p : ℕ) : ℤ) + ·) hmul_p
    _ ≤ extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card +
          (ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) + (JdnSet p d).sum (tWeight q p)) :=
          Nat.add_le_add hmul_ex (Nat.add_le_add_left hEdn_ge _)
    _ = ellParam q * (JupSet p d).sum (fun j => w (j / mParam p)) +
          extraCoeff * mParam p * ((JupSet p d).filter (fun j => j < ellParam q)).card + (JdnSet p d).sum (tWeight q p) := by
          rw [← add_assoc, add_comm (extraCoeff * mParam p * _)]

/-- Section 2.1 Ticket Count Inequality:
`120 * (H_D + 8 * R_max) ≥ minLHS * p * ell` for every interior target `D = (d, a)`. -/
theorem H_D_lower_bound (q p : ℕ) [Fact p.Prime] (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (d : ℕ) (a : ZMod p) (hd : isInterior q p d) :
    minLHS * p * ellParam q ≤
      M * ((eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p) := by
  have hq_pos : 1 ≤ q := le_trans (Nat.one_le_pow 40 10 (by decide)) hq
  have hq2_pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have hp10 : 10 ^ 10 ≤ p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 10 ≤ 40))
      (le_trans (Nat.le_mul_of_pos_right (10 ^ 40) hq2_pos) hp)
  have hell_pos : 1 ≤ ellParam q := hq2_pos
  have hd_lt_n : d < nParam p := by have := hd.1; omega
  set m := mParam p
  have hm_pos : 0 < m := by
    change 0 < scale * (p / (M * scale) + 1)
    unfold scale
    positivity
  set i := d / m
  set r := d % m
  have hi_lt : i < N := by
    rw [Nat.div_lt_iff_lt_mul hm_pos]
    simpa [nParam, mul_comm] using hd_lt_n
  have hr_lt : r < m := Nat.mod_lt d hm_pos
  have hp_le_Mm : p ≤ M * m := (mParam_bounds p).1
  have hIE := eligiblePos_IE_overlap q p hp10 d a hd_lt_n hd.2
  have hsum_up_dn := Eup_Edn_sum_lower q p d a hd.1 hd_lt_n
  have hsum_E0 : p * ellParam q * w i ≤ (E0Set p d).sum (fun y => tWeight q p y.1) := by
    have h1 : (E0Set p d).sum (fun y => tWeight q p y.1) = p * tWeight q p d := by
      simp [E0Set, ZMod.card]
    rw [h1]
    unfold tWeight
    have : ellParam q * w i ≤ ellParam q * w (d / mParam p) + extraCoeff * mParam p * (if d < ellParam q then 1 else 0) :=
      Nat.le_add_right _ _
    rw [mul_assoc p (ellParam q)]
    exact Nat.mul_le_mul_left p this
  have hlp0 : minLHS ≤ lhs 0 i := lp_bound i hi_lt 0 (by decide)
  have hlp1 : minLHS ≤ lhs 1 i := lp_bound i hi_lt 1 (by decide)
  have hlp_comb : m * minLHS ≤ (m - r) * lhs 0 i + r * lhs 1 i := by
    have h1 : (m - r) * minLHS ≤ (m - r) * lhs 0 i := Nat.mul_le_mul_left _ hlp0
    have h2 : r * minLHS ≤ r * lhs 1 i := Nat.mul_le_mul_left _ hlp1
    calc m * minLHS = ((m - r) + r) * minLHS := by rw [Nat.sub_add_cancel (le_of_lt hr_lt)]
      _ = (m - r) * minLHS + r * minLHS := Nat.add_mul _ _ _
      _ ≤ (m - r) * lhs 0 i + r * lhs 1 i := Nat.add_le_add h1 h2
  have hlhs_expand : (m - r) * lhs 0 i + r * lhs 1 i =
      m * M * (w i + c0 * bIndicator (i : ℤ)) + ((m - r) * S 0 i + r * S 1 i) := by
    unfold lhs
    set A := M * (w i + c0 * bIndicator (i : ℤ))
    set s0 := S 0 i
    set s1 := S 1 i
    calc (m - r) * (A + s0) + r * (A + s1)
        = ((m - r) + r) * A + ((m - r) * s0 + r * s1) := by ring
      _ = m * A + ((m - r) * s0 + r * s1) := by rw [Nat.sub_add_cancel (le_of_lt hr_lt)]
      _ = m * M * (w i + c0 * bIndicator (i : ℤ)) + ((m - r) * s0 + r * s1) := by rw [mul_assoc]
  have hfinal_m : m * (minLHS * p * ellParam q) ≤
      m * (M * ((eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p)) := by
    have hcomb1 : p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
        ellParam q * ((m - r) * S 0 i + r * S 1 i) ≤
        (eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p := by
      calc p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
            ellParam q * ((m - r) * S 0 i + r * S 1 i)
          = p * ellParam q * w i + (extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
            ellParam q * ((m - r) * S 0 i + r * S 1 i)) := add_assoc _ _ _
        _ ≤ (E0Set p d).sum (fun y => tWeight q p y.1) +
            ((EupSet p d a).sum (fun y => tWeight q p y.1) + (EdnSet p d a).sum (fun y => tWeight q p y.1)) :=
            Nat.add_le_add hsum_E0 hsum_up_dn
        _ = (E0Set p d).sum (fun y => tWeight q p y.1) + (EupSet p d a).sum (fun y => tWeight q p y.1) +
            (EdnSet p d a).sum (fun y => tWeight q p y.1) := (add_assoc _ _ _).symm
        _ ≤ (eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p := hIE
    have hcomb2 : M * m * (p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
        ellParam q * ((m - r) * S 0 i + r * S 1 i)) ≤
        m * (M * ((eligiblePos p d a).sum (fun y => tWeight q p y.1) + 8 * rMax q p)) := by
      rw [mul_comm M m, mul_assoc]
      exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left M hcomb1)
    have hstep : m * (minLHS * p * ellParam q) ≤
        M * m * (p * ellParam q * w i + extraCoeff * m * ellParam q * bIndicator (i : ℤ) +
          ellParam q * ((m - r) * S 0 i + r * S 1 i)) := by
      set wi := w i
      set bi := bIndicator (i : ℤ)
      set sComb := (m - r) * S 0 i + r * S 1 i
      have h1 : m * (minLHS * p * ellParam q) = (m * minLHS) * (p * ellParam q) := by ring
      rw [h1]
      calc (m * minLHS) * (p * ellParam q)
          ≤ ((m - r) * lhs 0 i + r * lhs 1 i) * (p * ellParam q) := Nat.mul_le_mul_right _ hlp_comb
        _ = (m * M * (wi + c0 * bi) + sComb) * (p * ellParam q) :=
              congrArg (· * (p * ellParam q)) hlhs_expand
        _ = m * M * wi * (p * ellParam q) + m * M * c0 * bi * (p * ellParam q) +
            sComb * (p * ellParam q) := by ring
        _ ≤ m * M * wi * (p * ellParam q) + m * M * c0 * bi * ((M * m) * ellParam q) +
            sComb * ((M * m) * ellParam q) := by
              have ha1 : m * M * c0 * bi * (p * ellParam q) ≤
                  m * M * c0 * bi * (M * m * ellParam q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp_le_Mm)
              have ha2 : sComb * (p * ellParam q) ≤
                  sComb * (M * m * ellParam q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp_le_Mm)
              exact Nat.add_le_add (Nat.add_le_add_left ha1 _) ha2
        _ = M * m * (p * ellParam q * wi + extraCoeff * m * ellParam q * bi +
              ellParam q * sComb) := by unfold extraCoeff; ring
    exact hstep.trans hcomb2
  exact Nat.le_of_mul_le_mul_left hfinal_m hm_pos

end Construction

end SparseRulers.ParabolaSampling
