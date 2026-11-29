import SparseRulers.ParabolaSampling
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sections 2.2 & 2.3: Probabilistic Sample Existence and Hyperplane Labeling

Given primes `q ≥ 10^40` and `p ≥ 10^40 * q^2`, we:
1. Build an explicit ticket-to-position map `posOfTicket : Fin T → ℕ × ZMod p` whose fiber
   over every position `y ∈ [n] × ZMod p` has cardinality `tWeight q p y.1`.
2. Apply `FiniteProb` (Chebyshev + Markov + finite averaging over `Ω := Fin k → Fin T`)
   to obtain a deterministic sample `ω : Fin k → Fin T` whose fraction of omitted targets
   is at most `10 ^ (-20)`.
3. Extract edge-disjoint `(q + 1)`-matchings between `B` and `Fin k` for all good targets,
   apply `HyperplaneCover.simultaneous_hyperplane_cover`, and enlarge the label group to
   `G = ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)` with `σ ≤ 1.70875` and `δ ≤ 10 ^ (-20)`.
-/

noncomputable section

open scoped BigOperators
open SparseRulers.Weights SparseRulers.HyperplaneCover SparseRulers.FiniteProb
open SparseRulers.CarryFolding SparseRulers.ParabolaSampling

namespace SparseRulers.SamplingMain

open Classical

/-- Existence of a ticket-assignment function `posOfTicket : Fin T → ℕ × ZMod p`
whose fiber over each `y ∈ [n] × ZMod p` has size `tWeight q p y.1`. -/
lemma exists_ticket_map (q p : ℕ) [NeZero p] (hell : ellParam q ≤ nParam p) :
    ∃ posOf : Fin (totalTickets q p) → ℕ × ZMod p,
      (∀ t, posOf t ∈ Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))) ∧
      ∀ y ∈ Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p)),
        (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1 := by
  classical
  let dom : Finset (ℕ × ZMod p) := Finset.range (nParam p) ×ˢ Finset.univ
  let sigmaType := Σ y : {y // y ∈ dom}, Fin (tWeight q p y.1.1)
  have hcard : Fintype.card sigmaType = totalTickets q p := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort dom (fun y => tWeight q p y.1)]
    exact sum_tWeight_eq q p hell
  let e : Fin (totalTickets q p) ≃ sigmaType :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun t => (e t).1.1, fun t => (e t).1.2, ?_⟩
  intro y hy
  have hbij : (Finset.univ.filter (fun t => (e t).1.1 = y)).card =
      (Finset.univ.filter (fun s : sigmaType => s.1 = ⟨y, hy⟩)).card := by
    refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
    · intro t ht
      have h1 : (e t).1.1 = y := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h1⟩
    · intro t1 _ t2 _ hEq; exact e.injective hEq
    · intro s hs
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      have h1 : s.1 = ⟨y, hy⟩ := (Finset.mem_filter.mp hs).2
      rw [e.apply_symm_apply, h1]
  rw [hbij]
  have hfib : (Finset.univ.filter (fun s : sigmaType => s.1 = ⟨y, hy⟩)).card = tWeight q p y.1 := by
    have hcard_fin : (Finset.univ.filter (fun s : sigmaType => s.1 = ⟨y, hy⟩)).card =
        (Finset.univ : Finset (Fin (tWeight q p y.1))).card := by
      refine Finset.card_bij
        (fun s hs => Fin.cast (congrArg (fun u : {u // u ∈ dom} => tWeight q p u.1.1) (Finset.mem_filter.mp hs).2) s.2)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s1 hs1 s2 hs2 hEq
        have h1 : s1.1 = ⟨y, hy⟩ := (Finset.mem_filter.mp hs1).2
        have h2 : s2.1 = ⟨y, hy⟩ := (Finset.mem_filter.mp hs2).2
        cases s1 with | mk a1 b1 =>
        cases s2 with | mk a2 b2 =>
        dsimp only at h1 h2 hEq
        subst h1; subst h2
        congr 1
      · intro b _
        exact ⟨⟨⟨y, hy⟩, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hcard_fin, Finset.card_univ, Fintype.card_fin]
  exact hfib

/-- Arithmetic helper 1: lower bound on expected hits `μ ≥ (5001/5000) * q`. -/
private lemma mu_lower_arith {p ell ad q : ℝ} (hp : 0 < p) (hell : (10 ^ 80 : ℝ) ≤ ell)
    (hq : 0 < q) (had : (1200296 / 120 : ℝ) * p * ell - 48000 * p ≤ ad) :
    ((5001 : ℝ) / 5000) * q * ((10000 : ℝ) * p * ell) ≤ q * ad := by
  have h1 : (10002 : ℝ) * p * ell ≤ ad := by
    have hpe : (48000 : ℝ) * p ≤ (48000 / 10 ^ 80 : ℝ) * p * ell := by
      have : (48000 : ℝ) ≤ (48000 / 10 ^ 80 : ℝ) * ell := by linarith
      nlinarith only [hp, this]
    nlinarith only [had, hpe, hp, hell]
  nlinarith only [hq, h1, hp, hell]

/-- Arithmetic helper 2: omitted target fraction bound `((ell + 5) * p) ≤ n * p / (2 * 10^20)`. -/
private lemma bad_frac_arith {p ell m n : ℝ} (hp : 0 < p) (hell : (10 ^ 40 : ℝ) ≤ ell)
    (hpe : (10 ^ 40 : ℝ) * ell ≤ p) (hpm : p ≤ 120 * m) (hn : n = 420 * m) :
    (ell + 5) * p * (2 * (10 : ℝ) ^ 20) ≤ n * p := by
  have h1 : (ell + 5) * (2 * (10 : ℝ) ^ 20) ≤ n := by linarith
  nlinarith only [hp, h1]

/-- Arithmetic helper 3: squared normalized mark count bound `(p + 270*m + 1524873*s)^2 ≤ 1.70875^2 * (2 * 420 * m * p)`. -/
private lemma sigma_sq_arith {p m s : ℝ} (hp_big : (10 ^ 120 : ℝ) ≤ p)
    (hp_le : p ≤ 120 * m) (hm_le : 120 * m ≤ p + 1200000) (hm_eq : m = 10000 * s) :
    (p + 270 * m + 1524873 * s) ^ 2 ≤ ((170875 : ℝ) / 100000) ^ 2 * (2 * (420 * m) * p) := by
  have hm_big : (10 ^ 110 : ℝ) ≤ m := by linarith
  have hlhs : p + 270 * m + 1524873 * s ≤ (5424873 / 10000 : ℝ) * m := by linarith
  have hlhs_nn : 0 ≤ p + 270 * m + 1524873 * s := by linarith
  have hsq1 : (p + 270 * m + 1524873 * s) ^ 2 ≤ ((5424873 / 10000 : ℝ) * m) ^ 2 := by
    nlinarith only [hlhs, hlhs_nn]
  have hrhs : (2 * 420 * m) * (120 * m - 1200000) ≤ 2 * (420 * m) * p := by
    nlinarith only [hm_le, hm_big]
  nlinarith only [hsq1, hrhs, hm_big]

/-- Elementary parameter bounds derived from `q ≥ 10^40` and `p ≥ 10^40 * q^2`. -/
private lemma param_ge_bounds (q p : ℕ) (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p) :
    10 ^ 80 ≤ ellParam q ∧
    10 ^ 120 ≤ p ∧
    10 ^ 30 ≤ nParam p ∧
    ellParam q ≤ nParam p ∧
    rMax q p ≤ 6000 * p := by
  have hq2 : 10 ^ 80 ≤ q ^ 2 := by
    have h1 : (10 ^ 40 : ℕ) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
    simpa [← pow_mul] using h1
  have hp120 : 10 ^ 120 ≤ p := by
    have h1 : 10 ^ 40 * 10 ^ 80 ≤ 10 ^ 40 * q ^ 2 := Nat.mul_le_mul_left _ hq2
    have h2 : (10 ^ 120 : ℕ) = 10 ^ 40 * 10 ^ 80 := by norm_num
    exact le_trans (h2 ▸ h1) hp
  have hm_lo : p ≤ M * mParam p := (mParam_bounds p).1
  have hm_hi : M * mParam p ≤ p + M * scale := (mParam_bounds p).2
  have hn_ge_p : p ≤ nParam p := by
    have hMN : M ≤ N := by decide
    exact le_trans hm_lo (Nat.mul_le_mul_right (mParam p) hMN)
  have hn30 : 10 ^ 30 ≤ nParam p := by
    have h30 : (10 ^ 30 : ℕ) ≤ 10 ^ 120 := by norm_num
    exact le_trans (le_trans h30 hp120) hn_ge_p
  have hell_le_p : ellParam q ≤ p := by
    have h1 : 1 ≤ 10 ^ 40 := by norm_num
    calc ellParam q = 1 * q ^ 2 := by unfold ellParam; ring
      _ ≤ 10 ^ 40 * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) h1
      _ ≤ p := hp
  have hell_le_n : ellParam q ≤ nParam p := le_trans hell_le_p hn_ge_p
  have hrMax : rMax q p ≤ 6000 * p := by
    have hw_le : wMax ≤ 10 ^ 40 := by unfold wMax; norm_num
    have hterm1 : wMax * ellParam q ≤ p :=
      le_trans (Nat.mul_le_mul_right (q ^ 2) hw_le) hp
    have hmul : extraCoeff * mParam p = c0 * (M * mParam p) := by unfold extraCoeff; ring
    have hterm2 : extraCoeff * mParam p ≤ c0 * (p + M * scale) := by
      rw [hmul]; exact Nat.mul_le_mul_left c0 hm_hi
    have hconst : c0 * (M * scale) ≤ 10 ^ 120 := by unfold c0 M scale; norm_num
    have hconst_p : c0 * (M * scale) ≤ p := le_trans hconst hp120
    have hc0_eq : c0 = 5451 := rfl
    unfold rMax
    calc wMax * ellParam q + extraCoeff * mParam p
        ≤ p + c0 * (p + M * scale) := Nat.add_le_add hterm1 hterm2
      _ = p + c0 * p + c0 * (M * scale) := by ring
      _ ≤ p + c0 * p + p := Nat.add_le_add_left hconst_p _
      _ = (c0 + 2) * p := by ring
      _ ≤ 6000 * p := by rw [hc0_eq]; exact Nat.mul_le_mul_right p (by decide)
  exact ⟨hq2, hp120, hn30, hell_le_n, hrMax⟩

private lemma totalTickets_pos (q p : ℕ) (hq : 0 < q) (hp : 0 < p) : 1 ≤ totalTickets q p := by
  have hs : 0 < sParam p := Nat.le_add_right 1 _
  have hm : 0 < mParam p := Nat.mul_pos (by decide : 0 < scale) hs
  have h1 : 0 < kTot * mParam p := Nat.mul_pos (by decide : 0 < kTot) hm
  have h2 : 0 < kTot * mParam p * p := Nat.mul_pos h1 hp
  exact Nat.mul_pos h2 (Nat.pow_pos hq)

private def allTargets (p : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  Finset.range (nParam p) ×ˢ (Finset.univ : Finset (ZMod p))

private def intTargets (q p : ℕ) [NeZero p] : Finset (ℕ × ZMod p) :=
  (allTargets p).filter (fun D => isInterior q p D.1)

private def witB (p : ℕ) [NeZero p] (D y : ℕ × ZMod p) (hy : y ∈ eligiblePos p D.1 D.2) :
    ℕ × ZMod p :=
  (Finset.mem_filter.mp hy).2.choose

private lemma witB_spec (p : ℕ) [NeZero p] (D y : ℕ × ZMod p) (hy : y ∈ eligiblePos p D.1 D.2) :
    witB p D y hy ∈ baseline p ∧
      ((y.1 + D.1 = (witB p D y hy).1 ∧ (witB p D y hy).2 - y.2 = D.2) ∨
       ((witB p D y hy).1 + D.1 = y.1 ∧ y.2 - (witB p D y hy).2 = D.2)) :=
  (Finset.mem_filter.mp hy).2.choose_spec

private def AD (q p : ℕ) [NeZero p] (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (D : ℕ × ZMod p) : Finset (Fin (totalTickets q p)) :=
  Finset.univ.filter (fun t => posOf t ∈ eligiblePos p D.1 D.2)

private def AbD (q p : ℕ) [NeZero p] (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (D b : ℕ × ZMod p) : Finset (Fin (totalTickets q p)) :=
  Finset.univ.filter (fun t => ∃ hy : posOf t ∈ eligiblePos p D.1 D.2, witB p D (posOf t) hy = b)

private def distinctB (q p : ℕ) [NeZero p] (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (D : ℕ × ZMod p) (ω : Fin (kParam q p) → Fin (totalTickets q p)) : Finset (ℕ × ZMod p) :=
  (baseline p).filter (fun b => ∃ i : Fin (kParam q p), ω i ∈ AbD q p posOf D b)

private lemma card_AD_eq (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1)
    (D : ℕ × ZMod p) :
    (AD q p posOf D).card = (eligiblePos p D.1 D.2).sum (fun y => tWeight q p y.1) := by
  have hpart : AD q p posOf D =
      (eligiblePos p D.1 D.2).biUnion (fun y => Finset.univ.filter (fun t => posOf t = y)) := by
    ext t; simp [AD]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y hy => ?_
    exact hpos_fib y (Finset.mem_filter.mp hy).1
  · intro y1 _ y2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma sum_card_AbD_eq (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p) (D : ℕ × ZMod p) :
    (baseline p).sum (fun b => (AbD q p posOf D b).card) = (AD q p posOf D).card := by
  have hpart : AD q p posOf D = (baseline p).biUnion (AbD q p posOf D) := by
    ext t
    simp only [AD, AbD, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy; exact ⟨witB p D (posOf t) hy, (witB_spec p D (posOf t) hy).1, hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  rw [hpart, Finset.card_biUnion]
  intro b1 _ b2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro t h1 h2
  obtain ⟨_, hb1⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨_, hb2⟩ := (Finset.mem_filter.mp h2).2
  exact hne (hb1.symm.trans hb2)

private lemma card_AbD_le (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1)
    (D b : ℕ × ZMod p) :
    (AbD q p posOf D b).card ≤ 2 * rMax q p := by
  have hm_pos : 0 < mParam p := Nat.mul_pos (by decide : 0 < scale) (Nat.le_add_right 1 _)
  let posSet : Finset (ℕ × ZMod p) :=
    (eligiblePos p D.1 D.2).filter (fun y => ∃ hy : y ∈ eligiblePos p D.1 D.2, witB p D y hy = b)
  have hposSet_card : posSet.card ≤ 2 := by
    let y1 : ℕ × ZMod p := (b.1 - D.1, b.2 - D.2)
    let y2 : ℕ × ZMod p := (b.1 + D.1, b.2 + D.2)
    have hsub : posSet ⊆ {y1, y2} := by
      intro y hy
      obtain ⟨hy_el, _, hwb⟩ := Finset.mem_filter.mp hy
      have hspec := (witB_spec p D y hy_el).2
      rw [hwb] at hspec
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hy_eq : y = y1 := by
          ext
          · dsimp only [y1]; omega
          · dsimp only [y1]; linear_combination -h2
        rw [hy_eq]; exact Finset.mem_insert_self _ _
      · have hy_eq : y = y2 := by
          ext
          · dsimp only [y2]; omega
          · dsimp only [y2]; linear_combination h2
        rw [hy_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hpart : AbD q p posOf D b =
      posSet.biUnion (fun y => Finset.univ.filter (fun t => posOf t = y)) := by
    ext t
    simp only [AbD, posSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, rfl⟩; exact ⟨posOf t, ⟨hy, hy, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨hy, _, rfl⟩, rfl⟩; exact ⟨hy, rfl⟩
  rw [hpart]
  calc (posSet.biUnion (fun y => Finset.univ.filter (fun t => posOf t = y))).card
      ≤ posSet.sum (fun y => (Finset.univ.filter (fun t => posOf t = y)).card) := Finset.card_biUnion_le
    _ = posSet.sum (fun y => tWeight q p y.1) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        exact hpos_fib y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    _ ≤ posSet.sum (fun _ => rMax q p) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_dom := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
        have hy1 : y.1 < nParam p := Finset.mem_range.mp (Finset.mem_product.mp hy_dom).1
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
        exact Nat.add_le_add h1 h2
    _ = posSet.card * rMax q p := by simp
    _ ≤ 2 * rMax q p := Nat.mul_le_mul_right _ hposSet_card

/-- Step 2: Per-target Chebyshev + Markov failure count bound over `Ω = Fin k → Fin T`. -/
private lemma per_target_fail_bound (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1)
    (D : ℕ × ZMod p) (hD : D ∈ intTargets q p) :
    (∑ ω : Fin (kParam q p) → Fin (totalTickets q p),
      if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
      (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hT_pos : 1 ≤ totalTickets q p := totalTickets_pos q p hq_pos hp_pos
  obtain ⟨hell80, _, _, _, hrMax_le⟩ := param_ge_bounds q p hq hp
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hell_r_pos : (0 : ℝ) < (ellParam q : ℝ) := by unfold ellParam; positivity
  have hD_int : isInterior q p D.1 := (Finset.mem_filter.mp hD).2
  -- Exact ratio k / T = q / (scale * p * ell)
  have hkT : (kParam q p : ℝ) / (totalTickets q p : ℝ) =
      (q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)) := by
    have hk_r : (kParam q p : ℝ) = (kTot : ℝ) * (sParam p : ℝ) * (q : ℝ) := by
      unfold kParam; push_cast; ring
    have hT_r : (totalTickets q p : ℝ) =
        (kTot : ℝ) * ((scale : ℝ) * (sParam p : ℝ)) * (p : ℝ) * (ellParam q : ℝ) := by
      unfold totalTickets mParam; push_cast; ring
    rw [hk_r, hT_r]
    have hkTot_ne : (kTot : ℝ) ≠ 0 := by unfold kTot; norm_num
    have hs_pos : 0 < sParam p := Nat.le_add_right 1 _
    have hs_ne : (sParam p : ℝ) ≠ 0 := by positivity
    have hsc_ne : (scale : ℝ) ≠ 0 := by unfold scale; norm_num
    field_simp [hkTot_ne, hs_ne, hsc_ne, hp_r_pos.ne', hell_r_pos.ne']
  let μ : ℝ := (kParam q p : ℝ) * ((AD q p posOf D).card : ℝ) / (totalTickets q p : ℝ)
  have hμ_ge : ((5001 : ℝ) / 5000) * (q : ℝ) ≤ μ := by
    have hHD := H_D_lower_bound q p hq hp D.1 D.2 hD_int
    rw [← card_AD_eq q p posOf hpos_fib D] at hHD
    have hHD_r : (minLHS : ℝ) * (p : ℝ) * (ellParam q : ℝ) ≤
        (M : ℝ) * (((AD q p posOf D).card : ℝ) + 8 * (rMax q p : ℝ)) := by exact_mod_cast hHD
    have hrMax_r : (rMax q p : ℝ) ≤ 6000 * (p : ℝ) := by exact_mod_cast hrMax_le
    have hmin : (minLHS : ℝ) = 1200296 := by unfold minLHS; norm_num
    have hM : (M : ℝ) = 120 := by unfold M; norm_num
    have hsc : (scale : ℝ) = 10000 := by unfold scale; norm_num
    rw [hmin, hM] at hHD_r
    have hAD_lo : ((1200296 : ℝ) / 120) * (p : ℝ) * (ellParam q : ℝ) - 48000 * (p : ℝ) ≤
        ((AD q p posOf D).card : ℝ) := by linarith
    have hμ_eq : μ = (q : ℝ) * ((AD q p posOf D).card : ℝ) /
        ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)) := by
      calc μ = ((kParam q p : ℝ) / (totalTickets q p : ℝ)) * ((AD q p posOf D).card : ℝ) := by ring
        _ = ((q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ))) * ((AD q p posOf D).card : ℝ) := by rw [hkT]
        _ = (q : ℝ) * ((AD q p posOf D).card : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)) := by ring
    have hsc_pos : (0 : ℝ) < (scale : ℝ) := by rw [hsc]; norm_num
    rw [hμ_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (scale : ℝ) * (p : ℝ) * (ellParam q : ℝ)), hsc]
    have hell_big : (10 ^ 80 : ℝ) ≤ (ellParam q : ℝ) := by exact_mod_cast hell80
    exact mu_lower_arith hp_r_pos hell_big hq_r_pos hAD_lo
  have hμ_pos : 0 < μ := by linarith
  let ξ : ℝ := μ / (100000 : ℝ)
  have hξ_pos : 0 < ξ := by positivity
  have hq_2ξ : (q : ℝ) + 2 * ξ ≤ μ := by
    have : (q : ℝ) ≤ (5000 / 5001 : ℝ) * μ := by linarith
    unfold ξ; linarith
  let Ω := Fin (kParam q p) → Fin (totalTickets q p)
  let Z : Ω → ℝ := fun ω => ∑ i : Fin (kParam q p), if ω i ∈ AD q p posOf D then (1 : ℝ) else 0
  let Zb (b : ℕ × ZMod p) (ω : Ω) : ℕ :=
    (Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AbD q p posOf D b)).card
  let C : Ω → ℝ := fun ω => ∑ b ∈ baseline p, ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ)
  have hZ_le : ∀ ω : Ω, Z ω ≤ ((distinctB q p posOf D ω).card : ℝ) + C ω := by
    intro ω
    have hZ_sum : Z ω = ∑ b ∈ baseline p, (Zb b ω : ℝ) := by
      have h1 : Z ω = ((Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AD q p posOf D)).card : ℝ) := by
        unfold Z
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      have hpart : Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AD q p posOf D) =
          (baseline p).biUnion (fun b => Finset.univ.filter (fun i : Fin (kParam q p) => ω i ∈ AbD q p posOf D b)) := by
        ext i
        simp only [AD, AbD, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hy; exact ⟨witB p D (posOf (ω i)) hy, (witB_spec p D (posOf (ω i)) hy).1, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      rw [hpart, Finset.card_biUnion]
      · simp [Zb]
      · intro b1 _ b2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        obtain ⟨_, hb1⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2
        obtain ⟨_, hb2⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2
        exact hne (hb1.symm.trans hb2)
    rw [hZ_sum]
    have hdist_sum : ((distinctB q p posOf D ω).card : ℝ) =
        ∑ b ∈ baseline p, if 1 ≤ Zb b ω then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1
      ext b
      simp only [distinctB, Zb, Finset.mem_filter, Finset.card_pos, Finset.Nonempty]
      constructor
      · rintro ⟨hb, i, hi⟩; exact ⟨hb, i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      · rintro ⟨hb, i, hi⟩; exact ⟨hb, i, (Finset.mem_filter.mp hi).2⟩
    rw [hdist_sum]
    simp only [C, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hnat : Zb b ω ≤ (if 1 ≤ Zb b ω then 1 else 0) + Zb b ω * (Zb b ω - 1) := by
      rcases Zb b ω with _ | _ | m0
      · simp
      · simp
      · simp only [Nat.add_one_sub_one, show 1 ≤ m0 + 2 by omega, ↓reduceIte]
        nlinarith only
    have hcast : (Zb b ω : ℝ) ≤
        ((if 1 ≤ Zb b ω then 1 else 0 : ℕ) : ℝ) + ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    split_ifs at hcast ⊢ <;> simpa using hcast
  have hpt : ∀ ω : Ω, (if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
      (Z ω - μ) ^ 2 / ξ ^ 2 + C ω / ξ := by
    intro ω
    have hnn1 : 0 ≤ (Z ω - μ) ^ 2 / ξ ^ 2 := by positivity
    have hnn2 : 0 ≤ C ω / ξ := by
      apply div_nonneg
      · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      · exact le_of_lt hξ_pos
    by_cases hbad : (distinctB q p posOf D ω).card ≤ q
    · rw [if_pos hbad]
      have hdist_le : ((distinctB q p posOf D ω).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hbad
      have hZC : Z ω - C ω ≤ (q : ℝ) := by linarith [hZ_le ω]
      by_cases hC_ge : ξ ≤ C ω
      · have : 1 ≤ C ω / ξ := (one_le_div hξ_pos).mpr hC_ge
        linarith
      · have hC_lt : C ω < ξ := lt_of_not_ge hC_ge
        have hZ_le_μξ : Z ω ≤ μ - ξ := by linarith
        have hsq : ξ ^ 2 ≤ (Z ω - μ) ^ 2 := by nlinarith only [hZ_le_μξ, hξ_pos]
        have : 1 ≤ (Z ω - μ) ^ 2 / ξ ^ 2 := (one_le_div (by positivity)).mpr hsq
        linarith
    · rw [if_neg hbad]; linarith
  have hsum_var := sum_sq_sub_mean_le (kParam q p) (totalTickets q p) hT_pos (AD q p posOf D)
  dsimp only at hsum_var
  have hsum_C : (∑ ω : Ω, C ω) ≤
      (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 * μ / (q : ℝ)) := by
    simp only [C]
    rw [Finset.sum_comm]
    have hterm : ∀ b ∈ baseline p,
        (∑ ω : Ω, ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ)) ≤
          (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
            ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) := by
      intro b _
      have hcol := sum_collisions_eq (kParam q p) (totalTickets q p) hT_pos (AbD q p posOf D b)
      dsimp only at hcol
      rw [hcol]
      have hk1 : ((kParam q p - 1 : ℕ) : ℝ) ≤ (kParam q p : ℝ) := by
        exact_mod_cast Nat.sub_le (kParam q p) 1
      have hpi : (kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ) ≤
          4 / (q : ℝ) := by
        have hab_r : ((AbD q p posOf D b).card : ℝ) ≤ 2 * (rMax q p : ℝ) := by
          exact_mod_cast card_AbD_le q p posOf hpos_fib D b
        have hrMax_r : (rMax q p : ℝ) ≤ 6000 * (p : ℝ) := by exact_mod_cast hrMax_le
        have hsc : (scale : ℝ) = 10000 := by unfold scale; norm_num
        have hell_eq : (ellParam q : ℝ) = (q : ℝ) ^ 2 := by unfold ellParam; push_cast; ring
        calc (kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)
            = ((kParam q p : ℝ) / (totalTickets q p : ℝ)) * ((AbD q p posOf D b).card : ℝ) := by ring
          _ = ((q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ))) * ((AbD q p posOf D b).card : ℝ) := by rw [hkT]
          _ ≤ ((q : ℝ) / ((scale : ℝ) * (p : ℝ) * (ellParam q : ℝ))) * (12000 * (p : ℝ)) := by
              gcongr; linarith
          _ = 12000 / (10000 * (q : ℝ)) := by rw [hsc, hell_eq]; field_simp [hp_r_pos.ne', hq_r_pos.ne']
          _ ≤ 4 / (q : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hq_r_pos]; linarith
      calc (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (kParam q p : ℝ) *
              ((kParam q p - 1 : ℕ) : ℝ) * (((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) ^ 2
          ≤ (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (kParam q p : ℝ) *
              (kParam q p : ℝ) * (((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) ^ 2 := by gcongr
        _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) *
              ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) *
              ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) := by ring
        _ ≤ (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
              ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ)) := by gcongr
    calc ∑ b ∈ baseline p, ∑ ω : Ω, ((Zb b ω * (Zb b ω - 1) : ℕ) : ℝ)
        ≤ ∑ b ∈ baseline p, ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
            ((kParam q p : ℝ) * ((AbD q p posOf D b).card : ℝ) / (totalTickets q p : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 / (q : ℝ)) *
            ((kParam q p : ℝ) * (∑ b ∈ baseline p, ((AbD q p posOf D b).card : ℝ)) / (totalTickets q p : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.mul_sum]
      _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 * μ / (q : ℝ)) := by
          have hsum_ab : ∑ b ∈ baseline p, ((AbD q p posOf D b).card : ℝ) = ((AD q p posOf D).card : ℝ) := by
            exact_mod_cast sum_card_AbD_eq q p posOf D
          rw [hsum_ab]; ring
  calc ∑ ω : Ω, (if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0)
      ≤ ∑ ω : Ω, ((Z ω - μ) ^ 2 / ξ ^ 2 + C ω / ξ) := Finset.sum_le_sum fun ω _ => hpt ω
    _ = (∑ ω : Ω, (Z ω - μ) ^ 2) / ξ ^ 2 + (∑ ω : Ω, C ω) / ξ := by
        rw [Finset.sum_add_distrib]
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ ≤ ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * μ) / ξ ^ 2 +
          ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (4 * μ / (q : ℝ))) / ξ := by
        gcongr
    _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * (10000000000 / μ + 400000 / (q : ℝ)) := by
        unfold ξ; field_simp [hμ_pos.ne', hq_r_pos.ne']; ring
    _ ≤ (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
        gcongr
        have h1 : (q : ℝ) ≤ μ := by linarith
        have h2 : (10000000000 : ℝ) / μ ≤ 10000000000 / (q : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hq_r_pos h1
        have hadd : (10000400000 : ℝ) / (q : ℝ) = 10000000000 / (q : ℝ) + 400000 / (q : ℝ) := by ring
        linarith

/-- Step 3: Averaging over `Ω = Fin k → Fin T` yields a deterministic realization `ω`. -/
private lemma exists_good_sample (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (hpos_fib : ∀ y ∈ allTargets p,
      (Finset.univ.filter (fun t => posOf t = y)).card = tWeight q p y.1) :
    ∃ ω : Fin (kParam q p) → Fin (totalTickets q p),
      (∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
        ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
  have hT_pos : 1 ≤ totalTickets q p :=
    totalTickets_pos q p (Fact.out : q.Prime).pos (Fact.out : p.Prime).pos
  let Ω := Fin (kParam q p) → Fin (totalTickets q p)
  haveI : Nonempty Ω := ⟨fun _ => ⟨0, hT_pos⟩⟩
  have hsum_all :
      (∑ ω : Ω, ∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
        (Fintype.card Ω : ℝ) * (((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) := by
    rw [Finset.sum_comm]
    have hcard_Ω : (Fintype.card Ω : ℝ) = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) := by
      simp [Ω, Fintype.card_fin]
    rw [hcard_Ω]
    calc ∑ D ∈ intTargets q p, ∑ ω : Ω, (if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0)
        ≤ ∑ _D ∈ intTargets q p,
            ((((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum fun D hD => per_target_fail_bound q p hq hp posOf hpos_fib D hD
      _ = (((totalTickets q p) ^ (kParam q p) : ℕ) : ℝ) *
            (((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) := by
          simp; ring
  exact exists_le_of_sum_le
    (fun ω : Ω => ∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0)
    (((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) hsum_all

/-- Step 4a: Fraction of omitted targets `allTargets \ Dgood` is at most `1 / 10^20`, and `Dgood` is nonempty. -/
private lemma omitted_targets_bound (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p)
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (ω : Fin (kParam q p) → Fin (totalTickets q p))
    (hω : (∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0) ≤
      ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))) :
    let Dgood : Finset (ℕ × ZMod p) :=
      (intTargets q p).filter (fun D => ¬ (distinctB q p posOf D ω).card ≤ q)
    ((allTargets p \ Dgood).card : ℝ) ≤
      ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) ∧ Dgood.Nonempty := by
  intro Dgood
  obtain ⟨hell80, hp120, hn30, hell_le_n, _⟩ := param_ge_bounds q p hq hp
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by have := (Fact.out : q.Prime).pos; positivity
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := by have := (Fact.out : p.Prime).pos; positivity
  have hall_card : (allTargets p).card = nParam p * p := by
    simp [allTargets, Finset.card_product, ZMod.card]
  have hnonint : (allTargets p \ intTargets q p).card ≤ (ellParam q + 5) * p := by
    have hsub : allTargets p \ intTargets q p ⊆
        ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      intro D hD
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hD
      have hnot : ¬ isInterior q p D.1 := fun hi => h2 (Finset.mem_filter.mpr ⟨h1, hi⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h1).1, hnot⟩, Finset.mem_univ _⟩
    have hfilt_le : ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)).card ≤ ellParam q + 5 := by
      have h1 : (Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d) ⊆
          Finset.Ico (nParam p - ellParam q) (nParam p) ∪
            (Finset.range (nParam p)).filter (fun d : ℕ => (d : ZMod p) = 0) := by
        intro d hd
        obtain ⟨hd_lt, hnot⟩ := Finset.mem_filter.mp hd
        have hd_lt' := Finset.mem_range.mp hd_lt
        unfold isInterior at hnot
        by_cases hle : d + ellParam q ≤ nParam p
        · have hdvd : p ∣ d := by tauto
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd_lt, (ZMod.natCast_eq_zero_iff d p).mpr hdvd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hd_lt'⟩)
      calc ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)).card
          ≤ (Finset.Ico (nParam p - ellParam q) (nParam p)).card +
              ((Finset.range (nParam p)).filter (fun d : ℕ => (d : ZMod p) = 0)).card :=
            (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        _ ≤ ellParam q + 5 := by
            have hico : (Finset.Ico (nParam p - ellParam q) (nParam p)).card = ellParam q := by
              rw [Nat.card_Ico]; omega
            have hp10 : 10 ^ 10 ≤ p := le_trans (by norm_num) hp120
            have h5 : ((Finset.range (nParam p)).filter (fun d : ℕ => (d : ZMod p) = 0)).card ≤ 5 :=
              card_residue_lt_n_le_five p hp10 0
            omega
    calc (allTargets p \ intTargets q p).card
        ≤ (((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)) ×ˢ (Finset.univ : Finset (ZMod p))).card :=
          Finset.card_le_card hsub
      _ = ((Finset.range (nParam p)).filter (fun d => ¬ isInterior q p d)).card * p := by
          simp [Finset.card_product, ZMod.card]
      _ ≤ (ellParam q + 5) * p := Nat.mul_le_mul_right p hfilt_le
  have hfail_card : ((intTargets q p \ Dgood).card : ℝ) ≤
      ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) := by
    have heq : ((intTargets q p \ Dgood).card : ℝ) =
        ∑ D ∈ intTargets q p, if (distinctB q p posOf D ω).card ≤ q then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext D; simp [Dgood]
    rw [heq]; exact hω
  have hbad_le : ((allTargets p \ Dgood).card : ℝ) ≤
      ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) := by
    have hsplit : allTargets p \ Dgood ⊆ (allTargets p \ intTargets q p) ∪ (intTargets q p \ Dgood) := by
      intro D hD
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hD
      by_cases hi : D ∈ intTargets q p
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, hi⟩)
    have hle_sum : ((allTargets p \ Dgood).card : ℝ) ≤
        ((allTargets p \ intTargets q p).card : ℝ) + ((intTargets q p \ Dgood).card : ℝ) := by
      have hnat := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have h1 : ((allTargets p \ intTargets q p).card : ℝ) ≤ ((ellParam q : ℝ) + 5) * (p : ℝ) := by
      exact_mod_cast hnonint
    have hint_le : ((intTargets q p).card : ℝ) ≤ (nParam p : ℝ) * (p : ℝ) := by
      have : (intTargets q p).card ≤ (allTargets p).card := Finset.card_filter_le _ _
      rw [hall_card] at this; exact_mod_cast this
    have hq_big : (10 ^ 40 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hp_big : (10 ^ 40 : ℝ) * (ellParam q : ℝ) ≤ (p : ℝ) := by
      have : 10 ^ 40 * ellParam q ≤ p := hp
      exact_mod_cast this
    have hn_big : (p : ℝ) ≤ 120 * (mParam p : ℝ) := by
      have : p ≤ M * mParam p := (mParam_bounds p).1
      have hM : (M : ℝ) = 120 := by unfold M; norm_num
      have hr : (p : ℝ) ≤ (M : ℝ) * (mParam p : ℝ) := by exact_mod_cast this
      rwa [hM] at hr
    have hn_eq : (nParam p : ℝ) = 420 * (mParam p : ℝ) := by
      unfold nParam N; push_cast; ring
    have hell_big : (10 ^ 40 : ℝ) ≤ (ellParam q : ℝ) := by
      have h40 : (10 ^ 40 : ℕ) ≤ 10 ^ 80 := by norm_num
      exact_mod_cast le_trans h40 hell80
    have hpow20 : (((10 ^ 20 : ℕ) : ℝ)) = (10 : ℝ) ^ 20 := by norm_num
    rw [hpow20]
    have hterm1 : ((ellParam q : ℝ) + 5) * (p : ℝ) ≤ ((nParam p : ℝ) * (p : ℝ)) / (2 * (10 : ℝ) ^ 20) := by
      rw [le_div_iff₀ (by positivity)]
      exact bad_frac_arith hp_r_pos hell_big hp_big hn_big hn_eq
    have hterm2 : ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ)) ≤
        ((nParam p : ℝ) * (p : ℝ)) / (2 * (10 : ℝ) ^ 20) := by
      have hfrac2 : (10000400000 : ℝ) / (q : ℝ) ≤ 1 / (2 * (10 : ℝ) ^ 20) := by
        rw [div_le_div_iff₀ hq_r_pos (by positivity)]
        linarith
      calc ((intTargets q p).card : ℝ) * ((10000400000 : ℝ) / (q : ℝ))
          ≤ ((nParam p : ℝ) * (p : ℝ)) * (1 / (2 * (10 : ℝ) ^ 20)) := by gcongr
        _ = ((nParam p : ℝ) * (p : ℝ)) / (2 * (10 : ℝ) ^ 20) := by ring
    linarith
  have hDgood_ne : Dgood.Nonempty := by
    have hnp_r : ((allTargets p).card : ℝ) = (nParam p : ℝ) * (p : ℝ) := by exact_mod_cast hall_card
    have hn_pos : 0 < nParam p := by omega
    have hlt_all : ((allTargets p \ Dgood).card : ℝ) < ((allTargets p).card : ℝ) := by
      rw [hnp_r]
      have hnp_pos : (0 : ℝ) < (nParam p : ℝ) * (p : ℝ) := by positivity
      have hpow_gt : (1 : ℝ) < ((10 ^ 20 : ℕ) : ℝ) := by norm_num
      have hdiv_lt : ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) < (nParam p : ℝ) * (p : ℝ) :=
        div_lt_self hnp_pos hpow_gt
      linarith
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sdiff_empty] at hlt_all
    exact lt_irrefl _ hlt_all
  exact ⟨hbad_le, hDgood_ne⟩

/-- Step 4b: Extract edge-disjoint `(q + 1)`-matchings between `B` and `Fin k` for all `D ∈ Dgood`. -/
private lemma extract_disjoint_matchings (q p : ℕ) [NeZero p]
    (posOf : Fin (totalTickets q p) → ℕ × ZMod p)
    (ω : Fin (kParam q p) → Fin (totalTickets q p))
    (Dgood : Finset (ℕ × ZMod p))
    (hDgood_sub : ∀ D ∈ Dgood, D ∈ intTargets q p ∧ q < (distinctB q p posOf D ω).card) :
    ∃ Mmatch : {D : ℕ × ZMod p // D ∈ Dgood} →
        Finset ({b : ℕ × ZMod p // b ∈ baseline p} × Fin (kParam q p)),
      (∀ D, (Mmatch D).card = q + 1) ∧
      (∀ D b1 b2 y, (b1, y) ∈ Mmatch D → (b2, y) ∈ Mmatch D → b1 = b2) ∧
      (∀ D b y1 y2, (b, y1) ∈ Mmatch D → (b, y2) ∈ Mmatch D → y1 = y2) ∧
      (∀ D1 D2 p0, p0 ∈ Mmatch D1 → p0 ∈ Mmatch D2 → D1 = D2) ∧
      (∀ D p0, p0 ∈ Mmatch D → ω p0.2 ∈ AbD q p posOf D.1 p0.1.1) := by
  let BType := {b : ℕ × ZMod p // b ∈ baseline p}
  let DType := {D : ℕ × ZMod p // D ∈ Dgood}
  have hmatch_ex : ∀ D : DType, ∃ MD : Finset (BType × Fin (kParam q p)),
      MD.card = q + 1 ∧
      (∀ b1 b2 y, (b1, y) ∈ MD → (b2, y) ∈ MD → b1 = b2) ∧
      (∀ b y1 y2, (b, y1) ∈ MD → (b, y2) ∈ MD → y1 = y2) ∧
      (∀ p0 ∈ MD, ω p0.2 ∈ AbD q p posOf D.1 p0.1.1) := by
    intro D
    have hgt : q < (distinctB q p posOf D.1 ω).card := (hDgood_sub D.1 D.2).2
    obtain ⟨Bsub, hBsub_sub, hBsub_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hy_ex : ∀ b ∈ Bsub, ∃ y : Fin (kParam q p), ω y ∈ AbD q p posOf D.1 b := fun b hb =>
      (Finset.mem_filter.mp (hBsub_sub hb)).2
    let fPair : {b // b ∈ Bsub} → BType × Fin (kParam q p) := fun b =>
      (⟨b.1, (Finset.mem_filter.mp (hBsub_sub b.2)).1⟩, (hy_ex b.1 b.2).choose)
    have hf_inj : Function.Injective fPair := fun b1 b2 hEq =>
      Subtype.ext (congrArg (fun x => x.1.1) hEq)
    let MD : Finset (BType × Fin (kParam q p)) := Finset.univ.image fPair
    refine ⟨MD, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hBsub_card]
    · intro b1 b2 y h1 h2
      obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp h1
      obtain ⟨u2, _, hu2⟩ := Finset.mem_image.mp h2
      have hy1 : (hy_ex u1.1 u1.2).choose = y := congrArg Prod.snd hu1
      have hy2 : (hy_ex u2.1 u2.2).choose = y := congrArg Prod.snd hu2
      have hmem1 : ω y ∈ AbD q p posOf D.1 u1.1 := hy1 ▸ (hy_ex u1.1 u1.2).choose_spec
      have hmem2 : ω y ∈ AbD q p posOf D.1 u2.1 := hy2 ▸ (hy_ex u2.1 u2.2).choose_spec
      obtain ⟨_, heq1⟩ := (Finset.mem_filter.mp hmem1).2
      obtain ⟨_, heq2⟩ := (Finset.mem_filter.mp hmem2).2
      have hu12 : u1.1 = u2.1 := heq1.symm.trans heq2
      have hb1 : b1.1 = u1.1 := (congrArg (fun x => x.1.1) hu1).symm
      have hb2 : b2.1 = u2.1 := (congrArg (fun x => x.1.1) hu2).symm
      exact Subtype.ext (hb1.trans (hu12.trans hb2.symm))
    · intro b y1 y2 h1 h2
      obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp h1
      obtain ⟨u2, _, hu2⟩ := Finset.mem_image.mp h2
      have hu12 : u1 = u2 :=
        Subtype.ext ((congrArg (fun x => x.1.1) hu1).trans (congrArg (fun x => x.1.1) hu2).symm)
      subst hu12
      exact (congrArg Prod.snd hu1).symm.trans (congrArg Prod.snd hu2)
    · intro p0 hp0
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp0
      exact (hy_ex u.1 u.2).choose_spec
  let Mmatch : DType → Finset (BType × Fin (kParam q p)) := fun D => (hmatch_ex D).choose
  refine ⟨Mmatch,
    fun D => (hmatch_ex D).choose_spec.1,
    fun D => (hmatch_ex D).choose_spec.2.1,
    fun D => (hmatch_ex D).choose_spec.2.2.1,
    ?_,
    fun D => (hmatch_ex D).choose_spec.2.2.2⟩
  intro D1 D2 ⟨b, y⟩ h1 h2
  have hm1 := (hmatch_ex D1).choose_spec.2.2.2 (b, y) h1
  have hm2 := (hmatch_ex D2).choose_spec.2.2.2 (b, y) h2
  obtain ⟨hy1, hwb1⟩ := (Finset.mem_filter.mp hm1).2
  obtain ⟨hy2, hwb2⟩ := (Finset.mem_filter.mp hm2).2
  have hsp1 := (witB_spec p D1.1 (posOf (ω y)) hy1).2
  have hsp2 := (witB_spec p D2.1 (posOf (ω y)) hy2).2
  rw [hwb1] at hsp1; rw [hwb2] at hsp2
  have hD1_pos : 1 ≤ D1.1.1 := by
    have hndvd := (Finset.mem_filter.mp (hDgood_sub D1.1 D1.2).1).2.2
    by_contra h0
    have hzero : D1.1.1 = 0 := by omega
    exact hndvd (hzero ▸ dvd_zero p)
  have hD2_pos : 1 ≤ D2.1.1 := by
    have hndvd := (Finset.mem_filter.mp (hDgood_sub D2.1 D2.2).1).2.2
    by_contra h0
    have hzero : D2.1.1 = 0 := by omega
    exact hndvd (hzero ▸ dvd_zero p)
  have hEq : D1.1 = D2.1 := by
    rcases hsp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hsp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Prod.ext (by omega) (h1b.symm.trans h2b)
    · omega
    · omega
    · exact Prod.ext (by omega) (h1b.symm.trans h2b)
  exact Subtype.ext hEq

/-- **Main Result of Section 2:**
For primes `q ≥ 10^40` and `p ≥ 10^40 * q^2`, there exists a labeled mark set
`S ⊆ [n] × (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q))` with `10^30 ≤ n`, `1 ≤ h`,
normalized mark count `σ ≤ 1.70875`, and exceptional target fraction `δ ≤ 10^(-20)`. -/
theorem parabola_labeled_set (q p : ℕ) [Fact q.Prime] [Fact p.Prime]
    (hq : 10 ^ 40 ≤ q) (hp : 10 ^ 40 * q ^ 2 ≤ p) :
    ∃ (n h : ℕ) (S E : Finset (ℕ × (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)))),
      10 ^ 30 ≤ n ∧
      1 ≤ h ∧
      (∀ x ∈ S, x.1 < n) ∧
      (∀ d < n, ∀ g : ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q),
        (d, g) ∉ E → IsMeasured S d g) ∧
      ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        (170875 : ℝ) / 100000) ∧
      ((E.card : ℝ) / ((n : ℝ) * (Fintype.card (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        (1 : ℝ) / (10 ^ 20 : ℕ)) := by
  obtain ⟨_, hp120, hn30, hell_le_n, _⟩ := param_ge_bounds q p hq hp
  have hm_bounds := mParam_bounds p
  -- Step 1: Ticket map
  obtain ⟨posOf, hpos_mem, hpos_fib⟩ := exists_ticket_map q p hell_le_n
  -- Step 2 & 3: Deterministic good sample ω
  obtain ⟨ω, hω⟩ := exists_good_sample q p hq hp posOf hpos_fib
  -- Step 4a: Good interior targets Dgood and omitted-target bound
  let Dgood : Finset (ℕ × ZMod p) :=
    (intTargets q p).filter (fun D => ¬ (distinctB q p posOf D ω).card ≤ q)
  obtain ⟨hbad_le, hDgood_ne⟩ := omitted_targets_bound q p hq hp posOf ω hω
  -- Step 4b: Edge-disjoint (q + 1)-matchings Mmatch
  have hDgood_sub : ∀ D ∈ Dgood, D ∈ intTargets q p ∧ q < (distinctB q p posOf D ω).card := by
    intro D hD
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hD
    exact ⟨h1, Nat.lt_of_not_ge h2⟩
  obtain ⟨Mmatch, hM_card, hM_left, hM_right, hM_disj, hM_ab⟩ :=
    extract_disjoint_matchings q p posOf ω Dgood hDgood_sub
  -- Step 5: Simultaneous hyperplane cover (Lemma 2)
  let BType := {b : ℕ × ZMod p // b ∈ baseline p}
  let DType := {D : ℕ × ZMod p // D ∈ Dgood}
  haveI : Nonempty DType := ⟨⟨hDgood_ne.choose, hDgood_ne.choose_spec⟩⟩
  obtain ⟨V, instAdd, instMod, instFD, h, Psub, Rsub, hh_pos, hV_rank, hP_rank, hR_rank, hP_sup, hcover⟩ :=
    simultaneous_hyperplane_cover q Mmatch hM_card hM_left hM_right hM_disj
  letI := instAdd; letI := instMod; letI := instFD
  letI : Fintype V :=
    Fintype.ofEquiv (Fin (Module.finrank (ZMod q) V) → ZMod q)
      (Module.finBasis (ZMod q) V).equivFun.symm.toEquiv
  let eV : V ≃ₗ[ZMod q] (Fin (2 * h) → ZMod q) :=
    (Module.finBasis (ZMod q) V).equivFun.trans
      (LinearEquiv.funCongrLeft (ZMod q) (ZMod q) (finCongr hV_rank).symm)
  let G := ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)
  let Sbase : Finset (ℕ × G) :=
    (Finset.univ : Finset BType).biUnion fun b =>
      (Finset.univ.filter (fun v : V => v ∈ Psub b)).image fun v =>
        (b.1.1, (b.1.2, (0 : ZMod 2), eV v))
  let Spart : Finset (ℕ × G) :=
    (Finset.univ : Finset (Fin (kParam q p))).biUnion fun y =>
      (Finset.univ.filter (fun v : V => v ∈ Rsub y)).image fun v =>
        ((posOf (ω y)).1, ((posOf (ω y)).2, (1 : ZMod 2), eV v))
  let S : Finset (ℕ × G) := Sbase ∪ Spart
  let E : Finset (ℕ × G) :=
    (Finset.range (nParam p) ×ˢ (Finset.univ : Finset G)).filter (fun x => (x.1, x.2.1) ∉ Dgood)

  refine ⟨nParam p, h, S, E, hn30, hh_pos, ?_, ?_, ?_, ?_⟩
  · -- ∀ x ∈ S, x.1 < nParam p
    intro x hx
    rcases Finset.mem_union.mp hx with hb | hp0
    · obtain ⟨b, _, hv⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      have hb2 := b.2
      unfold baseline at hb2
      rcases Finset.mem_union.mp hb2 with h0 | hpara
      · have : b.1.1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp h0).1
        dsimp only; rw [this]; omega
      · obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hpara
        have : b.1.1 = j := (congrArg Prod.fst hjEq).symm
        dsimp only; rw [this]; exact (Finset.mem_Ico.mp hj).2
    · obtain ⟨y, _, hv⟩ := Finset.mem_biUnion.mp hp0
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mp (Finset.mem_product.mp (hpos_mem (ω y))).1
  · -- Coverage outside E
    intro d hd ⟨a, b2, vec⟩ hnotE
    have hDgood : (d, a) ∈ Dgood := by
      by_contra hng
      exact hnotE (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, Finset.mem_univ _⟩, hng⟩)
    let v_target : V := eV.symm vec
    have hD_int : isInterior q p d := (Finset.mem_filter.mp (hDgood_sub (d, a) hDgood).1).2
    have hb2_cases : b2 = 0 ∨ b2 = 1 := by
      fin_cases b2
      · left; rfl
      · right; rfl
    rcases hb2_cases with rfl | rfl
    · -- Even target (b2 = 0)
      have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_le
      have hp3 : 3 ≤ p := by
        have h3 : 3 ≤ 10 ^ 120 := by norm_num
        exact le_trans h3 hp120
      obtain ⟨b1, hb1, b2', hb2', h1d, h1a⟩ := interior_in_baseline_diff q p hq1 hp3 d a hD_int
      have hne : (⟨b1, hb1⟩ : BType) ≠ ⟨b2', hb2'⟩ := by
        intro heq
        have h1eq : b1.1 = b2'.1 := congrArg (fun x => x.1.1) heq
        have hd0 : d = 0 := by omega
        exact hD_int.2 (by rw [hd0]; exact dvd_zero p)
      have hmem_sup : v_target ∈ Psub ⟨b1, hb1⟩ ⊔ Psub ⟨b2', hb2'⟩ := by
        rw [hP_sup _ _ hne]; trivial
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Submodule.mem_sup.mp hmem_sup
      refine ⟨(b1.1, (b1.2, 0, eV v1)),
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨b1, hb1⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩⟩),
        (b2'.1, (b2'.2, 0, eV (-v2))),
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨b2', hb2'⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨-v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hv2⟩, rfl⟩⟩),
        h1d, ?_⟩
      refine Prod.ext h1a (Prod.ext (by change (0 : ZMod 2) - 0 = 0; decide) ?_)
      change eV v1 - eV (-v2) = vec
      rw [map_neg, sub_neg_eq_add, ← map_add, hv12]
      exact eV.apply_symm_apply vec
    · -- Odd target (b2 = 1)
      obtain ⟨⟨b, y⟩, hby_mem, hv_mem⟩ := hcover ⟨(d, a), hDgood⟩ v_target
      obtain ⟨vb, hvb, vy, hvy, hvby⟩ := Submodule.mem_sup.mp hv_mem
      have hm_ab := hM_ab ⟨(d, a), hDgood⟩ (b, y) hby_mem
      obtain ⟨hy_el, hwb⟩ := (Finset.mem_filter.mp hm_ab).2
      have hsp := (witB_spec p (d, a) (posOf (ω y)) hy_el).2
      rw [hwb] at hsp
      rcases hsp with ⟨h1d, h1a⟩ | ⟨h1d, h1a⟩
      · refine ⟨(b.1.1, (b.1.2, 0, eV vb)),
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨vb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩, rfl⟩⟩),
          ((posOf (ω y)).1, ((posOf (ω y)).2, 1, eV (-vy))),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨-vy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hvy⟩, rfl⟩⟩),
          h1d, ?_⟩
        refine Prod.ext h1a (Prod.ext (by change (0 : ZMod 2) - 1 = 1; decide) ?_)
        change eV vb - eV (-vy) = vec
        rw [map_neg, sub_neg_eq_add, ← map_add, hvby]
        exact eV.apply_symm_apply vec
      · refine ⟨((posOf (ω y)).1, ((posOf (ω y)).2, 1, eV vy)),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨vy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩, rfl⟩⟩),
          (b.1.1, (b.1.2, 0, eV (-vb))),
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨-vb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hvb⟩, rfl⟩⟩),
          h1d, ?_⟩
        refine Prod.ext h1a (Prod.ext (by change (1 : ZMod 2) - 0 = 1; decide) ?_)
        change eV vy - eV (-vb) = vec
        rw [map_neg, sub_neg_eq_add, ← map_add, add_comm vy vb, hvby]
        exact eV.apply_symm_apply vec
  · -- Normalized mark count bound: σ ≤ 1.70875
    have hcard_sub : ∀ (W : Submodule (ZMod q) V),
        (Finset.univ.filter (fun v : V => v ∈ W)).card = q ^ Module.finrank (ZMod q) W := by
      intro W
      rw [← Fintype.card_subtype (fun v : V => v ∈ W)]
      change Fintype.card W = q ^ Module.finrank (ZMod q) W
      rw [Fintype.card_congr (Module.finBasis (ZMod q) W).equivFun.toEquiv,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hSbase_card : Sbase.card ≤ (baseline p).card * q ^ h := by
      calc Sbase.card
          ≤ ∑ b : BType, ((Finset.univ.filter (fun v : V => v ∈ Psub b)).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ b : BType, (Finset.univ.filter (fun v : V => v ∈ Psub b)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ _b : BType, q ^ h := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hcard_sub (Psub b), hP_rank b]
        _ = (baseline p).card * q ^ h := by simp [BType]
    have hSpart_card : Spart.card ≤ kParam q p * q ^ (h - 1) := by
      calc Spart.card
          ≤ ∑ y : Fin (kParam q p), ((Finset.univ.filter (fun v : V => v ∈ Rsub y)).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ y : Fin (kParam q p), (Finset.univ.filter (fun v : V => v ∈ Rsub y)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ _y : Fin (kParam q p), q ^ (h - 1) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hcard_sub (Rsub y), hR_rank y]
        _ = kParam q p * q ^ (h - 1) := by simp
    have hS_le : S.card ≤ (p + (N - idxA) * mParam p + kTot * sParam p) * q ^ h := by
      have hk_mul : kParam q p * q ^ (h - 1) = (kTot * sParam p) * q ^ h := by
        have hqh : q ^ h = q * q ^ (h - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hh_pos, pow_succ']
        rw [hqh]; unfold kParam; ring
      have hb_le := baseline_card_le p
      calc S.card ≤ Sbase.card + Spart.card := Finset.card_union_le _ _
        _ ≤ (baseline p).card * q ^ h + kParam q p * q ^ (h - 1) := Nat.add_le_add hSbase_card hSpart_card
        _ ≤ (p + (N - idxA) * mParam p) * q ^ h + (kTot * sParam p) * q ^ h := by
            rw [hk_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hb_le) _
        _ = (p + (N - idxA) * mParam p + kTot * sParam p) * q ^ h := by ring
    have hcard_G : Fintype.card G = 2 * p * q ^ (2 * h) := by
      simp [G, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      ring
    have hden_sqrt : Real.sqrt ((nParam p : ℝ) * (Fintype.card G : ℝ)) =
        Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ)) * (q : ℝ) ^ h := by
      rw [hcard_G, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have hq2h : ((q : ℝ) ^ (2 * h)) = ((q : ℝ) ^ h) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hq2h, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring_nf
    have hq_r_pos : (0 : ℝ) < (q : ℝ) := by have := (Fact.out : q.Prime).pos; positivity
    have hp_r_pos : (0 : ℝ) < (p : ℝ) := by have := (Fact.out : p.Prime).pos; positivity
    have hn_r_pos : (0 : ℝ) < (nParam p : ℝ) := by
      have : 0 < nParam p := by omega
      positivity
    rw [hden_sqrt, div_le_iff₀ (by positivity)]
    have hS_r : (S.card : ℝ) ≤
        ((p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ)) * (q : ℝ) ^ h := by
      exact_mod_cast hS_le
    have hmain_sq : ((p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ)) ^ 2 ≤
        ((170875 : ℝ) / 100000) ^ 2 * (2 * (nParam p : ℝ) * (p : ℝ)) := by
      have hM_r : (M : ℝ) = 120 := by unfold M; norm_num
      have hMs_r : ((M * scale : ℕ) : ℝ) = 1200000 := by unfold M scale; norm_num
      have hp_le : (p : ℝ) ≤ 120 * (mParam p : ℝ) := by
        have hr : (p : ℝ) ≤ (M : ℝ) * (mParam p : ℝ) := by exact_mod_cast hm_bounds.1
        rwa [hM_r] at hr
      have hm_le : 120 * (mParam p : ℝ) ≤ (p : ℝ) + 1200000 := by
        have hr : (M : ℝ) * (mParam p : ℝ) ≤ (p : ℝ) + ((M * scale : ℕ) : ℝ) := by
          exact_mod_cast hm_bounds.2
        rwa [hM_r, hMs_r] at hr
      have hm_eq : (mParam p : ℝ) = 10000 * (sParam p : ℝ) := by
        unfold mParam scale; push_cast; ring
      have hn_eq : (nParam p : ℝ) = 420 * (mParam p : ℝ) := by
        unfold nParam N; push_cast; ring
      have hNidx : ((N - idxA : ℕ) : ℝ) = 270 := by unfold N idxA; norm_num
      have hkTot_r : (kTot : ℝ) = 1524873 := by unfold kTot; norm_num
      have hp_big : (10 ^ 120 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp120
      rw [hNidx, hkTot_r, hn_eq]
      exact sigma_sq_arith hp_big hp_le hm_le hm_eq
    have hmain : (p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ) ≤
        ((170875 : ℝ) / 100000) * Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ)) := by
      have hsq_rhs : (((170875 : ℝ) / 100000) * Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ))) ^ 2 =
          ((170875 : ℝ) / 100000) ^ 2 * (2 * (nParam p : ℝ) * (p : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [Real.sqrt_nonneg (2 * (nParam p : ℝ) * (p : ℝ)), hsq_rhs, hmain_sq]
    calc (S.card : ℝ)
        ≤ ((p : ℝ) + ((N - idxA : ℕ) : ℝ) * (mParam p : ℝ) + (kTot : ℝ) * (sParam p : ℝ)) * (q : ℝ) ^ h := hS_r
      _ ≤ (((170875 : ℝ) / 100000) * Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ))) * (q : ℝ) ^ h := by gcongr
      _ = (170875 : ℝ) / 100000 * (Real.sqrt (2 * (nParam p : ℝ) * (p : ℝ)) * (q : ℝ) ^ h) := by ring
  · -- Exceptional target fraction bound: δ ≤ 10^(-20)
    let G2 := ZMod 2 × (Fin (2 * h) → ZMod q)
    let fLift : (ℕ × ZMod p) × G2 → ℕ × G := fun x => (x.1.1, (x.1.2, x.2))
    have hfLift_inj : Function.Injective fLift := by
      intro ⟨⟨d1, a1⟩, g1⟩ ⟨⟨d2, a2⟩, g2⟩ hEq
      have hd : d1 = d2 := congrArg Prod.fst hEq
      have ha : a1 = a2 := congrArg (fun x => x.2.1) hEq
      have hg : g1 = g2 := congrArg (fun x => x.2.2) hEq
      exact Prod.ext (Prod.ext hd ha) hg
    have hE_eq_img : E = ((allTargets p \ Dgood) ×ˢ (Finset.univ : Finset G2)).image fLift := by
      ext ⟨d, a, g2⟩
      simp only [E, allTargets, fLift, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨hd, hnd⟩
        exact ⟨((d, a), g2), ⟨hd, hnd⟩, rfl⟩
      · rintro ⟨⟨⟨d', a'⟩, g2'⟩, ⟨hd', hnd'⟩, hEq⟩
        have h1 : d' = d := congrArg Prod.fst hEq
        have h2 : a' = a := congrArg (fun x => x.2.1) hEq
        subst h1; subst h2
        exact ⟨hd', hnd'⟩
    have hE_card : E.card = (allTargets p \ Dgood).card * Fintype.card G2 := by
      rw [hE_eq_img, Finset.card_image_of_injective _ hfLift_inj, Finset.card_product, Finset.card_univ]
    have hG_card : Fintype.card G = p * Fintype.card G2 := by
      change Fintype.card (ZMod p × G2) = p * Fintype.card G2
      rw [Fintype.card_prod, ZMod.card]
    have hG2_pos : (0 : ℝ) < (Fintype.card G2 : ℝ) := by
      have : 0 < Fintype.card G2 := Fintype.card_pos
      exact_mod_cast this
    have hp_r_pos : (0 : ℝ) < (p : ℝ) := by have := (Fact.out : p.Prime).pos; positivity
    have hn_r_pos : (0 : ℝ) < (nParam p : ℝ) := by
      have : 0 < nParam p := by omega
      positivity
    rw [hE_card, hG_card]
    push_cast
    have hcancel :
        ((allTargets p \ Dgood).card : ℝ) * (Fintype.card G2 : ℝ) /
            ((nParam p : ℝ) * ((p : ℝ) * (Fintype.card G2 : ℝ))) =
          ((allTargets p \ Dgood).card : ℝ) / ((nParam p : ℝ) * (p : ℝ)) := by
      field_simp [hG2_pos.ne']
    rw [hcancel, div_le_iff₀ (by positivity)]
    calc ((allTargets p \ Dgood).card : ℝ)
        ≤ ((nParam p : ℝ) * (p : ℝ)) / ((10 ^ 20 : ℕ) : ℝ) := hbad_le
      _ = (1 : ℝ) / ((10 ^ 20 : ℕ) : ℝ) * ((nParam p : ℝ) * (p : ℝ)) := by ring

end SparseRulers.SamplingMain
