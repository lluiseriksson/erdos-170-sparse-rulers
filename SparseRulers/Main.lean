import SparseRulers.SamplingMain
import SparseRulers.Patching
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Main Theorem: Strict Improvement on Erdős Problem #170 (`25 |A|² ≤ 73 N`)

Combines:
1. `SamplingMain.parabola_labeled_set` (LP certificate at `R = 7/2, a = 5/4, M = 120`,
   probabilistic parabola sampling, and simultaneous hyperplane cover giving `σ ≤ 1.70875`
   and `δ ≤ 10^(-20)`).
2. Iterated cyclic coordinate folding (`Patching.fold_cyclic_coord`) removing
   `Fin (2 * h) → ZMod q`, `ZMod 2`, and `ZMod p` while preserving `σ ≤ 1.70876` and `δ ≤ 10^(-18)`.
3. Erdős–Gál exceptional-band patching (`Patching.patch_exceptional_distances`), yielding
   for every `L : ℕ` a complete restricted sparse ruler `A ⊆ {0, …, N}` with `N > L` and
   `25 * A.card ^ 2 ≤ 73 * N` (i.e., `|A|² / N ≤ 73 / 25 = 2.920 < 3`).
-/

noncomputable section

open scoped BigOperators
open SparseRulers.CarryFolding SparseRulers.Patching SparseRulers.SamplingMain

namespace SparseRulers

/-- Elementary bound `(1 + x) ^ m ≤ 1 + 2 * m * x` whenever `0 ≤ x` and `m * x ≤ 1 / 2`. -/
private lemma one_add_pow_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, (m : ℝ) * x ≤ 1 / 2 → (1 + x) ^ m ≤ 1 + 2 * (m : ℝ) * x := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hmx
    have hmx_prev : (m : ℝ) * x ≤ 1 / 2 := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      nlinarith
    have hih := ih hmx_prev
    have hstep : (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := pow_succ (1 + x) m
    rw [hstep]
    have h1 : (1 + x) ^ m * (1 + x) ≤ (1 + 2 * (m : ℝ) * x) * (1 + x) := by
      gcongr
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (sq_nonneg x)]

/-- Transport a labeled mark set `(S, E)` along an additive group equivalence `e : G1 ≃+ G2`. -/
private lemma transport_labeled_equiv
    {G1 G2 : Type*} [AddCommGroup G1] [Fintype G1] [DecidableEq G1]
    [AddCommGroup G2] [Fintype G2] [DecidableEq G2]
    (e : G1 ≃+ G2) (n : ℕ) (S E : Finset (ℕ × G1))
    (hS_lt : ∀ x ∈ S, x.1 < n)
    (hE_cov : ∀ d < n, ∀ g : G1, (d, g) ∉ E → IsMeasured S d g) :
    ∃ (S' E' : Finset (ℕ × G2)),
      (∀ x ∈ S', x.1 < n) ∧
      (∀ d < n, ∀ g : G2, (d, g) ∉ E' → IsMeasured S' d g) ∧
      S'.card = S.card ∧
      E'.card = E.card ∧
      Fintype.card G2 = Fintype.card G1 := by
  let f : ℕ × G1 → ℕ × G2 := fun p => (p.1, e p.2)
  have hf_inj : Function.Injective f := fun ⟨a1, g1⟩ ⟨a2, g2⟩ hEq => by
    simp only [f, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (e.injective hEq.2)
  refine ⟨S.image f, E.image f, ?_, ?_,
    Finset.card_image_of_injective _ hf_inj,
    Finset.card_image_of_injective _ hf_inj,
    (Fintype.card_congr e.toEquiv).symm⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hS_lt p hp
  · intro d hd g hnotE'
    have hnotE : (d, e.symm g) ∉ E := by
      intro hmem
      apply hnotE'
      exact Finset.mem_image.mpr ⟨(d, e.symm g), hmem, by simp [f]⟩
    obtain ⟨x1, hx1, x2, hx2, h1, h2⟩ := hE_cov d hd (e.symm g) hnotE
    refine ⟨f x1, Finset.mem_image_of_mem f hx1, f x2, Finset.mem_image_of_mem f hx2, h1, ?_⟩
    change e x1.2 - e x2.2 = g
    rw [← map_sub, h2, e.apply_symm_apply]

/-- Additive equivalence peeling off coordinate `0` of `Fin (m + 1) → ZMod q`. -/
private def peelVecEquiv (G' : Type*) [AddCommGroup G'] (m q : ℕ) :
    G' × (Fin (m + 1) → ZMod q) ≃+ (G' × (Fin m → ZMod q)) × ZMod q where
  toFun p := ((p.1, fun i => p.2 i.succ), p.2 0)
  invFun p := (p.1.1, Fin.cons p.2 p.1.2)
  left_inv p := by
    ext
    · rfl
    · refine Fin.cases ?_ ?_ ‹_›
      · simp
      · intro i; simp
  right_inv p := by
    ext
    · rfl
    · simp
    · simp
  map_add' p1 p2 := by
    ext <;> rfl

/-- Iterated cyclic coordinate folding removing `Fin m → ZMod q` (`q ≥ 2`). -/
private theorem fold_vec_zmod
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∀ (m : ℕ) {G' : Type*} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
      (n : ℕ) (hn : 2 ≤ n)
      (S E : Finset (ℕ × (G' × (Fin m → ZMod q))))
      (hS_lt : ∀ x ∈ S, x.1 < n)
      (hE_cov : ∀ d < n, ∀ g : G' × (Fin m → ZMod q), (d, g) ∉ E → IsMeasured S d g)
      (η : ℝ) (hη : 0 < η),
    ∃ (n' : ℕ) (S' E' : Finset (ℕ × G')),
      2 ^ m * n ≤ n' ∧
      (∀ x ∈ S', x.1 < n') ∧
      (∀ d < n', ∀ g : G', (d, g) ∉ E' → IsMeasured S' d g) ∧
      ((S'.card : ℝ) / Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (1 + η) ^ m *
          ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × (Fin m → ZMod q)) : ℝ)))) ∧
      ((E'.card : ℝ) / ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (E.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × (Fin m → ZMod q)) : ℝ)) +
          (m : ℝ) * η + (2 - 2 / (2 : ℝ) ^ m) / (n : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro G' _ _ _ n hn S E hS_lt hE_cov η hη
    let e0 : G' × (Fin 0 → ZMod q) ≃+ G' :=
      { toFun := Prod.fst
        invFun := fun g => (g, Fin.elim0)
        left_inv := fun ⟨g, v⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    obtain ⟨S', E', hlt', hcov', hSc, hEc, hGc⟩ :=
      transport_labeled_equiv e0 n S E hS_lt hE_cov
    refine ⟨n, S', E', by simp, hlt', hcov', ?_, ?_⟩
    · rw [hSc, hGc]; simp
    · rw [hEc, hGc]; simp
  | succ m ih =>
    intro G' _ _ _ n hn S E hS_lt hE_cov η hη
    -- Peel one ZMod q coordinate using peelVecEquiv
    let ePeel := peelVecEquiv G' m q
    obtain ⟨S0, E0, hS0_lt, hE0_cov, hS0c, hE0c, hG0c⟩ :=
      transport_labeled_equiv ePeel n S E hS_lt hE_cov
    -- Fold the peeled ZMod q coordinate
    obtain ⟨n1, S1, E1, hn1_ge, hS1_lt, hE1_cov, hσ1, hδ1⟩ :=
      fold_cyclic_coord n q hn hq S0 hS0_lt E0
        (fun d hd g s hnot => hE0_cov d hd (g, s) hnot) η hη
    -- Apply induction hypothesis to fold the remaining Fin m → ZMod q
    have hn1_ge2 : 2 ≤ n1 := by omega
    obtain ⟨n', S', E', hn'_ge, hS'_lt, hE'_cov, hσ', hδ'⟩ :=
      ih n1 hn1_ge2 S1 E1 hS1_lt hE1_cov η hη
    refine ⟨n', S', E', ?_, hS'_lt, hE'_cov, ?_, ?_⟩
    · calc 2 ^ (m + 1) * n = 2 ^ m * (2 * n) := by rw [pow_succ]; ring
        _ ≤ 2 ^ m * n1 := Nat.mul_le_mul_left _ hn1_ge
        _ ≤ n' := hn'_ge
    · have h1η_nn : (0 : ℝ) ≤ (1 + η) ^ m := by positivity
      calc (S'.card : ℝ) / Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ))
          ≤ (1 + η) ^ m * ((S1.card : ℝ) / Real.sqrt ((n1 : ℝ) * (Fintype.card (G' × (Fin m → ZMod q)) : ℝ))) := hσ'
        _ ≤ (1 + η) ^ m * ((1 + η) * ((S0.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card ((G' × (Fin m → ZMod q)) × ZMod q) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hσ1 h1η_nn
        _ = (1 + η) ^ (m + 1) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × (Fin (m + 1) → ZMod q)) : ℝ))) := by
            rw [hS0c, hG0c, pow_succ]; ring
    · have hgeo_nn : (0 : ℝ) ≤ 2 - 2 / (2 : ℝ) ^ m := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hdiv : 2 / (2 : ℝ) ^ m ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hn1_r : 2 * (n : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn1_ge
      have hdiv_n1 : (2 - 2 / (2 : ℝ) ^ m) / (n1 : ℝ) ≤ (2 - 2 / (2 : ℝ) ^ m) / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hgeo_nn (by positivity) hn1_r
      have hgeo_step : 1 / (n : ℝ) + (2 - 2 / (2 : ℝ) ^ m) / (2 * (n : ℝ)) =
          (2 - 2 / (2 : ℝ) ^ (m + 1)) / (n : ℝ) := by
        rw [pow_succ]
        field_simp [show (n : ℝ) ≠ 0 by positivity, show ((2 : ℝ) ^ m) ≠ 0 by positivity]
        ring
      have hcast_m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hE0c, hG0c] at hδ1
      rw [hcast_m]
      linarith

/-- **Main Theorem (Erdős Problem #170 — Strict Improvement `73 / 25 = 2.920 < 3`):**
For every `L : ℕ`, there exist `N > L` and a complete restricted sparse ruler
`A ⊆ {0, …, N}` with `25 * A.card ^ 2 ≤ 73 * N`. -/
theorem restricted_rulers_73_25 :
    ∀ L : ℕ, ∃ N > L, ∃ A : Finset ℕ,
      IsCompleteRestrictedRuler N A ∧ 25 * A.card ^ 2 ≤ 73 * N := by
  intro L
  -- Step 1: Pick primes q ≥ 10^40 and p ≥ 10^40 * q^2
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (10 ^ 40)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (10 ^ 40 * q ^ 2)
  haveI : Fact q.Prime := ⟨hq_prime⟩
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : NeZero q := ⟨hq_prime.ne_zero⟩
  haveI : NeZero p := ⟨hp_prime.ne_zero⟩
  -- Step 2: Obtain the labeled parabola + hyperplane-cover set from Section 2
  obtain ⟨n0, h, S0, E0, hn0_ge, hh_pos, hS0_lt, hE0_cov, hσ0, hδ0⟩ :=
    parabola_labeled_set q p hq_ge hp_ge
  -- Step 3: Reassociate ZMod p × (ZMod 2 × (Fin (2 * h) → ZMod q)) ≃+ (ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)
  let eAssoc : (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) ≃+
      ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) :=
    { toFun := fun ⟨a, b, v⟩ => ((a, b), v)
      invFun := fun ⟨⟨a, b⟩, v⟩ => (a, b, v)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Sa, Ea, hSa_lt, hEa_cov, hSac, hEac, hGac⟩ :=
    transport_labeled_equiv eAssoc n0 S0 E0 hS0_lt hE0_cov
  -- Step 4: Fold Fin (2 * h) → ZMod q, then ZMod 2, then ZMod p with per-step η = 1 / (10^20 * (2 * h + 10))
  let η : ℝ := 1 / ((10 : ℝ) ^ 20 * (2 * (h : ℝ) + 10))
  have hη_pos : 0 < η := by positivity
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hn0_ge2 : 2 ≤ n0 := by omega
  obtain ⟨n1, S1, E1, hn1_ge, hS1_lt, hE1_cov, hσ1, hδ1⟩ :=
    fold_vec_zmod q hq_ge2 (2 * h) n0 hn0_ge2 Sa Ea hSa_lt hEa_cov η hη_pos
  have hn1_ge_n0 : n0 ≤ n1 := by
    have : 1 ≤ 2 ^ (2 * h) := Nat.one_le_pow _ _ (by norm_num)
    calc n0 = 1 * n0 := by ring
      _ ≤ 2 ^ (2 * h) * n0 := Nat.mul_le_mul_right _ this
      _ ≤ n1 := hn1_ge
  have hn1_ge2 : 2 ≤ n1 := by omega
  -- Fold ZMod 2
  obtain ⟨n2, S2, E2, hn2_ge, hS2_lt, hE2_cov, hσ2, hδ2⟩ :=
    fold_cyclic_coord n1 2 hn1_ge2 (by omega) S1 hS1_lt E1
      (fun d hd g s hnot => hE1_cov d hd (g, s) hnot) η hη_pos
  have hn2_ge_n0 : n0 ≤ n2 := by omega
  have hn2_ge2 : 2 ≤ n2 := by omega
  -- Transport ZMod p ≃+ Unit × ZMod p and fold ZMod p
  let eUnit : ZMod p ≃+ Unit × ZMod p :=
    { toFun := fun a => ((), a)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨S2u, E2u, hS2u_lt, hE2u_cov, hS2uc, hE2uc, hG2uc⟩ :=
    transport_labeled_equiv eUnit n2 S2 E2 hS2_lt hE2_cov
  obtain ⟨n3, S3, E3, hn3_ge, hS3_lt, hE3_cov, hσ3, hδ3⟩ :=
    fold_cyclic_coord n2 p hn2_ge2 hp_ge2 S2u hS2u_lt E2u
      (fun d hd g s hnot => hE2u_cov d hd (g, s) hnot) η hη_pos
  have hn3_ge30 : 10 ^ 30 ≤ n3 := by omega
  -- Step 5: Project S3, E3 : Finset (ℕ × Unit) down to Finset ℕ
  let S' : Finset ℕ := S3.image Prod.fst
  let E' : Finset ℕ := E3.image Prod.fst
  have hfst_inj : Function.Injective (Prod.fst : ℕ × Unit → ℕ) := fun ⟨a1, ⟨⟩⟩ ⟨a2, ⟨⟩⟩ hEq => by
    simp only at hEq; exact Prod.ext hEq rfl
  have hS'_card : S'.card = S3.card := Finset.card_image_of_injective _ hfst_inj
  have hE'_card : E'.card = E3.card := Finset.card_image_of_injective _ hfst_inj
  have hS'_lt : ∀ x ∈ S', x < n3 := by
    intro x hx
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hx
    exact hS3_lt p0 hp0
  have hE'_cov : ∀ d < n3, d ∉ E' → ∃ x ∈ S', ∃ y ∈ S', y + d = x := by
    intro d hd hnotE'
    have hnotE3 : (d, ()) ∉ E3 := fun hmem =>
      hnotE' (Finset.mem_image.mpr ⟨(d, ()), hmem, rfl⟩)
    obtain ⟨x1, hx1, x2, hx2, hdiff, _⟩ := hE3_cov d hd () hnotE3
    exact ⟨x1.1, Finset.mem_image_of_mem _ hx1, x2.1, Finset.mem_image_of_mem _ hx2, hdiff⟩
  -- Step 6: Bound σ' ≤ 1.70876 and δ' ≤ 10^(-18)
  have hmh_bound : ((2 * h + 2 : ℕ) : ℝ) * η ≤ 1 / (10 : ℝ) ^ 20 := by
    have hcast : ((2 * h + 2 : ℕ) : ℝ) = 2 * (h : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    unfold η
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ (h : ℝ) := by positivity
    nlinarith
  have hpow_le : (1 + η) ^ (2 * h + 2) ≤ 1 + 2 / (10 : ℝ) ^ 20 := by
    have h1 := one_add_pow_le_one_add_two_mul hη_pos.le (2 * h + 2) (by linarith)
    linarith
  have hσ'_le : (S'.card : ℝ) / Real.sqrt (n3 : ℝ) ≤ (170876 : ℝ) / 100000 := by
    have hunit_card : (Fintype.card Unit : ℝ) = 1 := by simp
    have hσ3_eq : (S'.card : ℝ) / Real.sqrt (n3 : ℝ) =
        (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) := by
      rw [hS'_card, hunit_card, mul_one]
    rw [hσ3_eq]
    have hσ0_a : (Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        (170875 : ℝ) / 100000 := by
      rw [hSac, hGac]; exact hσ0
    have hσ2u : (S2u.card : ℝ) / Real.sqrt ((n2 : ℝ) * (Fintype.card (Unit × ZMod p) : ℝ)) =
        (S2.card : ℝ) / Real.sqrt ((n2 : ℝ) * (Fintype.card (ZMod p) : ℝ)) := by
      rw [hS2uc, hG2uc]
    have hchain : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
        (1 + η) ^ (2 * h + 2) *
          ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))) := by
      have h1η_nn : (0 : ℝ) ≤ 1 + η := by positivity
      have h1η2_nn : (0 : ℝ) ≤ (1 + η) ^ 2 := by positivity
      have hstep3 : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
          (1 + η) * ((S2.card : ℝ) / Real.sqrt ((n2 : ℝ) * (Fintype.card (ZMod p) : ℝ))) := by
        rw [← hσ2u]; exact hσ3
      have hstep2 : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
          (1 + η) * ((1 + η) * ((S1.card : ℝ) / Real.sqrt ((n1 : ℝ) * (Fintype.card (ZMod p × ZMod 2) : ℝ)))) :=
        hstep3.trans (mul_le_mul_of_nonneg_left hσ2 h1η_nn)
      have hstep1 : (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ)) ≤
          (1 + η) * ((1 + η) * ((1 + η) ^ (2 * h) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))))) :=
        hstep2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ1 h1η_nn) h1η_nn)
      have hpow_eq : (1 + η) * ((1 + η) * (1 + η) ^ (2 * h)) = (1 + η) ^ (2 * h + 2) := by
        rw [pow_succ, pow_succ]; ring
      linarith [show (1 + η) * ((1 + η) * ((1 + η) ^ (2 * h) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))))) =
          (1 + η) ^ (2 * h + 2) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))) by
        rw [← hpow_eq]; ring]
    have hnn_sa : 0 ≤ (Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ)) := by
      positivity
    calc (S3.card : ℝ) / Real.sqrt ((n3 : ℝ) * (Fintype.card Unit : ℝ))
        ≤ (1 + η) ^ (2 * h + 2) *
            ((Sa.card : ℝ) / Real.sqrt ((n0 : ℝ) * (Fintype.card ((ZMod p × ZMod 2) × (Fin (2 * h) → ZMod q)) : ℝ))) := hchain
      _ ≤ (1 + 2 / (10 : ℝ) ^ 20) * ((170875 : ℝ) / 100000) := by gcongr
      _ ≤ (170876 : ℝ) / 100000 := by norm_num
  have hδ'_le : (E'.card : ℝ) / (n3 : ℝ) ≤ 1 / (10 : ℝ) ^ 18 := by
    have hunit_card : (Fintype.card Unit : ℝ) = 1 := by simp
    have hδ3_eq : (E'.card : ℝ) / (n3 : ℝ) =
        (E3.card : ℝ) / ((n3 : ℝ) * (Fintype.card Unit : ℝ)) := by
      rw [hE'_card, hunit_card, mul_one]
    rw [hδ3_eq]
    rw [hEac, hGac] at hδ1
    rw [hE2uc, hG2uc] at hδ3
    have hδ0' : (E0.card : ℝ) / ((n0 : ℝ) * (Fintype.card (ZMod p × ZMod 2 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        1 / (10 : ℝ) ^ 20 := by
      simpa using hδ0
    have hn0_r : (10 : ℝ) ^ 30 ≤ (n0 : ℝ) := by exact_mod_cast hn0_ge
    have hn1_r : (10 : ℝ) ^ 30 ≤ (n1 : ℝ) := by exact_mod_cast le_trans hn0_ge hn1_ge_n0
    have hn2_r : (10 : ℝ) ^ 30 ≤ (n2 : ℝ) := by exact_mod_cast le_trans hn0_ge hn2_ge_n0
    have hgeo_le : (2 - 2 / (2 : ℝ) ^ (2 * h)) / (n0 : ℝ) ≤ 2 / (10 : ℝ) ^ 30 := by
      have h1 : 2 - 2 / (2 : ℝ) ^ (2 * h) ≤ 2 := by
        have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (2 * h) := by positivity
        linarith
      calc (2 - 2 / (2 : ℝ) ^ (2 * h)) / (n0 : ℝ)
          ≤ 2 / (n0 : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ 2 / (10 : ℝ) ^ 30 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hn0_r
    have h1n1 : 1 / (n1 : ℝ) ≤ 1 / (10 : ℝ) ^ 30 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hn1_r
    have h1n2 : 1 / (n2 : ℝ) ≤ 1 / (10 : ℝ) ^ 30 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hn2_r
    have hsum_η : ((2 * h : ℕ) : ℝ) * η + η + η = ((2 * h + 2 : ℕ) : ℝ) * η := by
      push_cast; ring
    linarith
  -- Step 7: Apply Erdős–Gál exceptional-band patching with γ = 10^(-6)
  obtain ⟨N, A, hN_gt_L, hN1_ge, hRuler, hA_bound⟩ :=
    patch_exceptional_distances n3 (by omega) S' E' hS'_lt hE'_cov L (1 / (10 : ℝ) ^ 6) (by positivity)
  refine ⟨N, hN_gt_L, A, hRuler, ?_⟩
  -- Step 8: Deduce 25 * A.card ^ 2 ≤ 73 * N from |A| / √(N + 1) ≤ 1.70877 and N + 1 ≥ 10^30
  have hn3_r : (10 : ℝ) ^ 30 ≤ (n3 : ℝ) := by exact_mod_cast hn3_ge30
  have h1n3 : 1 / (n3 : ℝ) ≤ 1 / (10 : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hn3_r
  have hrad_le : 2 * ((E'.card : ℝ) / (n3 : ℝ)) + 1 / (n3 : ℝ) ≤ (2 / (10 : ℝ) ^ 9) ^ 2 := by
    have : (2 / (10 : ℝ) ^ 9) ^ 2 = 4 / (10 : ℝ) ^ 18 := by norm_num
    rw [this]; linarith
  have hsqrt_le : Real.sqrt (2 * ((E'.card : ℝ) / (n3 : ℝ)) + 1 / (n3 : ℝ)) ≤ 2 / (10 : ℝ) ^ 9 := by
    calc Real.sqrt (2 * ((E'.card : ℝ) / (n3 : ℝ)) + 1 / (n3 : ℝ))
        ≤ Real.sqrt ((2 / (10 : ℝ) ^ 9) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = 2 / (10 : ℝ) ^ 9 := Real.sqrt_sq (by positivity)
  have hratio_le : (A.card : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ (170877 : ℝ) / 100000 := by
    have h1 : (1 + 1 / (10 : ℝ) ^ 6) * ((S'.card : ℝ) / Real.sqrt (n3 : ℝ)) ≤
        (1 + 1 / (10 : ℝ) ^ 6) * ((170876 : ℝ) / 100000) := by gcongr
    have h2 : (1 + 1 / (10 : ℝ) ^ 6) * ((170876 : ℝ) / 100000) + 6 * (2 / (10 : ℝ) ^ 9) ≤
        (170877 : ℝ) / 100000 := by norm_num
    linarith
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hA_le : (A.card : ℝ) ≤ ((170877 : ℝ) / 100000) * Real.sqrt ((N + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hN1_pos)).mp hratio_le
  have hA_sq : (A.card : ℝ) ^ 2 ≤ ((170877 : ℝ) / 100000) ^ 2 * ((N + 1 : ℕ) : ℝ) := by
    have hsq := sq_le_sq' (by linarith [show (0 : ℝ) ≤ (A.card : ℝ) by positivity]) hA_le
    rwa [mul_pow, Real.sq_sqrt hN1_pos.le] at hsq
  have hN_ge : (10 ^ 29 : ℝ) ≤ (N : ℝ) := by
    have : 10 ^ 30 ≤ N + 1 := le_trans hn3_ge30 hN1_ge
    have : 10 ^ 29 ≤ N := by omega
    exact_mod_cast this
  have hcastN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcastN1] at hA_sq
  have hfinal_r : (25 : ℝ) * (A.card : ℝ) ^ 2 ≤ 73 * (N : ℝ) := by
    have hcoeff : (25 : ℝ) * ((170877 : ℝ) / 100000) ^ 2 ≤ 73 - 1 / 1000 := by norm_num
    nlinarith only [hA_sq, hN_ge, hcoeff]
  exact_mod_cast hfinal_r

end SparseRulers
