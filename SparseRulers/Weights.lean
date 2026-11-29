import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SparseRulers.Weights

def M : ℕ := 120
def N : ℕ := 420
def idxA : ℕ := 150
def scale : ℕ := 10000
def c0 : ℕ := 5451
def extraCoeff : ℕ := M * c0
def sumW : ℕ := 870753
def kTot : ℕ := 1524873
def wMax : ℕ := 4552
def minLHS : ℕ := 1200296

def bIndicator (j : ℤ) : ℕ := if (idxA : ℤ) ≤ j ∧ j < (N : ℤ) then 1 else 0

def wChunks : List (List ℕ) := [
  [1997, 2008, 2020, 2031, 2042, 2054, 2065, 2076, 2087, 2098, 2109, 2120, 2131, 2142, 2153, 2163, 2174, 2185, 2195, 2206],
  [2216, 2226, 2236, 2247, 2257, 2267, 2277, 2287, 2296, 2306, 2316, 2325, 2335, 2344, 2353, 2362, 2371, 2380, 2389, 2398],
  [2406, 2415, 2423, 2432, 2440, 2448, 2456, 2464, 2471, 2479, 2486, 2494, 2501, 2508, 2515, 2522, 2528, 2535, 2541, 2548],
  [2554, 2560, 2565, 2571, 2577, 2582, 2587, 2592, 2597, 2602, 2606, 2611, 2615, 2619, 2623, 2627, 2630, 2634, 2637, 2641],
  [2644, 2647, 2649, 2652, 2655, 2658, 2662, 2665, 2669, 2673, 2676, 2680, 2685, 2689, 2693, 2698, 2703, 2708, 2713, 2718],
  [2724, 2729, 2735, 2741, 2747, 2753, 2760, 2767, 2773, 2780, 2788, 2795, 2803, 2810, 2818, 2827, 2835, 2843, 2852, 2861],
  [2870, 2879, 2889, 2898, 2907, 2917, 2927, 2936, 2946, 2956, 2966, 2976, 2986, 2997, 3007, 3017, 3028, 3039, 3049, 3060],
  [3071, 3082, 3093, 3104, 3116, 3127, 3138, 3150, 3161, 3173, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 66, 98, 131, 164, 198, 231],
  [265, 299, 332, 367, 401, 435, 470, 504, 539, 574, 609, 645, 680, 716, 752, 787, 824, 860, 896, 933],
  [969, 1006, 1043, 1080, 1117, 1155, 1192, 1230, 1268, 1306, 1332, 1358, 1385, 1411, 1437, 1463, 1489, 1514, 1540, 1566],
  [1591, 1617, 1642, 1667, 1692, 1717, 1742, 1767, 1792, 1817, 1841, 1866, 1890, 1915, 1939, 1963, 1987, 2011, 2035, 2059],
  [2083, 2107, 2131, 2154, 2178, 2201, 2225, 2248, 2271, 2295, 2318, 2341, 2364, 2387, 2410, 2433, 2456, 2478, 2501, 2524],
  [2546, 2569, 2592, 2614, 2637, 2659, 2681, 2704, 2726, 2748, 2771, 2793, 2815, 2837, 2859, 2882, 2904, 2926, 2948, 2970],
  [2992, 3014, 3036, 3058, 3080, 3101, 3123, 3145, 3167, 3188, 3210, 3232, 3253, 3275, 3296, 3318, 3339, 3361, 3382, 3403],
  [3425, 3446, 3467, 3488, 3509, 3530, 3551, 3572, 3592, 3613, 3634, 3654, 3675, 3695, 3716, 3736, 3756, 3777, 3797, 3817],
  [3837, 3857, 3876, 3896, 3916, 3935, 3955, 3974, 3994, 4013, 4032, 4051, 4070, 4089, 4108, 4127, 4146, 4164, 4183, 4202],
  [4220, 4238, 4256, 4274, 4293, 4310, 4328, 4346, 4364, 4381, 4399, 4416, 4433, 4451, 4468, 4485, 4502, 4519, 4535, 4552]
]
def pChunks : List (List ℕ) := [
  [0, 1997, 4005, 6025, 8056, 10098, 12152, 14217, 16293, 18380, 20478, 22587, 24707, 26838, 28980, 31133, 33296, 35470, 37655, 39850],
  [42056, 44272, 46498, 48734, 50981, 53238, 55505, 57782, 60069, 62365, 64671, 66987, 69312, 71647, 73991, 76344, 78706, 81077, 83457, 85846],
  [88244, 90650, 93065, 95488, 97920, 100360, 102808, 105264, 107728, 110199, 112678, 115164, 117658, 120159, 122667, 125182, 127704, 130232, 132767, 135308],
  [137856, 140410, 142970, 145535, 148106, 150683, 153265, 155852, 158444, 161041, 163643, 166249, 168860, 171475, 174094, 176717, 179344, 181974, 184608, 187245],
  [189886, 192530, 195177, 197826, 200478, 203133, 205791, 208453, 211118, 213787, 216460, 219136, 221816, 224501, 227190, 229883, 232581, 235284, 237992, 240705],
  [243423, 246147, 248876, 251611, 254352, 257099, 259852, 262612, 265379, 268152, 270932, 273720, 276515, 279318, 282128, 284946, 287773, 290608, 293451, 296303],
  [299164, 302034, 304913, 307802, 310700, 313607, 316524, 319451, 322387, 325333, 328289, 331255, 334231, 337217, 340214, 343221, 346238, 349266, 352305, 355354],
  [358414, 361485, 364567, 367660, 370764, 373880, 377007, 380145, 383295, 386456, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629],
  [389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389629, 389662, 389728, 389826, 389957, 390121, 390319],
  [390550, 390815, 391114, 391446, 391813, 392214, 392649, 393119, 393623, 394162, 394736, 395345, 395990, 396670, 397386, 398138, 398925, 399749, 400609, 401505],
  [402438, 403407, 404413, 405456, 406536, 407653, 408808, 410000, 411230, 412498, 413804, 415136, 416494, 417879, 419290, 420727, 422190, 423679, 425193, 426733],
  [428299, 429890, 431507, 433149, 434816, 436508, 438225, 439967, 441734, 443526, 445343, 447184, 449050, 450940, 452855, 454794, 456757, 458744, 460755, 462790],
  [464849, 466932, 469039, 471170, 473324, 475502, 477703, 479928, 482176, 484447, 486742, 489060, 491401, 493765, 496152, 498562, 500995, 503451, 505929, 508430],
  [510954, 513500, 516069, 518661, 521275, 523912, 526571, 529252, 531956, 534682, 537430, 540201, 542994, 545809, 548646, 551505, 554387, 557291, 560217, 563165],
  [566135, 569127, 572141, 575177, 578235, 581315, 584416, 587539, 590684, 593851, 597039, 600249, 603481, 606734, 610009, 613305, 616623, 619962, 623323, 626705],
  [630108, 633533, 636979, 640446, 643934, 647443, 650973, 654524, 658096, 661688, 665301, 668935, 672589, 676264, 679959, 683675, 687411, 691167, 694944, 698741],
  [702558, 706395, 710252, 714128, 718024, 721940, 725875, 729830, 733804, 737798, 741811, 745843, 749894, 753964, 758053, 762161, 766288, 770434, 774598, 778781],
  [782983, 787203, 791441, 795697, 799971, 804264, 808574, 812902, 817248, 821612, 825993, 830392, 834808, 839241, 843692, 848160, 852645, 857147, 861666, 866201],
  [870753]
]

def get20 (cs : List (List ℕ)) (i : ℕ) : ℕ := (cs.getD (i / 20) []).getD (i % 20) 0
def w (i : ℕ) : ℕ := get20 wChunks i
def pref (k : ℕ) : ℕ := get20 pChunks k

def Sfast (e i : ℕ) : ℕ :=
  let hi1 := N - (i + e)
  let lo1 := min hi1 (idxA - (i + e))
  let lo2 := min N (idxA + i + e)
  (pref hi1 - pref lo1) + (pref N - pref lo2)

def S (e i : ℕ) : ℕ :=
  (Finset.range N).sum fun j =>
    w j * (bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ)) + bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ)))

def lhsFast (e i : ℕ) : ℕ := M * (w i + (if idxA ≤ i ∧ i < N then c0 else 0)) + Sfast e i
def lhs (e i : ℕ) : ℕ := M * (w i + c0 * bIndicator (i : ℤ)) + S e i

def check20 (P : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => P (base + j) && check20 P base j

theorem check20_ok {P : ℕ → Bool} {base m : ℕ} (h : check20 P base m = true) :
    ∀ j < m, P (base + j) = true := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    simp only [check20, Bool.and_eq_true] at h
    by_cases hjm : j = m
    · subst hjm; exact h.1
    · exact ih h.2 j (by omega)

def checkBlocks (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | b + 1 => check20 P (20 * b) 20 && checkBlocks P b

theorem checkBlocks_ok {P : ℕ → Bool} {B : ℕ} (h : checkBlocks P B = true) :
    ∀ k < 20 * B, P k = true := by
  induction B with
  | zero => intro k hk; omega
  | succ B ih =>
    intro k hk
    simp only [checkBlocks, Bool.and_eq_true] at h
    by_cases hlt : k < 20 * B
    · exact ih h.2 k hlt
    · have hj : k - 20 * B < 20 := by omega
      have hk_eq : 20 * B + (k - 20 * B) = k := by omega
      rw [← hk_eq]
      exact check20_ok h.1 (k - 20 * B) hj

theorem pref_zero : pref 0 = 0 := by decide

theorem pref_succ : ∀ k < N, pref (k + 1) = pref k + w k := by
  have h : checkBlocks (fun k => decide (pref (k + 1) = pref k + w k)) 21 = true := by decide
  intro k hk
  exact of_decide_eq_true (checkBlocks_ok h k (by unfold N at hk; omega))

theorem pref_eq_sum : ∀ k ≤ N, pref k = (Finset.range k).sum w := by
  intro k
  induction k with
  | zero => intro _; simp [pref_zero]
  | succ k ih =>
    intro hk
    rw [pref_succ k (by omega), Finset.sum_range_succ, ih (by omega)]

theorem sum_w_eq : (Finset.range N).sum w = sumW := by
  rw [← pref_eq_sum N le_rfl]; decide

theorem w_le_max : ∀ i < N, w i ≤ wMax := by
  have h : checkBlocks (fun i => decide (w i ≤ wMax)) 21 = true := by decide
  intro i hi
  exact of_decide_eq_true (checkBlocks_ok h i (by unfold N at hi; omega))

theorem lp_fast_bound : ∀ i < N, ∀ e < 2, minLHS ≤ lhsFast e i := by
  have h : checkBlocks (fun i => decide (minLHS ≤ lhsFast 0 i) && decide (minLHS ≤ lhsFast 1 i)) 21 = true := by decide
  intro i hi e he
  have h1 := checkBlocks_ok h i (by unfold N at hi; omega)
  simp only [Bool.and_eq_true] at h1
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  · exact of_decide_eq_true h1.1
  · exact of_decide_eq_true h1.2

theorem sum_Ico_eq_pref_sub {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    ((Finset.range b).filter (fun j => a ≤ j)).sum w = pref b - pref a := by
  have hpart : (Finset.range b).sum w = (Finset.range a).sum w + ((Finset.range b).filter (fun j => a ≤ j)).sum w := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range b) (fun j => j < a) w).symm
    have hf1 : (Finset.range b).filter (fun j => j < a) = Finset.range a := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hf2 : (Finset.range b).filter (fun j => ¬ j < a) = (Finset.range b).filter (fun j => a ≤ j) := by
      ext j; simp only [Finset.mem_filter, not_lt]
    rw [hf1, hf2] at h1; exact h1
  rw [pref_eq_sum b hb, pref_eq_sum a (hab.trans hb)]
  omega

theorem S_eq_Sfast (e i : ℕ) : S e i = Sfast e i := by
  unfold S Sfast
  have hsplit : (Finset.range N).sum (fun j => w j * (bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ)) + bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ)))) =
      (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ))) +
      (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have h1 : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ))) =
      pref (N - (i + e)) - pref (min (N - (i + e)) (idxA - (i + e))) := by
    have hf : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) + (i : ℤ) + (e : ℤ))) =
        ((Finset.range (N - (i + e))).filter (fun j => min (N - (i + e)) (idxA - (i + e)) ≤ j)).sum w := by
      rw [Finset.sum_filter]
      have hsub : N - (i + e) ≤ N := Nat.sub_le N (i + e)
      rw [← Finset.sum_subset (Finset.range_mono hsub)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        unfold bIndicator
        split_ifs <;> omega
      · intro j hj hnot
        have hj' := Finset.mem_range.mp hj
        have hnot' : ¬ j < N - (i + e) := by simpa [Finset.mem_range] using hnot
        unfold bIndicator
        split_ifs <;> omega
    rw [hf, sum_Ico_eq_pref_sub (Nat.min_le_left _ _) (Nat.sub_le _ _)]
  have h2 : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ))) =
      pref N - pref (min N (idxA + i + e)) := by
    have hf : (Finset.range N).sum (fun j => w j * bIndicator ((j : ℤ) - (i : ℤ) - (e : ℤ))) =
        ((Finset.range N).filter (fun j => min N (idxA + i + e) ≤ j)).sum w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      unfold bIndicator
      split_ifs <;> omega
    rw [hf, sum_Ico_eq_pref_sub (Nat.min_le_left _ _) le_rfl]
  exact congrArg₂ (· + ·) h1 h2

theorem lp_bound : ∀ i < N, ∀ e < 2, minLHS ≤ lhs e i := by
  intro i hi e he
  have h1 := lp_fast_bound i hi e he
  unfold lhs lhsFast at *
  rw [S_eq_Sfast]
  have hbi : c0 * bIndicator (i : ℤ) = if idxA ≤ i ∧ i < N then c0 else 0 := by
    unfold bIndicator
    by_cases hcond : idxA ≤ i ∧ i < N
    · have hz : (idxA : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (N : ℤ) := by omega
      simp [hcond, hz]
    · have hz : ¬ ((idxA : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (N : ℤ)) := by omega
      simp [hcond, hz]
  rw [hbi]
  exact h1

theorem exact_margin_73_25 :
    25 * (M * scale + (N - idxA) * scale + kTot) ^ 2 < 73 * (2 * N * M * scale ^ 2) := by
  norm_num [M, N, idxA, scale, kTot]

end SparseRulers.Weights
