module

public import Mathlib

@[expose] public section

/-!
# A ratio-sorted optimizer for power-denominator objective functions

Source: https://mathoverflow.net/questions/136781
Credit: @jaredwilder

READING CHOICES:
- The source asks for a general family of functions allowing optimal subset selection by sorting each pair by its numerator-to-denominator ratio and scanning prefixes. We prove the source answer family F(A)=A and G(B)=B^gamma for every real 0<gamma<1, not merely a fixed gamma such as one-half.
- There are finitely many strictly positive pairs (a_i,b_i), indexed by any nonempty finite type. All nonempty subsets are considered; the empty subset has undefined positive-denominator objective and is excluded, matching the source optimization question.
- The objective is the aggregate numerator divided by the aggregate denominator to the real power gamma.
- A selected set is a ratio-sorted prefix precisely when every selected element has a ratio at least that of every unselected element. This formulation does not require choosing an arbitrary tie-breaking order.
- The conclusion proves both existence of a global maximizing subset and the ratio-sorted-prefix property. No maximizing subset or ordering property is assumed as input.
-/

namespace OMA.S_mo_136781

/-- Objective for a finite subset of positive numerator-denominator pairs. -/
noncomputable def score {ι : Type*} (a b : ι → ℝ) (γ : ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, a i) / (∑ i ∈ S, b i) ^ γ

end OMA.S_mo_136781

open OMA.S_mo_136781

-- Problem: A ratio-sorted optimizer for power-denominator objective functions
--   (https://mathoverflow.net/questions/136781)
-- Upstream: OMAStatements/S_mo_136781.lean (declaration OMA.S_mo_136781.main)

private lemma rpow_lt_one_add_mul {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht1 : 0 < 1 + t) (ht0 : t ≠ 0) :
    (1 + t) ^ γ < 1 + γ * t := by
  have hlog_ne : Real.log (1 + t) ≠ 0 := by
    intro hlog
    have := congrArg Real.exp hlog
    rw [Real.exp_log ht1, Real.exp_zero] at this
    exact ht0 (by linarith)
  have h := strictConvexOn_exp.2 (Set.mem_univ (Real.log (1 + t))) (Set.mem_univ (0 : ℝ))
    hlog_ne hγ0 (by linarith : 0 < 1 - γ) (by linarith : γ + (1 - γ) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_log ht1, Real.exp_zero, mul_one] at h
  rw [Real.rpow_def_of_pos ht1, mul_comm]
  linarith

theorem OMA.S_mo_136781.main :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (a b : ι → ℝ) (γ : ℝ),
      0 < γ → γ < 1 → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      ∃ S : Finset ι,
        S.Nonempty ∧
        (∀ T : Finset ι, T.Nonempty → score a b γ T ≤ score a b γ S) ∧
        ∀ i ∈ S, ∀ j ∉ S, a j / b j ≤ a i / b i := by
  intro ι _ _ _ a b γ hγ0 hγ1 ha hb
  let nonemptySets : Finset (Finset ι) := Finset.univ.filter Finset.Nonempty
  have hne_sets : nonemptySets.Nonempty := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    exact ⟨{i0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty i0⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_max_image nonemptySets (OMA.S_mo_136781.score a b γ) hne_sets
  have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS_mem).2
  have hS_opt : ∀ T : Finset ι, T.Nonempty →
      OMA.S_mo_136781.score a b γ T ≤ OMA.S_mo_136781.score a b γ S := by
    intro T hT
    exact hS_max T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  refine ⟨S, hS_ne, hS_opt, ?_⟩
  intro i hi j hj
  set A : ℝ := ∑ k ∈ S, a k
  set B : ℝ := ∑ k ∈ S, b k
  have hA : 0 < A := Finset.sum_pos (fun k _ => ha k) hS_ne
  have hB : 0 < B := Finset.sum_pos (fun k _ => hb k) hS_ne
  -- Step 1: Adding j ∉ S cannot increase the score, so a j / b j < γ * (A / B).
  have hj_lt : a j / b j < γ * (A / B) := by
    have hopt_add := hS_opt (insert j S) (Finset.insert_nonempty j S)
    simp only [OMA.S_mo_136781.score, Finset.sum_insert hj] at hopt_add
    have h1 : (a j + A) / (b j + B) ^ γ ≤ A / B ^ γ := hopt_add
    have hBγ : 0 < B ^ γ := Real.rpow_pos_of_pos hB γ
    have hBjγ : 0 < (b j + B) ^ γ := Real.rpow_pos_of_pos (by linarith [hb j]) γ
    have h2 : (a j + A) * B ^ γ ≤ A * (b j + B) ^ γ := by
      rwa [div_le_div_iff₀ hBjγ hBγ] at h1
    have ht_pos : 0 < 1 + b j / B := by
      have : 0 < b j / B := div_pos (hb j) hB
      linarith
    have ht_ne : b j / B ≠ 0 := ne_of_gt (div_pos (hb j) hB)
    have hconc := rpow_lt_one_add_mul hγ0 hγ1 ht_pos ht_ne
    have hpow_eq : (b j + B) ^ γ = B ^ γ * (1 + b j / B) ^ γ := by
      rw [← Real.mul_rpow (le_of_lt hB) (le_of_lt ht_pos)]
      congr 1
      field_simp
      ring
    have hstrict : (a j + A) * B ^ γ < A * (B ^ γ * (1 + γ * (b j / B))) := by
      calc (a j + A) * B ^ γ
          ≤ A * (b j + B) ^ γ := h2
        _ = A * (B ^ γ * (1 + b j / B) ^ γ) := by rw [hpow_eq]
        _ < A * (B ^ γ * (1 + γ * (b j / B))) := by
            apply mul_lt_mul_of_pos_left _ hA
            exact mul_lt_mul_of_pos_left hconc hBγ
    have h4 : a j < A * (γ * (b j / B)) := by
      have : a j * B ^ γ < (A * (γ * (b j / B))) * B ^ γ := by linarith
      exact lt_of_mul_lt_mul_right this (le_of_lt hBγ)
    rw [div_lt_iff₀ (hb j)]
    calc a j < A * (γ * (b j / B)) := h4
      _ = γ * (A / B) * b j := by ring
  -- Step 2: Compare γ * (A / B) with a i / b i.
  by_cases hS_erase : (S.erase i).Nonempty
  · have hopt_sub := hS_opt (S.erase i) hS_erase
    simp only [OMA.S_mo_136781.score] at hopt_sub
    have hsumA : (∑ k ∈ S.erase i, a k) = A - a i := by
      have := Finset.add_sum_erase S a hi
      linarith
    have hsumB : (∑ k ∈ S.erase i, b k) = B - b i := by
      have := Finset.add_sum_erase S b hi
      linarith
    rw [hsumA, hsumB] at hopt_sub
    have hBi_pos : 0 < B - b i := by
      rw [← hsumB]
      exact Finset.sum_pos (fun k _ => hb k) hS_erase
    have hBγ : 0 < B ^ γ := Real.rpow_pos_of_pos hB γ
    have hBiγ : 0 < (B - b i) ^ γ := Real.rpow_pos_of_pos hBi_pos γ
    have h2 : (A - a i) * B ^ γ ≤ A * (B - b i) ^ γ := by
      rwa [div_le_div_iff₀ hBiγ hBγ] at hopt_sub
    have ht_pos : 0 < 1 + -(b i / B) := by
      rw [show (1 : ℝ) + -(b i / B) = (B - b i) / B by field_simp; ring]
      exact div_pos hBi_pos hB
    have ht_ne : -(b i / B) ≠ 0 := neg_ne_zero.mpr (ne_of_gt (div_pos (hb i) hB))
    have hconc := rpow_lt_one_add_mul hγ0 hγ1 ht_pos ht_ne
    have hpow_eq : (B - b i) ^ γ = B ^ γ * (1 + -(b i / B)) ^ γ := by
      rw [← Real.mul_rpow (le_of_lt hB) (le_of_lt ht_pos)]
      congr 1
      field_simp
      ring
    have hstrict : (A - a i) * B ^ γ < A * (B ^ γ * (1 + γ * -(b i / B))) := by
      calc (A - a i) * B ^ γ
          ≤ A * (B - b i) ^ γ := h2
        _ = A * (B ^ γ * (1 + -(b i / B)) ^ γ) := by rw [hpow_eq]
        _ < A * (B ^ γ * (1 + γ * -(b i / B))) := by
            apply mul_lt_mul_of_pos_left _ hA
            exact mul_lt_mul_of_pos_left hconc hBγ
    have h4 : A * (γ * (b i / B)) < a i := by
      have : (A * (γ * (b i / B))) * B ^ γ < a i * B ^ γ := by linarith
      exact lt_of_mul_lt_mul_right this (le_of_lt hBγ)
    have hi_gt : γ * (A / B) < a i / b i := by
      rw [lt_div_iff₀ (hb i)]
      calc γ * (A / B) * b i = A * (γ * (b i / B)) := by ring
        _ < a i := h4
    linarith
  · -- S.erase i is empty, so S = {i}, hence A = a i and B = b i.
    rw [Finset.not_nonempty_iff_eq_empty] at hS_erase
    have hS_eq : S = {i} := by
      ext k
      simp only [Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hki
        have : k ∈ S.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
        rw [hS_erase] at this
        exact Finset.notMem_empty k this
      · rintro rfl; exact hi
    have hA_eq : A = a i := by simp [A, hS_eq]
    have hB_eq : B = b i := by simp [B, hS_eq]
    rw [hA_eq, hB_eq] at hj_lt
    have hratio_pos : 0 < a i / b i := div_pos (ha i) (hb i)
    nlinarith
