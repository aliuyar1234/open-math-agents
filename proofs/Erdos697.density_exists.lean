import FormalConjectures.ErdosProblems.«697»

/-! # Natural density of integers divisible by a bounded divisor congruent to 1 mod m

For any `m : ℕ` and `α : ℝ`, the set of divisors `d ≡ 1 [MOD m]` with
`1 < (d : ℝ) < exp (m ^ α)` is finite and consists only of integers `d ≥ 2`.
Taking `L` to be their least common multiple (with `L = 1` when no such divisor
exists), membership in the target set `S` depends only on `n % L`. Every
`L`-periodic subset of `ℕ` has natural density equal to the fraction of residues
in `[0, L)` lying in `S`. -/

namespace OMA.Erdos697Density

open Filter Set Real
open scoped Topology

private lemma card_filter_periodic_mul (S : Set ℕ) [DecidablePred (· ∈ S)]
    {L : ℕ} (hper : ∀ n, n + L ∈ S ↔ n ∈ S) (q : ℕ) :
    ((Finset.range (q * L)).filter (· ∈ S)).card =
      q * ((Finset.range L).filter (· ∈ S)).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.range ((q + 1) * L) =
        Finset.range (q * L) ∪ Finset.Ico (q * L) (q * L + L) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdisj : Disjoint (Finset.range (q * L)) (Finset.Ico (q * L) (q * L + L)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih]
    have hshift : ∀ k n, n + k * L ∈ S ↔ n ∈ S := by
      intro k
      induction k with
      | zero => intro n; simp
      | succ k ihk =>
        intro n
        rw [Nat.succ_mul, ← Nat.add_assoc, hper, ihk]
    have hbij : ((Finset.Ico (q * L) (q * L + L)).filter (· ∈ S)).card =
        ((Finset.range L).filter (· ∈ S)).card := by
      refine Finset.card_bij (fun x _ => x - q * L) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        refine ⟨by omega, ?_⟩
        have hEq : x - q * L + q * L = x := by omega
        exact (hshift q (x - q * L)).mp (hEq.symm ▸ hx.2)
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨r + q * L, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, (hshift q r).mpr hr.2⟩
    rw [hbij]
    ring

private lemma hasDensity_of_periodic (S : Set ℕ) {L : ℕ} (hL : 0 < L)
    (hper : ∀ n, n + L ∈ S ↔ n ∈ S) :
    ∃ δ, HasDensity S δ := by
  classical
  let c : ℕ := ((Finset.range L).filter (· ∈ S)).card
  refine ⟨(c : ℝ) / (L : ℝ), ?_⟩
  rw [HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (L : ℝ)) / ε)
  refine ⟨max N₀ L, fun N hN => ?_⟩
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL hNL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hden : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have hEq : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext x; simp
    rw [hEq, Set.ncard_coe_finset, Finset.card_range]
  have hnum : ((S ∩ Set.univ) ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ S)).card := by
    rw [Set.inter_univ]
    have hEq : S ∩ Set.Iio N = (((Finset.range N).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
      ext x; simp [and_comm]
    rw [hEq, Set.ncard_coe_finset]
  change dist (((S ∩ Set.univ) ∩ Set.Iio N).ncard / ((Set.univ ∩ Set.Iio N).ncard : ℝ))
    ((c : ℝ) / (L : ℝ)) < ε
  rw [hnum, hden, Real.dist_eq]
  set q : ℕ := N / L
  set r : ℕ := N % L
  have hNeq : N = q * L + r := by
    have h := Nat.div_add_mod N L
    rw [Nat.mul_comm] at h
    exact h.symm
  have hrlt : r < L := Nat.mod_lt N hL
  have hsplit : Finset.range N = Finset.range (q * L) ∪ Finset.Ico (q * L) N := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (q * L)) (Finset.Ico (q * L) N) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
    omega
  have hcard : ((Finset.range N).filter (· ∈ S)).card =
      q * c + ((Finset.Ico (q * L) N).filter (· ∈ S)).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_filter_periodic_mul S hper q]
  set t : ℕ := ((Finset.Ico (q * L) N).filter (· ∈ S)).card
  have ht_le : t ≤ r := by
    calc t ≤ (Finset.Ico (q * L) N).card := Finset.card_filter_le _ _
      _ = N - q * L := Nat.card_Ico _ _
      _ = r := by omega
  have hc_le : c ≤ L := by
    calc c ≤ (Finset.range L).card := Finset.card_filter_le _ _
      _ = L := Finset.card_range L
  rw [hcard]
  have hdiff : ((q * c + t : ℕ) : ℝ) / (N : ℝ) - (c : ℝ) / (L : ℝ) =
      ((t : ℝ) * (L : ℝ) - (r : ℝ) * (c : ℝ)) / ((N : ℝ) * (L : ℝ)) := by
    have hNreal : (N : ℝ) = (q : ℝ) * (L : ℝ) + (r : ℝ) := by exact_mod_cast hNeq
    field_simp [ne_of_gt hNpos, ne_of_gt hLpos]
    rw [hNreal]
    push_cast
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hNpos hLpos)]
  have hnum_bound : |(t : ℝ) * (L : ℝ) - (r : ℝ) * (c : ℝ)| ≤ 2 * (L : ℝ) * (L : ℝ) := by
    have htR : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans ht_le (le_of_lt hrlt))
    have hrR : (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_of_lt hrlt)
    have hcR : (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast hc_le
    calc |(t : ℝ) * (L : ℝ) - (r : ℝ) * (c : ℝ)|
        ≤ |(t : ℝ) * (L : ℝ)| + |(r : ℝ) * (c : ℝ)| := abs_sub _ _
      _ = (t : ℝ) * (L : ℝ) + (r : ℝ) * (c : ℝ) := by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
              abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      _ ≤ (L : ℝ) * (L : ℝ) + (L : ℝ) * (L : ℝ) := by
          nlinarith
      _ = 2 * (L : ℝ) * (L : ℝ) := by ring
  have hfrac : |(t : ℝ) * (L : ℝ) - (r : ℝ) * (c : ℝ)| / ((N : ℝ) * (L : ℝ)) ≤
      (2 * (L : ℝ)) / (N : ℝ) := by
    calc |(t : ℝ) * (L : ℝ) - (r : ℝ) * (c : ℝ)| / ((N : ℝ) * (L : ℝ))
        ≤ (2 * (L : ℝ) * (L : ℝ)) / ((N : ℝ) * (L : ℝ)) :=
          div_le_div_of_nonneg_right hnum_bound (le_of_lt (mul_pos hNpos hLpos))
      _ = (2 * (L : ℝ)) / (N : ℝ) := by
          field_simp [ne_of_gt hLpos]
  refine lt_of_le_of_lt hfrac ?_
  have hNgt : (2 * (L : ℝ)) / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast (le_trans (le_max_left _ _) hN))
  exact (div_lt_iff₀ hNpos).mpr (by
    have := (div_lt_iff₀ hε).mp hNgt
    linarith)

end OMA.Erdos697Density

theorem OMA.solution : type_of% @Erdos697.density_exists := by
  classical
  intro m α
  let S : Set ℕ :=
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}
  let B : ℕ := Nat.ceil (Real.exp ((m : ℝ) ^ α))
  let D : Finset ℕ := (Finset.range (B + 1)).filter
    (fun d => d ≡ 1 [MOD m] ∧ 1 < (d : ℝ) ∧ (d : ℝ) < Real.exp ((m : ℝ) ^ α))
  have hmemD : ∀ d : ℕ, d ∈ D ↔
      d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) := by
    intro d
    simp only [D, Finset.mem_filter, Finset.mem_range, Set.mem_Ioo]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1, h2, h3⟩
      have hdB : d ≤ B := Nat.le_ceil _ |>.trans' (by
        have : (d : ℝ) ≤ (B : ℝ) := le_trans (le_of_lt h3) (Nat.le_ceil _)
        exact_mod_cast this)
      omega
  let L : ℕ := D.lcm id
  have hLpos : 0 < L := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨d, hd, hd0⟩ := h0
    have hgt := ((hmemD d).mp hd).2.1
    simp only [id_eq] at hd0
    subst hd0
    norm_num at hgt
  have hper : ∀ n, n + L ∈ S ↔ n ∈ S := by
    intro n
    change (∃ d, _) ↔ (∃ d, _)
    constructor <;> rintro ⟨d, hm, hI, hd⟩ <;> refine ⟨d, hm, hI, ?_⟩
    · have hdL : d ∣ L := Finset.dvd_lcm ((hmemD d).mpr ⟨hm, hI⟩)
      exact (Nat.dvd_add_left hdL).mp hd
    · have hdL : d ∣ L := Finset.dvd_lcm ((hmemD d).mpr ⟨hm, hI⟩)
      exact dvd_add hd hdL
  exact OMA.Erdos697Density.hasDensity_of_periodic S hLpos hper
