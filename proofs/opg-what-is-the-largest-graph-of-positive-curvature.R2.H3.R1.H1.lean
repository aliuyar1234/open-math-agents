import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1

namespace OMA.Ghidelli

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private def reciprocalSize (m : ℕ) : ℚ := (m : ℚ)⁻¹

/-- The sorted face sizes around a vertex, with multiplicity. -/
noncomputable def faceVector {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (v : Fin n) : List ℕ := by
  classical
  exact (((Finset.univ.filter fun d : G.Dart => d.fst = v).val.map (faceSize r)).sort (· ≤ ·))

theorem faceVector_spec {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (v : Fin n) (hf : ∀ d, 3 ≤ faceSize r d) :
    (faceVector r v).Pairwise (· ≤ ·) ∧
    (∀ m ∈ faceVector r v, 3 ≤ m) ∧
    (faceVector r v).length = Nat.card (G.neighborSet v) ∧
    curvature r v = 1 - ((faceVector r v).length : ℚ) / 2 +
      ((faceVector r v).map fun m : ℕ => (m : ℚ)⁻¹).sum := by
  classical
  let s := Finset.univ.filter (fun d : G.Dart => d.fst = v)
  let ms := s.val.map (faceSize r)
  have hc : (faceVector r v).length = Nat.card (G.neighborSet v) := by
    simp only [faceVector, Multiset.length_sort, Multiset.card_map,
      Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact G.dart_fst_fiber_card_eq_degree v
  refine ⟨Multiset.pairwise_sort _ _, ?_, hc, ?_⟩
  · intro m hm
    have hms : m ∈ ms := by simpa only [faceVector, Multiset.mem_sort] using hm
    obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hms
    exact hf d
  · rw [hc]
    unfold curvature
    congr 1
    have he := congrArg (fun t : Multiset ℕ => (t.map reciprocalSize).sum)
      (Multiset.sort_eq (s := ms) (r := (· ≤ ·)))
    change (s.val.map (reciprocalSize ∘ faceSize r)).sum =
      ((ms.sort (· ≤ ·)).map reciprocalSize).sum
    rw [← Multiset.map_map]
    simpa only [Multiset.map_coe, Multiset.sum_coe] using he.symm

theorem degree_le_five {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (v : Fin n) (hk : 0 < curvature r v) :
    Nat.card (G.neighborSet v) ≤ 5 := by
  classical
  let s := Finset.univ.filter (fun d : G.Dart => d.fst = v)
  have hc : s.card = Nat.card (G.neighborSet v) := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact G.dart_fst_fiber_card_eq_degree v
  have h : ∑ d ∈ s, (faceSize r d : ℚ)⁻¹ ≤ Nat.card (G.neighborSet v) * (3 : ℚ)⁻¹ := by
    calc
      _ ≤ ∑ _d ∈ s, (3 : ℚ)⁻¹ := Finset.sum_le_sum fun d _ =>
        inv_anti₀ (by norm_num) (by exact_mod_cast hf d)
      _ = _ := by simp [nsmul_eq_mul, hc]
  change 0 < 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 + ∑ d ∈ s, (faceSize r d : ℚ)⁻¹ at hk
  have hx : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
  have hn : Nat.card (G.neighborSet v) < 6 := by exact_mod_cast hx
  omega

/-- At a positive vertex of degree at least three, two distinct face
incidences cannot both have size at least twelve. This counts darts even
when their incident faces coincide. -/
theorem two_large_incidences {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (v : Fin n) (hd : 3 ≤ Nat.card (G.neighborSet v))
    (hk : 0 < curvature r v) (a b : G.Dart) (ha : a.fst = v) (hb : b.fst = v)
    (hne : a ≠ b) (hla : 12 ≤ faceSize r a) : faceSize r b < 12 := by
  classical
  by_contra! hlb
  let s := Finset.univ.filter (fun d : G.Dart => d.fst = v)
  let k (d : G.Dart) : ℚ := (faceSize r d : ℚ)⁻¹
  have ha' : a ∈ s := by simp [s, ha]
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hne.symm, by simp [s, hb]⟩
  have hc : s.card = Nat.card (G.neighborSet v) := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact G.dart_fst_fiber_card_eq_degree v
  let rest := (s.erase a).erase b
  have hcard : rest.card + 2 = Nat.card (G.neighborSet v) := by
    change (((s.erase a).erase b).card + 1) + 1 = _
    rw [Finset.card_erase_add_one hb', Finset.card_erase_add_one ha', hc]
  have hk' : 0 < 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 + ∑ d ∈ s, k d := hk
  rw [← Finset.sum_erase_add _ k ha', ← Finset.sum_erase_add _ k hb'] at hk'
  have upper : ∑ d ∈ rest, k d ≤ rest.card * (3 : ℚ)⁻¹ := by
    calc
      _ ≤ ∑ _d ∈ rest, (3 : ℚ)⁻¹ := Finset.sum_le_sum fun d _ =>
        inv_anti₀ (by norm_num) (by exact_mod_cast hf d)
      _ = _ := by simp [nsmul_eq_mul]
  have hA : k a ≤ (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hla)
  have hB : k b ≤ (12 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hlb)
  change 0 < 1 - _ / 2 + ((∑ d ∈ rest, k d) + k b + k a) at hk'
  have hc' : (rest.card : ℚ) + 2 = Nat.card (G.neighborSet v) := by exact_mod_cast hcard
  have hd' : (3 : ℚ) ≤ Nat.card (G.neighborSet v) := by exact_mod_cast hd
  linarith


private theorem invLower {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ :=
  inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast h)

set_option maxHeartbeats 1600000 in
/-- Complete arithmetic classification of sorted degree-3 face sizes. -/
theorem admissible3 (a b c : ℕ) (hmin : 3 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    0 < 1 - (3 : ℚ) / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ ↔
      (a ≤ 3 ∧ b ≤ 6) ∨
      (a ≤ 4 ∧ b ≤ 4) ∨
      (a ≤ 3 ∧ b ≤ 7 ∧ c ≤ 41) ∨
      (a ≤ 3 ∧ b ≤ 8 ∧ c ≤ 23) ∨
      (a ≤ 3 ∧ b ≤ 9 ∧ c ≤ 17) ∨
      (a ≤ 3 ∧ b ≤ 10 ∧ c ≤ 14) ∨
      (a ≤ 3 ∧ b ≤ 11 ∧ c ≤ 13) ∨
      (a ≤ 4 ∧ b ≤ 5 ∧ c ≤ 19) ∨
      (a ≤ 4 ∧ b ≤ 6 ∧ c ≤ 11) ∨
      (a ≤ 4 ∧ b ≤ 7 ∧ c ≤ 9) ∨
      (a ≤ 5 ∧ b ≤ 5 ∧ c ≤ 9) ∨
      (a ≤ 5 ∧ b ≤ 6 ∧ c ≤ 7) := by
  constructor
  · intro hp
    have bad0 : ¬ (3 ≤ a ∧ 7 ≤ b ∧ 42 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 7) hb, invLower (by decide : 0 < 42) hc]
    have bad1 : ¬ (3 ≤ a ∧ 8 ≤ b ∧ 24 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 8) hb, invLower (by decide : 0 < 24) hc]
    have bad2 : ¬ (3 ≤ a ∧ 9 ≤ b ∧ 18 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 9) hb, invLower (by decide : 0 < 18) hc]
    have bad3 : ¬ (3 ≤ a ∧ 10 ≤ b ∧ 15 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 10) hb, invLower (by decide : 0 < 15) hc]
    have bad4 : ¬ (3 ≤ a ∧ 11 ≤ b ∧ 14 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 11) hb, invLower (by decide : 0 < 14) hc]
    have bad5 : ¬ (3 ≤ a ∧ 12 ≤ b ∧ 12 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 12) hb, invLower (by decide : 0 < 12) hc]
    have bad6 : ¬ (4 ≤ a ∧ 5 ≤ b ∧ 20 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 4) ha, invLower (by decide : 0 < 5) hb, invLower (by decide : 0 < 20) hc]
    have bad7 : ¬ (4 ≤ a ∧ 6 ≤ b ∧ 12 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 4) ha, invLower (by decide : 0 < 6) hb, invLower (by decide : 0 < 12) hc]
    have bad8 : ¬ (4 ≤ a ∧ 7 ≤ b ∧ 10 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 4) ha, invLower (by decide : 0 < 7) hb, invLower (by decide : 0 < 10) hc]
    have bad9 : ¬ (4 ≤ a ∧ 8 ≤ b ∧ 8 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 4) ha, invLower (by decide : 0 < 8) hb, invLower (by decide : 0 < 8) hc]
    have bad10 : ¬ (5 ≤ a ∧ 5 ≤ b ∧ 10 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 5) ha, invLower (by decide : 0 < 5) hb, invLower (by decide : 0 < 10) hc]
    have bad11 : ¬ (5 ≤ a ∧ 6 ≤ b ∧ 8 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 5) ha, invLower (by decide : 0 < 6) hb, invLower (by decide : 0 < 8) hc]
    have bad12 : ¬ (5 ≤ a ∧ 7 ≤ b ∧ 7 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 5) ha, invLower (by decide : 0 < 7) hb, invLower (by decide : 0 < 7) hc]
    have bad13 : ¬ (6 ≤ a ∧ 6 ≤ b ∧ 6 ≤ c) := by
      rintro ⟨ha, hb, hc⟩
      linarith only [hp, invLower (by decide : 0 < 6) ha, invLower (by decide : 0 < 6) hb, invLower (by decide : 0 < 6) hc]
    by_cases ha0 : a ≤ 3
    ·
      by_cases hb0 : b ≤ 6
      · exact Or.inl (⟨ha0, hb0⟩)
      ·
        by_cases hb1 : b ≤ 7
        · exact Or.inr (Or.inr (Or.inl (⟨ha0, hb1, by by_contra! h; exact bad0 ⟨by omega, by omega, h⟩⟩)))
        ·
          by_cases hb2 : b ≤ 8
          · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨ha0, hb2, by by_contra! h; exact bad1 ⟨by omega, by omega, h⟩⟩))))
          ·
            by_cases hb3 : b ≤ 9
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨ha0, hb3, by by_contra! h; exact bad2 ⟨by omega, by omega, h⟩⟩)))))
            ·
              by_cases hb4 : b ≤ 10
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨ha0, hb4, by by_contra! h; exact bad3 ⟨by omega, by omega, h⟩⟩))))))
              ·
                by_cases hb5 : b ≤ 11
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨ha0, hb5, by by_contra! h; exact bad4 ⟨by omega, by omega, h⟩⟩)))))))
                ·
                  exact False.elim (bad5 ⟨by omega, by omega, by omega⟩)
    ·
      by_cases ha1 : a ≤ 4
      ·
        by_cases hb0 : b ≤ 4
        · exact Or.inr (Or.inl (⟨ha1, hb0⟩))
        ·
          by_cases hb1 : b ≤ 5
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨ha1, hb1, by by_contra! h; exact bad6 ⟨by omega, by omega, h⟩⟩))))))))
          ·
            by_cases hb2 : b ≤ 6
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨ha1, hb2, by by_contra! h; exact bad7 ⟨by omega, by omega, h⟩⟩)))))))))
            ·
              by_cases hb3 : b ≤ 7
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨ha1, hb3, by by_contra! h; exact bad8 ⟨by omega, by omega, h⟩⟩))))))))))
              ·
                exact False.elim (bad9 ⟨by omega, by omega, by omega⟩)
      ·
        by_cases ha2 : a ≤ 5
        ·
          by_cases hb0 : b ≤ 5
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨ha2, hb0, by by_contra! h; exact bad10 ⟨by omega, by omega, h⟩⟩)))))))))))
          ·
            by_cases hb1 : b ≤ 6
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨ha2, hb1, by by_contra! h; exact bad11 ⟨by omega, by omega, h⟩⟩)))))))))))
            ·
              exact False.elim (bad12 ⟨by omega, by omega, by omega⟩)
        ·
          exact False.elim (bad13 ⟨by omega, by omega, by omega⟩)
  · rintro (g | g | g | g | g | g | g | g | g | g | g | g)
    · obtain ⟨ha, hb⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, (show (0 : ℚ) < (c : ℚ)⁻¹ from inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < c)))]
    · obtain ⟨ha, hb⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, (show (0 : ℚ) < (c : ℚ)⁻¹ from inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < c)))]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc]

/-- Complete arithmetic classification of sorted degree-4 face sizes. -/
theorem admissible4 (a b c d : ℕ) (hmin : 3 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    0 < 1 - (4 : ℚ) / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ ↔
      (a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3) ∨
      (a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 4 ∧ d ≤ 11) ∨
      (a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 5 ∧ d ≤ 7) ∨
      (a ≤ 3 ∧ b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 5) := by
  constructor
  · intro hp
    have bad0 : ¬ (3 ≤ a ∧ 3 ≤ b ∧ 4 ≤ c ∧ 12 ≤ d) := by
      rintro ⟨ha, hb, hc, hd⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 3) hb, invLower (by decide : 0 < 4) hc, invLower (by decide : 0 < 12) hd]
    have bad1 : ¬ (3 ≤ a ∧ 3 ≤ b ∧ 5 ≤ c ∧ 8 ≤ d) := by
      rintro ⟨ha, hb, hc, hd⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 3) hb, invLower (by decide : 0 < 5) hc, invLower (by decide : 0 < 8) hd]
    have bad2 : ¬ (3 ≤ a ∧ 3 ≤ b ∧ 6 ≤ c ∧ 6 ≤ d) := by
      rintro ⟨ha, hb, hc, hd⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 3) hb, invLower (by decide : 0 < 6) hc, invLower (by decide : 0 < 6) hd]
    have bad3 : ¬ (3 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c ∧ 6 ≤ d) := by
      rintro ⟨ha, hb, hc, hd⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 4) hb, invLower (by decide : 0 < 4) hc, invLower (by decide : 0 < 6) hd]
    have bad4 : ¬ (3 ≤ a ∧ 4 ≤ b ∧ 5 ≤ c ∧ 5 ≤ d) := by
      rintro ⟨ha, hb, hc, hd⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 4) hb, invLower (by decide : 0 < 5) hc, invLower (by decide : 0 < 5) hd]
    have bad5 : ¬ (4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c ∧ 4 ≤ d) := by
      rintro ⟨ha, hb, hc, hd⟩
      linarith only [hp, invLower (by decide : 0 < 4) ha, invLower (by decide : 0 < 4) hb, invLower (by decide : 0 < 4) hc, invLower (by decide : 0 < 4) hd]
    omega
  · rintro (g | g | g | g)
    · obtain ⟨ha, hb, hc⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc, (show (0 : ℚ) < (d : ℚ)⁻¹ from inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < d)))]
    · obtain ⟨ha, hb, hc, hd⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc, invLower (by omega : 0 < d) hd]
    · obtain ⟨ha, hb, hc, hd⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc, invLower (by omega : 0 < d) hd]
    · obtain ⟨ha, hb, hc, hd⟩ := g
      linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc, invLower (by omega : 0 < d) hd]

/-- Complete arithmetic classification of sorted degree-5 face sizes. -/
theorem admissible5 (a b c d e : ℕ) (hmin : 3 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    0 < 1 - (5 : ℚ) / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ ↔
      (a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3 ∧ d ≤ 3 ∧ e ≤ 5) := by
  constructor
  · intro hp
    have bad0 : ¬ (3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ 3 ≤ d ∧ 6 ≤ e) := by
      rintro ⟨ha, hb, hc, hd, he⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 3) hb, invLower (by decide : 0 < 3) hc, invLower (by decide : 0 < 3) hd, invLower (by decide : 0 < 6) he]
    have bad1 : ¬ (3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ 4 ≤ d ∧ 4 ≤ e) := by
      rintro ⟨ha, hb, hc, hd, he⟩
      linarith only [hp, invLower (by decide : 0 < 3) ha, invLower (by decide : 0 < 3) hb, invLower (by decide : 0 < 3) hc, invLower (by decide : 0 < 4) hd, invLower (by decide : 0 < 4) he]
    omega
  · intro g
    obtain ⟨ha, hb, hc, hd, he⟩ := g
    linarith only [invLower (by omega : 0 < a) ha, invLower (by omega : 0 < b) hb, invLower (by omega : 0 < c) hc, invLower (by omega : 0 < d) hd, invLower (by omega : 0 < e) he]

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- For sorted sizes, all but the last size determine the constant term
of curvature. The last size contributes its reciprocal. -/
def prefixBase (p : List ℕ) : ℚ :=
  1 - ((p.length + 1 : ℕ) : ℚ) / 2 + (p.map fun x : ℕ => (x : ℚ)⁻¹).sum

structure FaceRow where
  initial : List ℕ
  largestAllowed : Option ℕ
  firstBelow : Option ℕ
deriving DecidableEq

/-- Inclusive upper endpoint for positive curvature, and inclusive lower
endpoint for curvature strictly below 2/209. -/
def faceRows : List FaceRow := [
  ⟨[3, 3], none, none⟩,
  ⟨[3, 4], none, none⟩,
  ⟨[3, 5], none, none⟩,
  ⟨[3, 6], none, some 105⟩,
  ⟨[3, 7], some 41, some 30⟩,
  ⟨[3, 8], some 23, some 20⟩,
  ⟨[3, 9], some 17, some 16⟩,
  ⟨[3, 10], some 14, some 14⟩,
  ⟨[3, 11], some 13, some 12⟩,
  ⟨[4, 4], none, some 105⟩,
  ⟨[4, 5], some 19, some 17⟩,
  ⟨[4, 6], some 11, some 11⟩,
  ⟨[4, 7], some 9, some 9⟩,
  ⟨[5, 5], some 9, some 10⟩,
  ⟨[5, 6], some 7, some 7⟩,
  ⟨[3, 3, 3], none, some 105⟩,
  ⟨[3, 3, 4], some 11, some 11⟩,
  ⟨[3, 3, 5], some 7, some 7⟩,
  ⟨[3, 4, 4], some 5, some 6⟩,
  ⟨[3, 3, 3, 3], some 5, some 6⟩]


private theorem inv_size {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ :=
  inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast hab)

private def endpointCertificate (r : FaceRow) : Bool :=
  (match r.largestAllowed with
   | none => decide (0 ≤ prefixBase r.initial)
   | some u => decide (0 < u ∧ 0 < prefixBase r.initial + (u : ℚ)⁻¹ ∧
       prefixBase r.initial + ((u+1 : ℕ) : ℚ)⁻¹ ≤ 0)) &&
  (match r.firstBelow with
   | none => decide (2/209 ≤ prefixBase r.initial)
   | some l => decide (1 < l ∧ 2/209 ≤ prefixBase r.initial + ((l-1 : ℕ) : ℚ)⁻¹ ∧
       prefixBase r.initial + (l : ℚ)⁻¹ < 2/209))

theorem endpoints (r : FaceRow) (hr : r ∈ faceRows) (m : ℕ) (hm : 0 < m) :
    (0 < prefixBase r.initial + (m : ℚ)⁻¹ ↔ r.largestAllowed.elim True (m ≤ ·)) ∧
    (prefixBase r.initial + (m : ℚ)⁻¹ < 2/209 ↔ r.firstBelow.elim False (· ≤ m)) := by
  have allRows : faceRows.all endpointCertificate = true := by
    norm_num [faceRows, endpointCertificate, prefixBase, List.all_cons]
  have hc := List.all_eq_true.mp allRows r hr
  simp only [endpointCertificate, Bool.and_eq_true] at hc
  obtain ⟨hi, lo⟩ := hc
  have hpos : 0 < (m : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hm)
  constructor
  · cases h : r.largestAllowed with
    | none => simp only [h, decide_eq_true_eq] at hi; simp [Option.elim, add_pos_of_nonneg_of_pos hi hpos]
    | some u =>
      simp only [h, decide_eq_true_eq] at hi
      change _ ↔ m ≤ u
      constructor
      · intro hp
        by_contra! hu
        linarith [inv_size (a := u+1) (by omega) hu, hi.2.2]
      · intro hu
        linarith [inv_size hm hu, hi.2.1]
  · cases h : r.firstBelow with
    | none => simp only [h, decide_eq_true_eq] at lo; simp [Option.elim]; linarith
    | some l =>
      simp only [h, decide_eq_true_eq] at lo
      change _ ↔ l ≤ m
      constructor
      · intro hp
        by_contra! hl
        linarith [inv_size hm (show m ≤ l-1 by omega), lo.2.1]
      · intro hl
        linarith [inv_size (a := l) (by have := lo.1; omega) hl, lo.2.2]

set_option maxHeartbeats 1200000 in
/-- Every positive vertex of minimum degree three uses a row of the table.
The final parameter is the largest incident face size. -/
theorem vertex_row {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (v : Fin n) (hd : 3 ≤ Nat.card (G.neighborSet v))
    (hk : 0 < curvature r v) :
    ∃ t ∈ faceRows, ∃ m : ℕ, 3 ≤ m ∧ faceVector r v = t.initial ++ [m] ∧
      curvature r v = prefixBase t.initial + (m : ℚ)⁻¹ := by
  obtain ⟨hs, ha, hl, he⟩ := faceVector_spec r v hf
  have hmax := degree_le_five r hf v hk
  generalize h : faceVector r v = l at hs ha hl he ⊢
  have hlen : 3 ≤ l.length := by omega
  obtain ⟨a,b,c,tail,rfl⟩ : ∃ a b c tail, l = a::b::c::tail := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;> first | exact ⟨_, _, _, _, rfl⟩ | simp at hlen
  have len : tail.length ≤ 2 := by simp only [List.length_cons] at hl; omega
  have finish (p : List ℕ) (m : ℕ) (hmem : p ∈ faceRows.map FaceRow.initial)
      (hmin : 3 ≤ m) (hvec : a::b::c::tail = p ++ [m]) :
      ∃ t ∈ faceRows, ∃ k : ℕ, 3 ≤ k ∧ a::b::c::tail = t.initial ++ [k] ∧
        curvature r v = prefixBase t.initial + (k : ℚ)⁻¹ := by
    obtain ⟨t, ht, hp⟩ := List.mem_map.mp hmem
    refine ⟨t, ht, m, hmin, by simpa only [hp] using hvec, ?_⟩
    rw [he, hvec, hp]
    simp only [prefixBase, List.length_append, List.length_cons, List.length_nil,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero, add_assoc]
  rcases tail with _ | ⟨d, _ | ⟨e,tail⟩⟩
  · simp [List.pairwise_cons] at hs
    have hmin : 3 ≤ a := ha _ (by simp)
    have hx := (admissible3 a b c hmin (by grind) (by grind)).mp (by
      rw [he] at hk
      norm_num [add_assoc] at hk ⊢
      exact hk)
    apply finish [a, b] c _ (ha _ (by simp)) rfl
    have hcases : (a = 3 ∧ 3 ≤ b ∧ b ≤ 11) ∨ (a = 4 ∧ 4 ≤ b ∧ b ≤ 7) ∨
        (a = 5 ∧ 5 ≤ b ∧ b ≤ 6) := by omega
    rcases hcases with ⟨rfl, hlow, hhigh⟩ | ⟨rfl, hlow, hhigh⟩ | ⟨rfl, hlow, hhigh⟩ <;>
      interval_cases b <;> decide
  · simp [List.pairwise_cons] at hs
    have hmin : 3 ≤ a := ha _ (by simp)
    have hx := (admissible4 a b c d hmin (by grind) (by grind) (by grind)).mp (by
      rw [he] at hk
      norm_num [add_assoc] at hk ⊢
      exact hk)
    apply finish [a, b, c] d _ (ha _ (by simp)) rfl
    have hcases : (a = 3 ∧ b = 3 ∧ 3 ≤ c ∧ c ≤ 5) ∨ (a = 3 ∧ b = 4 ∧ c = 4) := by omega
    rcases hcases with ⟨rfl, rfl, hlow, hhigh⟩ | ⟨rfl, rfl, rfl⟩
    · interval_cases c <;> decide
    · decide
  · have hn : tail = [] := by simpa using len
    subst tail
    simp [List.pairwise_cons] at hs
    have hmin : 3 ≤ a := ha _ (by simp)
    have hx := (admissible5 a b c d e hmin (by grind) (by grind) (by grind) (by grind)).mp (by
      rw [he] at hk
      norm_num [add_assoc] at hk ⊢
      exact hk)
    apply finish [a, b, c, d] e _ (ha _ (by simp)) rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 := by omega
    decide

theorem mem_faceVector_iff {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (v : Fin n) (m : ℕ) :
    m ∈ faceVector r v ↔ ∃ d : G.Dart, d.fst = v ∧ faceSize r d = m := by
  classical
  simp [faceVector, Multiset.mem_map, Multiset.mem_sort]

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

theorem faceSize_eq_of_sameCycle {a b : G.Dart} (h : (faceSuccessor r).SameCycle a b) :
    faceSize r a = faceSize r b := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro e
  exact ⟨h.symm.trans, h.trans⟩

/-- Collect the boundary darts, counting each visit to a vertex separately. -/
noncomputable def boundaryDarts (a : G.Dart) : Finset G.Dart := by
  classical
  exact Finset.univ.filter ((faceSuccessor r).SameCycle a)

theorem mem_boundaryDarts {a b : G.Dart} :
    b ∈ boundaryDarts r a ↔ (faceSuccessor r).SameCycle a b := by
  classical
  simp [boundaryDarts]

theorem card_boundaryDarts (a : G.Dart) : (boundaryDarts r a).card = faceSize r a := by
  classical
  simp [boundaryDarts, faceSize, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hk : ∀ v, 0 < curvature r v)

include hf hd hk

/-- All darts on faces of size at least twelve have distinct initial vertices,
including darts on different faces. -/
theorem largeDart_injective :
    Function.Injective (fun d : {d : G.Dart // 12 ≤ faceSize r d} => d.val.fst) := by
  intro a b he
  apply Subtype.ext
  by_contra hne
  exact (Nat.not_lt_of_ge b.2) (two_large_incidences r hf _ (hd _) (hk _) _ _ rfl he.symm hne a.2)

/-- A large face visits exactly as many distinct vertices as it has sides. -/
theorem largeFace_boundary_card (a : G.Dart) (ha : 12 ≤ faceSize r a) :
    ((boundaryDarts r a).image (fun d => d.fst)).card = faceSize r a := by
  classical
  rw [← card_boundaryDarts, Finset.card_image_of_injOn]
  intro b hb c hc hbc
  have lift (d : G.Dart) (hd' : d ∈ boundaryDarts r a) : 12 ≤ faceSize r d :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp hd')) ▸ ha
  have he := largeDart_injective r hf hd hk (a₁ := ⟨b, lift b hb⟩) (a₂ := ⟨c, lift c hc⟩) hbc
  exact congrArg Subtype.val he

end OMA.Ghidelli

namespace OMA.Ghidelli

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

theorem gaussBonnet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private def largeCheck (t : FaceRow) : Bool :=
  decide (∀ k ∈ t.initial, k < 42) &&
  (match t.largestAllowed with
   | none => decide (0 ≤ prefixBase t.initial)
   | some u => decide (u < 42))

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)

include hf hd hk in
theorem largeFace_curvature (d : G.Dart) (hlarge : 42 ≤ faceSize r d) :
    (faceSize r d : ℚ)⁻¹ ≤ curvature r d.fst := by
  obtain ⟨t, ht, m, hm, hv, he⟩ := vertex_row r hf d.fst (hd _) (hk _)
  have hmem := (mem_faceVector_iff r d.fst (faceSize r d)).mpr ⟨d, rfl, rfl⟩
  have cert : faceRows.all largeCheck = true := by
    norm_num [faceRows, largeCheck, prefixBase, List.all_cons]
  have check := List.all_eq_true.mp cert t ht
  simp only [largeCheck, Bool.and_eq_true, decide_eq_true_eq] at check
  rw [hv, List.mem_append, List.mem_singleton] at hmem
  have eqm : faceSize r d = m := hmem.resolve_left (fun h => (check.1 _ h).not_ge hlarge)
  have hpos := (endpoints t ht m (by omega)).1.mp (he ▸ hk _)
  rw [← eqm] at he
  have hbase : 0 ≤ prefixBase t.initial := by
    obtain ⟨_, h⟩ := check
    cases hu : t.largestAllowed with
    | none => simpa [hu] using h
    | some u =>
      simp [hu] at hpos h
      omega
  linarith

include hf hd hk in
/-- Each face of size at least 42 accounts for at least one unit of curvature.
The sphere has two units in total. -/
theorem atMost_two_largeFaces
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (s : Finset G.Dart) (hbig : ∀ d ∈ s, 42 ≤ faceSize r d)
    (hdist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ (faceSuccessor r).SameCycle a b) :
    s.card ≤ 2 := by
  classical
  let vertices (a : G.Dart) := (boundaryDarts r a).image fun d => d.fst
  have incident {a : G.Dart} {v : Fin n} (h : v ∈ vertices a) :
      ∃ d : G.Dart, (faceSuccessor r).SameCycle a d ∧ d.fst = v := by
    obtain ⟨d, hd', hfst⟩ := Finset.mem_image.mp h
    exact ⟨d, (mem_boundaryDarts r).mp hd', hfst⟩
  have disj : (s : Set G.Dart).PairwiseDisjoint vertices := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    obtain ⟨x, hx, hvx⟩ := incident hva
    obtain ⟨y, hy, hvy⟩ := incident hvb
    have sx := faceSize_eq_of_sameCycle r hx
    have sy := faceSize_eq_of_sameCycle r hy
    have bigx := hbig a ha
    have bigy := hbig b hb
    have eqxy : x = y := congrArg Subtype.val
      (largeDart_injective r hf hd hk (a₁ := ⟨x, by omega⟩) (a₂ := ⟨y, by omega⟩)
        (hvx.trans hvy.symm))
    exact hdist a ha b hb hne (hx.trans (eqxy ▸ hy.symm))
  have lower (a : G.Dart) (ha : a ∈ s) : 1 ≤ ∑ v ∈ vertices a, curvature r v := by
    have hsize := hbig a ha
    calc
      (1 : ℚ) = ∑ _v ∈ vertices a, (faceSize r a : ℚ)⁻¹ := by
        simp [vertices, nsmul_eq_mul, largeFace_boundary_card r hf hd hk a (by omega),
          ne_of_gt (show (0 : ℚ) < faceSize r a by exact_mod_cast (by omega : 0 < faceSize r a))]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨d, hcycle, rfl⟩ := incident hv
        rw [faceSize_eq_of_sameCycle r hcycle] at hsize ⊢
        exact largeFace_curvature r hf hd hk d hsize
  have total : (s.card : ℚ) ≤ 2 := calc
    (s.card : ℚ) = ∑ _a ∈ s, (1 : ℚ) := by simp
    _ ≤ ∑ a ∈ s, ∑ v ∈ vertices a, curvature r v := Finset.sum_le_sum lower
    _ = ∑ v ∈ s.biUnion vertices, curvature r v := (Finset.sum_biUnion disj).symm
    _ ≤ ∑ v, curvature r v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun v _ _ => (hk v).le)
    _ = _ := gaussBonnet G r he
  exact_mod_cast total

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Extra curvature above 1/M at a vertex on an M-gon, in units of 1/60. -/
def bigBonus (l : List ℕ) : ℕ :=
  match l with
  | [3,3,_] => 10 | [3,4,_] => 5 | [3,5,_] => 2 | _ => 0

def bigPrefixes : List (List ℕ) := [[3,3],[3,4],[3,5],[3,6],[4,4],[3,3,3]]

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)

include hf hd hk in
theorem big_corner (d : G.Dart) (hbig : 42 ≤ faceSize r d) :
    (∃ p ∈ bigPrefixes, faceVector r d.fst = p ++ [faceSize r d]) ∧
      curvature r d.fst = (faceSize r d : ℚ)⁻¹ + bigBonus (faceVector r d.fst) / 60 := by
  obtain ⟨t, ht, m, hm, hv, he⟩ := vertex_row r hf d.fst (hd _) (hk _)
  have hmem := (mem_faceVector_iff r d.fst (faceSize r d)).mpr ⟨d, rfl, rfl⟩
  have small : ∀ t ∈ faceRows, ∀ a ∈ t.initial, a < 42 := by decide
  rw [hv, List.mem_append, List.mem_singleton] at hmem
  obtain rfl : faceSize r d = m := hmem.resolve_left (fun h => (small t ht _ h).not_ge hbig)
  have pos := (endpoints t ht _ (by omega)).1.mp (he ▸ hk _)
  have rows : ∀ t ∈ faceRows, t.largestAllowed = none ∨
      ∃ u, t.largestAllowed = some u ∧ u < 42 := by decide
  have unbounded : t.largestAllowed = none := by
    rcases rows t ht with h | ⟨u, h, hu⟩
    · exact h
    · simp [h] at pos
      omega
  have uncapped : ∀ t ∈ faceRows, t.largestAllowed = none → t.initial ∈ bigPrefixes := by decide
  have hp := uncapped t ht unbounded
  refine ⟨⟨_, hp, hv⟩, ?_⟩
  rw [he, hv]
  simp only [bigPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h <;> rw [h] <;> norm_num [prefixBase, bigBonus] <;> ring

include hf hd hk in
/-- The ring's bonus and the entire curvature outside the ring use exactly
one unit between them. The other unit is the M equal contributions of 1/M. -/
theorem big_ring_balance
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (a : G.Dart) (ha : 42 ≤ faceSize r a) :
    let s := (boundaryDarts r a).image fun d => d.fst
    (∑ v ∈ s, (bigBonus (faceVector r v) : ℚ)) / 60 + ∑ v ∈ sᶜ, curvature r v = 1 := by
  classical
  let s := (boundaryDarts r a).image fun d => d.fst
  have pt (v : Fin n) (hv : v ∈ s) :
      curvature r v = (faceSize r a : ℚ)⁻¹ + bigBonus (faceVector r v) / 60 := by
    obtain ⟨d, hm, rfl⟩ := Finset.mem_image.mp hv
    have sz := faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp hm)
    rw [sz]
    exact (big_corner r hf hd hk d (sz ▸ ha)).2
  have size : s.card = faceSize r a := largeFace_boundary_card r hf hd hk a (by omega)
  have nz : (faceSize r a : ℚ) ≠ 0 := by exact_mod_cast (by omega : faceSize r a ≠ 0)
  have h := Finset.sum_add_sum_compl s (curvature r)
  rw [gaussBonnet G r he, Finset.sum_congr rfl pt, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, size, mul_inv_cancel₀ nz, ← Finset.sum_div] at h
  change _ / 60 + ∑ v ∈ sᶜ, curvature r v = 1
  linarith only [h]

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- The two exceptional face vectors in Ghidelli's discharging argument. -/
def Diamond (l : List ℕ) := l = [5,6,7] ∨ l = [3,3,5,7]

private abbrev Word := List ℕ
private abbrev Transitions := List (Word × Word)

private def words : List Word :=
  (([5,6,7] : Word).permutations' ++ ([3,3,5,7] : Word).permutations').eraseDups

private def side (x : Word) : ℕ := x[0]!
private def turn (x : Word) : Word := x.rotate 1

private def initial : Transitions :=
  ((words.product words).filter fun (x,y) => side x == side y &&
    words.any fun u => turn u == y && side u == side (turn x))

private def walk (edges : Transitions) : ℕ → Word → Word → Bool
  | 0, x, z => x == z
  | k+1, x, z => edges.any fun (a,b) => a == x && walk edges k b z

/-- The edge lies on a closed walk of the face size. The reverse dart
must pass the same check for the face on the other side of the edge. -/
private def prune (edges : Transitions) : Transitions :=
  let cycles := edges.filter fun (x,y) => walk edges (side x - 1) y x
  cycles.filter fun (x,y) => cycles.any fun (u,v) => turn u == y && turn x == v

set_option maxHeartbeats 1500000 in
private theorem empty_after_pruning : prune (prune (prune initial)) = [] := by decide +kernel

private theorem walk_sound {D : Type} (p : Equiv.Perm D) (w : D → Word)
    (es : Transitions) (h : ∀ d, (w d, w (p d)) ∈ es) (d : D) (k : ℕ) :
    walk es k (w d) (w ((p ^ k) d)) = true := by
  induction k generalizing d with
  | zero => simp [walk]
  | succ k ih =>
    apply List.any_eq_true.mpr
    refine ⟨(w d, w (p d)), h d, ?_⟩
    simpa [pow_succ, Equiv.Perm.mul_apply] using ih (p d)

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

private noncomputable def angular (d : G.Dart) : Word := by
  classical
  exact (r.toList d).map (faceSize r)

private theorem angular_turn (d : G.Dart) : angular r (r d) = turn (angular r d) := by
  classical
  have h := r.toList_pow_apply_eq_rotate d 1
  simpa [angular, turn, List.map_rotate] using congrArg (List.map (faceSize r)) h

private theorem angular_spec (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hall : ∀ v, Diamond (faceVector r v)) (d : G.Dart) :
    angular r d ∈ words ∧ side (angular r d) = faceSize r d := by
  classical
  have witness (k : ℕ) (hk : k = 5 ∨ k = 7) : ∃ e : G.Dart, e.fst = d.fst ∧ faceSize r e = k := by
    apply (mem_faceVector_iff r d.fst k).mp
    rcases hall d.fst with h|h <;> rcases hk with rfl|rfl <;> simp [h]
  have hd : d ∈ r.support := by
    apply Equiv.Perm.mem_support.mpr
    intro heq
    obtain ⟨a, ha, h5⟩ := witness 5 (Or.inl rfl)
    obtain ⟨b, hb, h7⟩ := witness 7 (Or.inr rfl)
    have ea := ((hr d a).mpr ha.symm).eq_of_left heq
    have eb := ((hr d b).mpr hb.symm).eq_of_left heq
    grind
  let s := Finset.univ.filter (fun e : G.Dart => e.fst = d.fst)
  have eqs : (r.toList d).toFinset = s := by
    ext e
    simp [s, Equiv.Perm.mem_toList_iff, hd, hr, eq_comm]
  have eqm : (↑(r.toList d) : Multiset G.Dart) = s.val := by
    rw [← eqs, List.toFinset_val, List.dedup_eq_self.mpr (r.nodup_toList d)]
  have perm : (angular r d).Perm (faceVector r d.fst) := by
    apply Multiset.coe_eq_coe.mp
    change ((r.toList d).map (faceSize r) : Multiset ℕ) =
      (((s.val.map (faceSize r)).sort (· ≤ ·)) : Multiset ℕ)
    rw [Multiset.sort_eq, ← Multiset.map_coe, eqm]
  constructor
  · simp only [words, List.mem_eraseDups, List.mem_append, List.mem_permutations']
    rcases hall d.fst with h|h
    · exact Or.inl (h ▸ perm)
    · exact Or.inr (h ▸ perm)
  · have hlen := r.length_toList_pos_of_mem_support d hd
    have hlen' : 0 < ((r.toList d).map (faceSize r)).length := by rw [List.length_map]; exact hlen
    unfold side angular
    rw [getElem!_pos ((r.toList d).map (faceSize r)) 0 hlen', List.getElem_map, r.toList_getElem_zero d hd]

private theorem face_period (d : G.Dart) : (faceSuccessor r ^ faceSize r d) d = d := by
  classical
  let p := faceSuccessor r
  let s := boundaryDarts r d
  have mem (b : G.Dart) : b ∈ s ↔ p.SameCycle d b := mem_boundaryDarts r
  have cyc : p.IsCycleOn (s : Set G.Dart) := by
    refine ⟨⟨?_, p.injective.injOn, ?_⟩, ?_⟩
    · intro b hb
      exact (mem _).mpr ((mem _).mp hb).apply_right
    · intro b hb
      exact ⟨p.symm b, (mem _).mpr ((mem _).mp hb).symm_apply_right, p.apply_symm_apply b⟩
    · intro b hb c hc
      exact ((mem _).mp hb).symm.trans ((mem _).mp hc)
  rw [← card_boundaryDarts]
  exact cyc.pow_card_apply ((mem _).mpr (Equiv.Perm.SameCycle.rfl))

/-- No nonempty rotation system can consist entirely of diamond vertices. -/
theorem exists_nonDiamond [Nonempty (Fin n)] (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) : ∃ v, ¬ Diamond (faceVector r v) := by
  classical
  by_contra! hall
  let p := faceSuccessor r
  let w := angular r
  have hw := angular_spec r hr hall
  have t (d : G.Dart) : turn (w d) = w (r d) := (angular_turn r d).symm
  have hsize (d : G.Dart) : side (w d) = faceSize r d := (hw d).2
  have same (d : G.Dart) : faceSize r d = faceSize r (p d) :=
    faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right
  have other (d : G.Dart) : p d.symm = r d := congrArg r d.symm_symm
  have hinit (d : G.Dart) : (w d, w (p d)) ∈ initial := by
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨(hw _).1, (hw _).1⟩, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr (by simp only [hsize, ← same d]), List.any_eq_true.mpr ?_⟩
    refine ⟨w d.symm, (hw _).1, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (t _), beq_iff_eq.mpr ?_⟩⟩
    rw [t, hsize, hsize]
    simpa only [other] using same d.symm
  have step (es : Transitions) (h : ∀ d, (w d, w (p d)) ∈ es) (d : G.Dart) :
      (w d, w (p d)) ∈ prune es := by
    have close (e : G.Dart) : walk es (side (w e) - 1) (w (p e)) (w e) = true := by
      have hlen := hf e
      have he := face_period r e
      have heq : (p ^ (faceSize r e - 1)) (p e) = e := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega)]
        exact he
      simpa only [hsize, heq] using walk_sound p w es h (p e) (faceSize r e - 1)
    let cycles := es.filter fun (x,y) => walk es (side x - 1) y x
    have hcy (e : G.Dart) : (w e, w (p e)) ∈ cycles := List.mem_filter.mpr ⟨h e, close e⟩
    refine List.mem_filter.mpr ⟨hcy _, List.any_eq_true.mpr ?_⟩
    refine ⟨(w d.symm, w (p d.symm)), hcy _, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (t _), ?_⟩⟩
    apply beq_iff_eq.mpr
    simpa only [other] using t d
  let v : Fin n := Classical.choice inferInstance
  obtain ⟨d, _, _⟩ := (mem_faceVector_iff r v 5).mp (by rcases hall v with h|h <;> simp [h])
  have impossible := step _ (step _ (step _ hinit)) d
  simp [empty_after_pruning] at impossible

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private theorem cyclic_on_orbit {α : Type} [Fintype α] (p : Equiv.Perm α) (a : α)
    [DecidablePred (p.SameCycle a)] :
    p.IsCycleOn (Finset.univ.filter (p.SameCycle a) : Finset α) := by
  let s := Finset.univ.filter (p.SameCycle a)
  have mem (b : α) : b ∈ s ↔ p.SameCycle a b := by simp [s]
  change p.IsCycleOn (s : Set α)
  refine ⟨⟨?_, p.injective.injOn, ?_⟩, ?_⟩
  · intro b hb
    exact (mem _).mpr ((mem _).mp hb).apply_right
  · intro b hb
    exact ⟨p.symm b, (mem _).mpr ((mem _).mp hb).symm_apply_right, p.apply_symm_apply b⟩
  · intro b hb c hc
    exact ((mem _).mp hb).symm.trans ((mem _).mp hc)

/-- The neighbors across the five sides of a pentagon would have to
alternate between hexagons and heptagons. -/
theorem not_all_five_six_seven {n : ℕ} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)}
    (r : Equiv.Perm G.Dart) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) : ¬ ∀ v, faceVector r v = [5,6,7] := by
  classical
  intro hall
  let p := faceSuccessor r
  have psize (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r (Equiv.Perm.SameCycle.rfl.apply_right : p.SameCycle d (p d))).symm
  have localPair (d : G.Dart) (h5 : faceSize r d = 5) :
      (faceSize r (r d) = 6 ↔ faceSize r (r.symm d) ≠ 6) := by
    let s := Finset.univ.filter (r.SameCycle d)
    have cy : r.IsCycleOn (s : Set G.Dart) := cyclic_on_orbit r d
    have hd : d ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
    have hdegree := (faceVector_spec r d.fst hf).2.2.1
    rw [hall] at hdegree
    have hs : s.card = 3 := by
      change (Finset.univ.filter (r.SameCycle d)).card = 3
      simp_rw [hr, eq_comm (a := d.fst)]
      rw [G.dart_fst_fiber_card_eq_degree, ← G.card_neighborSet_eq_degree,
        ← Nat.card_eq_fintype_card]
      exact hdegree.symm
    have cube := cy.pow_card_apply hd
    rw [hs] at cube
    have backward : r (r d) = r.symm d := by
      apply r.injective
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply,
        r.apply_symm_apply] using cube
    have occurs (k : ℕ) (hmem : k ∈ ([6,7] : List ℕ)) :
        faceSize r (r d) = k ∨ faceSize r (r.symm d) = k := by
      have h : k ∈ faceVector r d.fst := by rw [hall]; exact List.mem_cons_of_mem _ hmem
      obtain ⟨b, hb, hk⟩ := (mem_faceVector_iff r d.fst k).mp h
      have hb' : b ∈ s := by simpa [s, hr] using hb.symm
      obtain ⟨i, hi, hpow⟩ := cy.exists_pow_eq hd hb'
      rw [hs] at hi
      have hne : k ≠ 5 := by simp at hmem; omega
      interval_cases i <;> subst b
      · simp [h5] at hk; omega
      · exact Or.inl (by simpa using hk)
      · exact Or.inr (by simpa only [pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, backward] using hk)
    have a := occurs 6 (by decide)
    have b := occurs 7 (by decide)
    omega
  have flip (d : G.Dart) (h5 : faceSize r d = 5) :
      faceSize r (p d).symm = 6 ↔ faceSize r d.symm ≠ 6 := by
    have h := localPair (p d) ((psize d).trans h5)
    have back : r.symm (p d) = d.symm := r.symm_apply_apply _
    have fwd : faceSize r (r (p d)) = faceSize r (p d).symm := psize (p d).symm
    rwa [back, fwd] at h
  let v : Fin n := Classical.choice inferInstance
  obtain ⟨d, _, h5⟩ := (mem_faceVector_iff r v 5).mp (by simp [hall])
  have cyp : p.IsCycleOn ((boundaryDarts r d : Finset _) : Set _) := cyclic_on_orbit p d
  have period := cyp.pow_card_apply ((mem_boundaryDarts r).mpr (Equiv.Perm.SameCycle.refl p d))
  rw [card_boundaryDarts, h5] at period
  have hret : p (p (p (p (p d)))) = d := by
    simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using period
  have h₀ := flip d h5
  have h₁ := flip (p d) (by simp only [psize, h5])
  have h₂ := flip (p (p d)) (by simp only [psize, h5])
  have h₃ := flip (p (p (p d))) (by simp only [psize, h5])
  have h₄ := flip (p (p (p (p d)))) (by simp only [psize, h5])
  rw [hret] at h₄
  tauto

private theorem pentagonal_vertex {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 5 ≤ faceSize r d) (v : Fin n) (hd : 3 ≤ Nat.card (G.neighborSet v))
    (hk : 0 < curvature r v) :
    Nat.card (G.neighborSet v) = 3 ∧
    ((faceVector r v = [5,6,7] ∧ curvature r v = 1/105) ∨ 1/90 ≤ curvature r v) := by
  have h₃ (d : G.Dart) : 3 ≤ faceSize r d := by have := hf d; omega
  obtain ⟨t, ht, m, hm, hv, he⟩ := vertex_row r h₃ v hd hk
  have allFive (k : ℕ) (h : k ∈ t.initial) : 5 ≤ k := by
    have h' : k ∈ faceVector r v := by rw [hv]; exact List.mem_append_left _ h
    obtain ⟨d, _, rfl⟩ := (mem_faceVector_iff r v k).mp h'
    exact hf d
  have rows : ∀ t ∈ faceRows, (∀ k ∈ t.initial, 5 ≤ k) →
      t = ⟨[5,5], some 9, some 10⟩ ∨ t = ⟨[5,6], some 7, some 7⟩ := by decide
  have hpos := (endpoints t ht m (by omega)).1.mp (he ▸ hk)
  have deg := (faceVector_spec r v h₃).2.2.1
  rw [hv] at deg
  rcases rows t ht allFive with rfl | rfl
  · change m ≤ 9 at hpos
    refine ⟨by simpa using deg.symm, Or.inr ?_⟩
    have hi := inv_anti₀ (b := (m : ℚ)) (a := (9 : ℚ))
      (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hpos)
    norm_num [prefixBase] at he hi
    linarith
  · change m ≤ 7 at hpos
    refine ⟨by simpa using deg.symm, ?_⟩
    by_cases hm7 : m = 7
    · subst m
      exact Or.inl ⟨hv, by norm_num [prefixBase] at he; exact he⟩
    · have hi := inv_anti₀ (b := (m : ℚ)) (a := (6 : ℚ))
        (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast (show m ≤ 6 by omega))
      norm_num [prefixBase] at he hi
      exact Or.inr (by linarith)

/-- The sharp upper bound holds for every map whose faces have at least
five sides. This case needs only Gauss–Bonnet and the odd pentagon obstruction. -/
theorem bound_of_faces_ge_five {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 5 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) : n ≤ 208 := by
  classical
  have vertex (v : Fin n) := pentagonal_vertex r hf v (hd v) (hk v)
  have pos (v : Fin n) : 0 ≤ curvature r v - 1/105 := by
    rcases (vertex v).2 with ⟨_, h⟩ | h <;> linarith
  have total : ∑ v, (curvature r v - 1/105) = 2 - (n : ℚ)/105 := by
    simp [Finset.sum_sub_distrib, gaussBonnet G r he, nsmul_eq_mul, div_eq_mul_inv]
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun v _ => pos v)
  rw [total] at hsum
  have bound : n ≤ 210 := by exact_mod_cast (by linarith : (n : ℚ) ≤ 210)
  have degree (v : Fin n) : G.degree v = 3 := by
    simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using (vertex v).1
  have hand := G.sum_degrees_eq_twice_card_edges
  simp [degree] at hand
  by_contra! h
  have hn : n = 210 := by omega
  subst n
  apply not_all_five_six_seven r hr (fun d => by have := hf d; omega)
  intro v
  have hle := Finset.single_le_sum (f := fun w => curvature r w - 1/105)
    (fun w _ => pos w) (Finset.mem_univ v)
  rw [total] at hle
  rcases (vertex v).2 with ⟨hv, _⟩ | hcurv
  · exact hv
  · norm_num at hle
    linarith

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private def eightCheck (t : FaceRow) : Bool :=
  (List.range 9).all fun m => decide (
    3 ≤ m → (∀ a ∈ t.initial, a ≤ m) → 0 < prefixBase t.initial + (m : ℚ)⁻¹ →
    (prefixBase t.initial + (m : ℚ)⁻¹ = 1/105 ∧
      (t.initial ++ [m] = [5,6,7] ∨ t.initial ++ [m] = [3,3,5,7])) ∨
    prefixBase t.initial + (m : ℚ)⁻¹ = 1/56 ∨
    1/40 ≤ prefixBase t.initial + (m : ℚ)⁻¹)

private theorem smallFace_data {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 8)
    (v : Fin n) (hd : 3 ≤ Nat.card (G.neighborSet v)) (hk : 0 < curvature r v) :
    (curvature r v = 1/105 ∧ Diamond (faceVector r v)) ∨
      curvature r v = 1/56 ∨ 1/40 ≤ curvature r v := by
  obtain ⟨t, ht, m, hm, hv, he⟩ := vertex_row r hf v hd hk
  have hs := (faceVector_spec r v hf).1
  rw [hv, List.pairwise_append] at hs
  have horder : ∀ a ∈ t.initial, a ≤ m := fun a ha => hs.2.2 a ha m (by simp)
  have hmem : m ∈ faceVector r v := by simp [hv]
  obtain ⟨d, _, hd'⟩ := (mem_faceVector_iff r v m).mp hmem
  have hbound := hb d
  have checked : faceRows.all eightCheck = true := by
    norm_num [faceRows, eightCheck, prefixBase, List.all_cons,
      show List.range 9 = [0,1,2,3,4,5,6,7,8] from rfl]
  have ht' : eightCheck t = true := List.all_eq_true.mp checked t ht
  unfold eightCheck at ht'
  have hm' := List.all_eq_true.mp ht' m (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hm'
  rw [he] at hk ⊢
  rw [hv]
  exact hm' hm horder hk

theorem smallFace_gap {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 8)
    (v : Fin n) (hd : 3 ≤ Nat.card (G.neighborSet v)) (hk : 0 < curvature r v) :
    curvature r v = 1/105 ∨ curvature r v = 1/56 ∨ 1/40 ≤ curvature r v :=
  (smallFace_data r hf hb v hd hk).imp And.left id

/-- With no face larger than an octagon, total curvature allows at most
210 vertices. Equality forces every vertex to have curvature exactly 1/105. -/
theorem smallFace_bound {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 8)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v) :
    n ≤ 210 ∧ (n = 210 → ∀ v, curvature r v = 1/105) := by
  classical
  have hs := gaussBonnet G r he
  have lower (v : Fin n) : 0 ≤ curvature r v - 1/105 := by
    rcases smallFace_gap r hf hb v (hd v) (hk v) with h|h|h <;> linarith
  have total : ∑ v, (curvature r v - 1/105) = 2 - (n : ℚ)/105 := by
    simp [Finset.sum_sub_distrib, hs, nsmul_eq_mul, div_eq_mul_inv]
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun v _ => lower v)
  rw [total] at hsum
  constructor
  · exact_mod_cast (by linarith : (n : ℚ) ≤ 210)
  · rintro rfl v
    have hle := Finset.single_le_sum (f := fun w => curvature r w - 1/105)
      (fun w _ => lower w) (Finset.mem_univ v)
    rw [total] at hle
    linarith [lower v]

private theorem exclude_209_by_gap {V : Type} [Fintype V] (K : V → ℚ)
    (hc : Fintype.card V = 209) (hs : ∑ v, K v = 2)
    (gap : ∀ v, K v = 1/105 ∨ K v = 1/56 ∨ 1/40 ≤ K v) : False := by
  classical
  have lower (v : V) : 1/105 ≤ K v := by rcases gap v with h|h|h <;> linarith only [h]
  have total : ∑ v, (K v - 1/105) = 1/105 := by
    rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
    norm_num
  have types (v : V) : K v = 1/105 ∨ K v = 1/56 := by
    rcases gap v with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · have h' := Finset.single_le_sum (f := fun w => K w - 1/105)
          (fun w _ => sub_nonneg.mpr (lower w)) (Finset.mem_univ v)
      rw [total] at h'
      linarith only [h, h']
  let s := Finset.univ.filter fun v => K v = 1/56
  have point (v : V) : K v - 1/105 = if v ∈ s then 1/120 else 0 := by
    rcases types v with h|h <;> norm_num [s, h]
  simp_rw [point] at total
  have hcard : (s.card : ℚ) * (1/120) = 1/105 := by simpa [nsmul_eq_mul] using total
  have h₁ : 1 < s.card := by exact_mod_cast (by linarith only [hcard] : (1 : ℚ) < s.card)
  have h₂ : s.card < 2 := by exact_mod_cast (by linarith only [hcard] : (s.card : ℚ) < 2)
  omega

/-- If there are 209 vertices, at least one face has nine or more sides. -/
theorem face_ge_nine_of_209 {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) : ∃ d, 9 ≤ faceSize r d := by
  by_contra! hb
  exact exclude_209_by_gap (curvature r) (Fintype.card_fin _) (gaussBonnet G r he)
    (fun v => smallFace_gap r hf (fun d => Nat.le_of_lt_succ (hb d)) v (hd v) (hk v))

/-- Ghidelli's upper bound for maps whose faces have at most eight sides. -/
theorem bound_of_faces_le_eight {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 8)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v) :
    n ≤ 208 := by
  obtain ⟨upper, rigid⟩ := smallFace_bound r he hf hb hd hk
  by_contra! h
  obtain h209 | h210 : n = 209 ∨ n = 210 := by omega
  · subst n
    obtain ⟨d, h9⟩ := face_ge_nine_of_209 r he hf hd hk
    have := hb d
    omega
  · subst n
    obtain ⟨v, hv⟩ := exists_nonDiamond r hr hf
    rcases smallFace_data r hf hb v (hd v) (hk v) with ⟨_, hD⟩ | h56 | h40
    · exact hv hD
    · linarith only [h56, rigid rfl v]
    · linarith only [h40, rigid rfl v]

/-- Every positive spherical embedding of a hypothetical counterexample
contains both a triangle or quadrilateral and a face with at least nine sides. -/
theorem counterexample_face_sizes {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsPCC G)
    (hn : 209 ≤ n) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
    (∃ d, faceSize r d = 3 ∨ faceSize r d = 4) ∧ (∃ d, 9 ≤ faceSize r d) := by
  constructor
  · by_contra! hh
    have hb (d : G.Dart) : 5 ≤ faceSize r d := by
      have := hh d
      have := hf d
      omega
    have := bound_of_faces_ge_five r hr he hb h.2.1 hk
    omega
  · by_contra! hh
    have := bound_of_faces_le_eight r hr he hf (fun d => Nat.le_of_lt_succ (hh d)) h.2.1 hk
    omega

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

namespace Nonagon
/-- Record the sizes that need different transition costs. -/
def label : ℕ → Fin 5
  | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | _ => 0

/-- Lower bounds in units of 1/1260 for passing a corner of a nonagon.
The indices are the face sizes across the incoming and outgoing sides. -/
def toll (i j : Fin 5) : ℤ :=
  (![![23,23,99,99,98], ![23,99,65,23,-7], ![99,65,2,99,99],
    ![99,23,99,99,99], ![98,-7,99,99,99]] : Fin 5 → Fin 5 → ℤ) i j

private def distance (s : Fin 5) : ℕ → Fin 5 → ℤ
  | 0, t => if s = t then 0 else 1000
  | k+1, t =>
    let f := fun i => distance s k i + toll i t
    min (f 0) (min (f 1) (min (f 2) (min (f 3) (f 4))))

private theorem dist_step (s i t : Fin 5) (k : ℕ) :
    distance s (k+1) t ≤ distance s k i + toll i t := by
  fin_cases i <;> simp only [distance, min_le_iff]
  · exact Or.inl le_rfl
  · exact Or.inr (Or.inl le_rfl)
  · exact Or.inr (Or.inr (Or.inl le_rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))

private theorem diagonal : ∀ s : Fin 5, 18 ≤ distance s 9 s := by decide +kernel

/-- Every closed nine-step walk pays at least 18, even though some
individual transitions have negative cost. -/
theorem nine_walk (w : ℕ → Fin 5) (hc : w 9 = w 0) :
    18 ≤ ∑ i ∈ Finset.range 9, toll (w i) (w (i+1)) := by
  have path (k : ℕ) : distance (w 0) k (w k) ≤ ∑ i ∈ Finset.range k, toll (w i) (w (i+1)) := by
    induction k with
    | zero => simp [distance]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (dist_step (w 0) (w k) (w (k+1)) k).trans (add_le_add_left ih _)
  have h := path 9
  rw [hc] at h
  exact (diagonal (w 0)).trans h

def share (l : List ℕ) (K : ℚ) : ℚ :=
  (1260 * (K - 1/105) - 2 * l.count 10) / l.count 9

private def checkRow (t : FaceRow) : Bool :=
  (List.range 11).all fun m =>
    let l := t.initial ++ [m]
    let k := prefixBase t.initial + (m : ℚ)⁻¹
    decide ((∀ a ∈ t.initial, a ≤ m) → 3 ≤ m → 0 < k →
      (l.count 9 : ℚ) * share l k + 2 * l.count 10 ≤ 1260 * (k - 1/105)) &&
    (l.erase 9).all fun a => ((l.erase 9).erase a).all fun b =>
      decide ((∀ i ∈ t.initial, i ≤ m) → 3 ≤ m → 0 < k → 9 ∈ l →
        (toll (label a) (label b) : ℚ) ≤ share l k)

set_option maxHeartbeats 1600000 in
private theorem nonagonChargeChecked : faceRows.all checkRow = true := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 10)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)

include hf hb hd hk in
theorem budget (v : Fin n) :
    let l := faceVector r v
    let k := curvature r v
    (l.count 9 : ℚ) * share l k + 2 * l.count 10 ≤ 1260 * (k - 1/105) ∧
      ∀ a ∈ l.erase 9, ∀ b ∈ (l.erase 9).erase a, 9 ∈ l →
        (toll (label a) (label b) : ℚ) ≤ share l k := by
  obtain ⟨t, ht, m, hm, hv, he⟩ := vertex_row r hf v (hd v) (hk v)
  have hs := (faceVector_spec r v hf).1
  rw [hv, List.pairwise_append] at hs
  have ho : ∀ a ∈ t.initial, a ≤ m := fun a ha => hs.2.2 a ha m (by simp)
  have hmem : m ∈ faceVector r v := by simp [hv]
  obtain ⟨d, _, hx⟩ := (mem_faceVector_iff r v m).mp hmem
  have hu := hb d
  have h := List.all_eq_true.mp nonagonChargeChecked t ht
  unfold checkRow at h
  have cert := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  have pos := he ▸ hk v
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at cert
  dsimp only
  rw [hv, he]
  exact ⟨cert.1 ho hm pos, fun a ha b hb' => cert.2 a ha b hb' ho hm pos⟩

end Nonagon
end OMA.Ghidelli

namespace OMA.Ghidelli.Nonagon
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

theorem orbit_cycle {D : Type} [Fintype D] (p : Equiv.Perm D) (d : D)
    (s : Finset D) (mem : ∀ e, e ∈ s ↔ p.SameCycle d e) : p.IsCycleOn (s : Set D) := by
  refine ⟨⟨?_, p.injective.injOn, ?_⟩, ?_⟩
  · intro e he
    exact (mem _).mpr ((mem _).mp he).apply_right
  · intro e he
    exact ⟨p.symm e, (mem _).mpr ((mem _).mp he).symm_apply_right, p.apply_symm_apply e⟩
  · intro e he f hf
    exact ((mem _).mp he).symm.trans ((mem _).mp hf)

/-- The incident faces immediately before and after a dart both occur
in the vertex vector after removing the distinguished corner. -/
theorem corner (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) :
    let l := (faceVector r d.fst).erase (faceSize r d)
    let a := faceSize r (r.symm d)
    a ∈ l ∧ faceSize r (r d) ∈ l.erase a := by
  classical
  let s := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have mem (e : G.Dart) : e ∈ s ↔ r.SameCycle d e := by simp [s, hr, eq_comm]
  have cy := orbit_cycle r d s mem
  have dmem := (mem d).mpr Equiv.Perm.SameCycle.rfl
  have lo : 3 ≤ s.card := by
    simpa only [s, G.dart_fst_fiber_card_eq_degree, Nat.card_eq_fintype_card,
      G.card_neighborSet_eq_degree] using hd d.fst
  have nofix : r d ≠ d := by
    intro h
    have hh := (cy.pow_apply_eq dmem (n := 1)).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  have neback : r.symm d ≠ d := fun h => nofix (by simpa using (congrArg r h).symm)
  have nediff : r.symm d ≠ r d := by
    intro h
    have hh := (cy.pow_apply_eq dmem (n := 2)).mp (by simpa [pow_two] using (congrArg r h).symm)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  let triple : Finset G.Dart := {d, r.symm d, r d}
  have sub : triple ⊆ s := by
    intro e he
    simp only [triple, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact dmem
    · exact (mem _).mpr Equiv.Perm.SameCycle.rfl.symm_apply_right
    · exact (mem _).mpr Equiv.Perm.SameCycle.rfl.apply_right
  have le := Multiset.map_le_map (f := faceSize r) (Finset.val_le_iff.mpr sub)
  have left : triple.val = d ::ₘ r.symm d ::ₘ r d ::ₘ 0 := by
    simp [triple, neback.symm, nofix.symm, nediff]
  have hv : (↑(faceVector r d.fst) : Multiset ℕ) = s.val.map (faceSize r) := Multiset.sort_eq ..
  rw [left, ← hv] at le
  simp only [Multiset.map_cons, Multiset.map_zero] at le
  have h₁ := Multiset.erase_le_erase (faceSize r d) le
  simp only [Multiset.erase_cons_head, Multiset.coe_erase] at h₁
  have h₂ := Multiset.erase_le_erase (faceSize r (r.symm d)) h₁
  simp only [Multiset.erase_cons_head, Multiset.coe_erase] at h₂
  exact ⟨Multiset.subset_of_le h₁ (by simp), Multiset.subset_of_le h₂ (by simp)⟩

noncomputable def contribution (d : G.Dart) : ℚ :=
  if faceSize r d = 9 then share (faceVector r d.fst) (curvature r d.fst) else 0

theorem lap (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 10)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
    (d : G.Dart) :
    (if faceSize r d = 9 then (18 : ℚ) else 0) ≤
      ∑ i ∈ Finset.range 9, contribution r ((faceSuccessor r ^ i) d) := by
  classical
  let p := faceSuccessor r
  let x := fun i : ℕ => (p ^ i) d
  have sx (i : ℕ) : faceSize r (x i) = faceSize r d := by
    apply faceSize_eq_of_sameCycle r
    exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
  by_cases h : faceSize r d = 9
  · simp only [h, if_true]
    let w := fun i => label (faceSize r (r.symm (x i)))
    have period := (orbit_cycle p d (boundaryDarts r d) (fun _ => mem_boundaryDarts r)).pow_card_apply
      ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
    rw [card_boundaryDarts, h] at period
    have closed : w 9 = w 0 := by simp [w, x, period]
    have next (i : ℕ) : w (i+1) = label (faceSize r (r (x i))) := by
      have step : x (i+1) = p (x i) := by simp [x, pow_succ']
      have same : faceSize r (x i).symm = faceSize r (p (x i).symm) :=
        faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right
      have pp : p (x i).symm = r (x i) := congrArg r (x i).symm_symm
      change label (faceSize r (r.symm (x (i+1)))) = _
      rw [step, show r.symm (p (x i)) = (x i).symm from r.symm_apply_apply _, same, pp]
    have lower := nine_walk w closed
    calc
      (18 : ℚ) ≤ ∑ i ∈ Finset.range 9, (toll (w i) (w (i+1)) : ℚ) := by exact_mod_cast lower
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have h9 := (sx i).trans h
        obtain ⟨ha, hb'⟩ := corner r hr hd (x i)
        rw [h9] at ha hb'
        rw [next, contribution, h9, if_pos rfl]
        exact (budget r hf hb hd hk _).2 _ ha _ hb' ((mem_faceVector_iff r _ _).mpr ⟨_, rfl, h9⟩)
  · change (if faceSize r d = 9 then _ else _) ≤ ∑ i ∈ Finset.range 9, contribution r (x i)
    simp [contribution, sx, h]

end OMA.Ghidelli.Nonagon

namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Shifted curvature allocated at one endpoint of a triangle edge in Section 10. -/
def endpoint (a : ℕ) (K : ℚ) := if a ≤ 5 then (K - 2/209)/2 else K - 2/209

def Medium (m : ℕ) := m = 12 ∨ 14 ≤ m ∧ m ≤ 39
instance (m : ℕ) : Decidable (Medium m) := by unfold Medium; infer_instance

def Bad (a : ℕ) := 7 ≤ a ∧ a ≤ 11
instance (a : ℕ) : Decidable (Bad a) := by unfold Bad; infer_instance

/-- Ghidelli's special-vertex weight. Only the (3,7,8) and (3,7,9)
tips split their charge in the cases needed here. -/
def special (l : List ℕ) (K : ℚ) :=
  if l = [3,7,8] ∨ l = [3,7,9] then (K - 2/209)/2 else K - 2/209

private def endBound (m a : ℕ) (K : ℚ) : Prop :=
  (m = 12 ∨ a ≤ 10) ∧
  (if Bad a then (if m = 12 then (-1/500 : ℚ) else -39/5000) else 1/125) < endpoint a K
private instance (m a : ℕ) (K : ℚ) : Decidable (endBound m a K) := by unfold endBound; infer_instance

private def checks (a b : ℕ) (l : List ℕ) (K : ℚ) : Prop :=
  (Medium a → endBound a b K) ∧ (Medium b → endBound b a K) ∧
  (Bad a → Bad b → (if a ≤ 10 ∧ b ≤ 10 then (23/1000 : ℚ) else 1/200) < special l K)
private instance (a b : ℕ) (l : List ℕ) (K : ℚ) : Decidable (checks a b l K) := by
  unfold checks; infer_instance

private def arithmetic (t : FaceRow) : Bool := (List.range 42).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  decide ((∀ i ∈ t.initial, i ≤ m) → 3 ≤ m → 0 < K → 3 ∈ l →
    ∀ a ∈ l.erase 3, ∀ b ∈ (l.erase 3).erase a,
      checks a b l K)

set_option maxHeartbeats 3200000 in
private theorem certificate : faceRows.all arithmetic = true := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)

include hf hd hk in
private theorem cornerBound (v : Fin n) (a b : ℕ) (h₃ : 3 ∈ faceVector r v)
    (ha : a ∈ (faceVector r v).erase 3) (hb : b ∈ ((faceVector r v).erase 3).erase a) :
    checks a b (faceVector r v) (curvature r v) := by
  obtain ⟨t,ht,m,hm,vec,hK⟩ := vertex_row r hf v (hd v) (hk v)
  by_cases small : m < 42
  · have hs := (faceVector_spec r v hf).1
    rw [vec,List.pairwise_append] at hs
    have ord : ∀ i ∈ t.initial, i ≤ m := fun i hh => hs.2.2 i hh m (by simp)
    have c := List.all_eq_true.mp certificate t ht
    unfold arithmetic at c
    rw [vec] at ha hb h₃ ⊢
    rw [hK]
    exact (of_decide_eq_true (List.all_eq_true.mp c m (List.mem_range.mpr small)))
      ord hm (hK ▸ hk v) h₃ a ha b hb
  · obtain ⟨d,hv,hsz⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
    obtain ⟨⟨p,hp,eq⟩,_⟩ := big_corner r hf hd hk d (by omega)
    rw [hv,hsz] at eq
    have ma := List.mem_of_mem_erase ha
    have mb := List.mem_of_mem_erase (List.mem_of_mem_erase hb)
    rw [eq,List.mem_append,List.mem_singleton] at ma mb
    have short : ∀ l ∈ bigPrefixes, ∀ i ∈ l, i ≤ 6 := by decide
    have aa : a ≤ 6 ∨ a = m := ma.imp (short _ hp a) id
    have bb : b ≤ 6 ∨ b = m := mb.imp (short _ hp b) id
    unfold checks Medium Bad
    exact ⟨by omega,by omega,by omega⟩

noncomputable def side (d : G.Dart) := faceSize r d.symm

/-- The amount assigned to the underlying edge of a triangle with a medium
face on its other side, including the third vertex precisely in the bad/bad case. -/
noncomputable def edgeCharge (e : G.Dart) : ℚ :=
  let p := faceSuccessor r
  let a := side r (p (p e))
  let b := side r (p e)
  endpoint a (curvature r e.fst) + endpoint b (curvature r (p e).fst) +
    if Bad a ∧ Bad b then special (faceVector r (p (p e)).fst) (curvature r (p (p e)).fst) else 0

include hr hf hd hk in
theorem edgeCharge_gt (e : G.Dart) (h₃ : faceSize r e = 3)
    (hm : Medium (side r e)) :
    1/5000 < edgeCharge r e := by
  classical
  let p := faceSuccessor r
  have same (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have ac (d : G.Dart) : side r d = faceSize r (r d) := by
    have h := same d.symm
    rwa [show p d.symm = r d from congrArg r d.symm_symm,eq_comm] at h
  have corner (d : G.Dart) (hh : faceSize r d = 3) :
      let v := (p d).fst
      checks (side r d) (side r (p d)) (faceVector r v) (curvature r v) := by
    have h₁ := (same d).trans hh
    obtain ⟨h₂,h₃'⟩ := Nonagon.corner r hr hd (p d)
    rw [h₁,show r.symm (p d) = d.symm from r.symm_apply_apply _] at h₂ h₃'
    rw [← ac] at h₃'
    exact cornerBound r hf hd hk _ _ _ ((mem_faceVector_iff r _ _).mpr ⟨p d,rfl,h₁⟩) h₂ h₃'
  have lap := (Nonagon.orbit_cycle p e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,h₃] at lap
  have close : p (p (p e)) = e := by simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using lap
  have h₁ := (same e).trans h₃
  have h₂ := (same (p e)).trans h₁
  have base := (corner (p (p e)) h₂).2.1
  rw [close] at base
  obtain ⟨al,left⟩ := base hm
  obtain ⟨bl,right⟩ := (corner e h₃).1 hm
  have tip := (corner (p e) h₁).2.2
  change 1/5000 < endpoint (side r (p (p e))) (curvature r e.fst) +
    endpoint (side r (p e)) (curvature r (p e).fst) +
    (if Bad (side r (p (p e))) ∧ Bad (side r (p e)) then
      special (faceVector r (p (p e)).fst) (curvature r (p (p e)).fst) else 0)
  by_cases a : Bad (side r (p (p e))) <;> by_cases b : Bad (side r (p e)) <;>
    simp [a,b] at left right ⊢
  · have hh := tip b a
    by_cases m : side r e = 12
    · simp only [m,if_true] at left right
      split_ifs at hh <;> linarith only [left,right,hh]
    · simp only [if_neg m] at left right
      rw [if_pos ⟨bl.resolve_left m,al.resolve_left m⟩] at hh
      linarith only [left,right,hh]
  all_goals split_ifs at * <;> linarith only [left,right]

end OMA.Ghidelli.MediumFace

namespace OMA.Ghidelli.FaceTransfers
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Integer lower bounds for consecutive side labels around one face. -/
structure Rule where
  size : ℕ
  label : ℕ → Fin 4
  toll : Fin 4 → Fin 4 → ℤ
  rebate : ℚ

def five : Rule where
  size := 5
  label | 4 => 1 | 17 | 18 | 19 => 2 | 16 => 3 | _ => 0
  toll := ![![0,9,10,54],![9,30,-6,3],![10,-6,99,99],![54,3,99,99]]
  rebate := 0

def nine : Rule where
  size := 9
  label | 3 => 1 | 4 => 2 | 7 => 3 | _ => 0
  toll := ![![2,0,23,99],![0,23,23,49],![23,23,99,-7],![99,49,-7,99]]
  rebate := 1/10000

def eleven : Rule where
  size := 11
  label | 3 => 1 | 4 => 2 | 13 => 3 | _ => 0
  toll := ![![100,0,-3,100],![0,100,100,-10],![-3,100,100,0],![100,-10,0,100]]
  rebate := 0

/-- The odd boundary length forces at least one same-class transition,
which covers the negative transitions between a triangle and an 11-gon. -/
def thirteen : Rule where
  size := 13
  label | 3 | 4 => 1 | 11 => 2 | _ => 0
  toll := ![![12,0,12,12],![0,12,-1,0],![12,-1,12,12],![12,0,12,12]]
  rebate := 0

def nineteen : Rule where
  size := 19
  label | 4 => 1 | 5 => 2 | _ => 0
  toll := ![![0,79,38,99],![79,54,-3,99],![38,-3,99,99],![99,99,99,99]]
  rebate := 0

namespace Rule

/-- Split a walk into two shorter walks. Using balanced splits keeps
the finite kernel checks small even for a nineteen-sided face. -/
private inductive Steps | one | join (left right : Steps)

private def Steps.length : Steps → ℕ
  | .one => 1
  | .join a b => a.length + b.length

private def cost (R : Rule) : Steps → Fin 4 → Fin 4 → ℤ
  | .one, s, t => R.toll s t
  | .join a b, s, t =>
    let f := fun i => cost R a s i + cost R b i t
    min (f 0) (min (f 1) (min (f 2) (f 3)))

private theorem path (R : Rule) (steps : Steps) (w : ℕ → Fin 4) :
    R.cost steps (w 0) (w steps.length) ≤ ∑ i ∈ Finset.range steps.length, R.toll (w i) (w (i+1)) := by
  induction steps generalizing w with
  | one => simp [cost,Steps.length]
  | join a b ih jh =>
    have atMid (i : Fin 4) : R.cost (.join a b) (w 0) (w (a.length + b.length)) ≤
        R.cost a (w 0) i + R.cost b i (w (a.length + b.length)) := by
      fin_cases i <;> simp [cost]
    rw [Steps.length,Finset.sum_range_add]
    apply (atMid (w a.length)).trans
    have second := jh (fun i => w (a.length+i))
    simpa only [Nat.add_zero,Nat.add_assoc] using add_le_add (ih w) second

def Valid (R : Rule) : Prop := ∀ w : ℕ → Fin 4, w R.size = w 0 →
  R.size * R.rebate ≤ (∑ i ∈ Finset.range R.size, (R.toll (w i) (w (i+1)) : ℚ))/1260

private theorem certify (R : Rule) (steps : Steps) (size : steps.length = R.size)
    (test : ∀ i, R.size * R.rebate ≤ (R.cost steps i i : ℚ)/1260) : R.Valid := by
  intro w close
  have h := R.path steps w
  rw [size,close] at h
  have h' : (R.cost steps (w 0) (w 0) : ℚ) ≤
      ∑ i ∈ Finset.range R.size, (R.toll (w i) (w (i+1)) : ℚ) := by exact_mod_cast h
  linarith only [test (w 0),h']

def share (R : Rule) (prev x next : ℕ) : ℚ :=
  if x = R.size then (R.toll (R.label prev) (R.label next) : ℚ)/1260 - R.rebate else 0

variable {n : ℕ} {G : SimpleGraph (Fin n)} (R : Rule) (r : Equiv.Perm G.Dart)

noncomputable def charge (e : G.Dart) :=
  R.share (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))

open Classical in
theorem nonneg (valid : R.Valid) (positive : 0 < R.size) : 0 ≤ ∑ e, R.charge r e := by
  classical
  let p := faceSuccessor r
  have lower (e : G.Dart) : 0 ≤ ∑ i ∈ Finset.range R.size, R.charge r ((p^i) e) := by
    let x (i : ℕ) := (p^i) e
    have same (i : ℕ) : faceSize r (x i) = faceSize r e :=
      faceSize_eq_of_sameCycle r (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
    by_cases h : faceSize r e = R.size
    · let w (i : ℕ) := R.label (faceSize r (r.symm (x i)))
      have per := (Nonagon.orbit_cycle p e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
        ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
      rw [card_boundaryDarts,h] at per
      have close : w R.size = w 0 := by simp [w,x,per]
      have next (i : ℕ) : w (i+1) = R.label (faceSize r (r (x i))) := by
        have step : x (i+1) = p (x i) := by simp only [x,pow_succ',Equiv.Perm.mul_apply]
        have ac := faceSize_eq_of_sameCycle r (a := (x i).symm) Equiv.Perm.SameCycle.rfl.apply_right
        change R.label (faceSize r (r.symm (x (i+1)))) = _
        rw [step,show r.symm (p (x i)) = (x i).symm from r.symm_apply_apply _,ac,
          show faceSuccessor r (x i).symm = r (x i) from congrArg r (x i).symm_symm]
      have val (i : ℕ) : R.charge r (x i) = (R.toll (w i) (w (i+1)) : ℚ)/1260 - R.rebate := by
        simp [charge,share,same,h,next,w]
      change 0 ≤ ∑ i ∈ Finset.range R.size, R.charge r (x i)
      simp only [val,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul]
      linarith only [valid w close]
    · change 0 ≤ ∑ i ∈ Finset.range R.size, R.charge r (x i)
      simp [charge,share,same,h]
  have all := Finset.sum_nonneg (s := Finset.univ) (fun e _ => lower e)
  rw [Finset.sum_comm] at all
  have shift (i : ℕ) : (∑ e, R.charge r ((p^i) e)) = ∑ e, R.charge r e := Equiv.sum_comp _ _
  simp only [shift,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  exact nonneg_of_mul_nonneg_right all (Nat.cast_pos.mpr positive)

end Rule

private def twoSteps := Rule.Steps.join .one .one
private def fourSteps := Rule.Steps.join twoSteps twoSteps
private def eightSteps := Rule.Steps.join fourSteps fourSteps

set_option maxHeartbeats 3000000 in
private theorem valid : five.Valid ∧ nine.Valid ∧ eleven.Valid ∧ thirteen.Valid ∧ nineteen.Valid := by
  refine ⟨five.certify (.join fourSteps .one) rfl ?_,
    nine.certify (.join eightSteps .one) rfl ?_,
    eleven.certify (.join eightSteps (.join twoSteps .one)) rfl ?_,
    thirteen.certify (.join eightSteps (.join fourSteps .one)) rfl ?_,
    nineteen.certify (.join (.join eightSteps eightSteps) (.join twoSteps .one)) rfl ?_⟩
  all_goals decide +kernel

def share (a x b : ℕ) := five.share a x b + nine.share a x b + eleven.share a x b + thirteen.share a x b + nineteen.share a x b

theorem share_triangle (a b : ℕ) : share a 3 b = 0 := by
  simp [share,Rule.share,five,nine,eleven,thirteen,nineteen]

theorem share_at_large_corner {a x b : ℕ} (ha : a ≤ 6 ∨ 42 ≤ a) (hx : x ≤ 6 ∨ 42 ≤ x)
    (hb : b ≤ 6 ∨ 42 ≤ b) (h₅ : x = 5 → a ≠ 4 ∧ b ≠ 4) : share a x b = 0 := by
  have tag (m : ℕ) (h : m ≤ 6 ∨ 42 ≤ m) (ne : m ≠ 4) : five.label m = 0 := by
    simp only [five]; split <;> omega
  have h₉ : x ≠ nine.size := by change x ≠ 9; omega
  have h₁₁ : x ≠ eleven.size := by change x ≠ 11; omega
  have h₁₃ : x ≠ thirteen.size := by change x ≠ 13; omega
  have h₁₉ : x ≠ nineteen.size := by change x ≠ 19; omega
  by_cases h : x = five.size
  · obtain ⟨ha',hb'⟩ := h₅ h
    simp only [share,Rule.share,if_neg h₉,if_neg h₁₁,if_neg h₁₃,if_neg h₁₉,if_pos h,tag a ha ha',tag b hb hb',add_zero]
    norm_num [five]
  · simp [share,Rule.share,h,h₉,h₁₁,h₁₃,h₁₉]

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def charge (e : G.Dart) := share (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))

open Classical in
theorem total_nonneg : 0 ≤ ∑ e, charge r e := by
  change 0 ≤ ∑ e, ((five.charge r e + nine.charge r e) + eleven.charge r e + thirteen.charge r e + nineteen.charge r e)
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (five.nonneg r valid.1 (by decide)) (nine.nonneg r valid.2.1 (by decide)))
    (eleven.nonneg r valid.2.2.1 (by decide))) (thirteen.nonneg r valid.2.2.2.1 (by decide))) (nineteen.nonneg r valid.2.2.2.2 (by decide))

end OMA.Ghidelli.FaceTransfers

namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

def Covered : List ℕ → Prop
  | [3,a,m] => (Bad a ∧ Medium m) ∨ (a = 11 ∧ m = 13)
  | [4,7,9] | [4,5,17] | [4,5,18] | [4,5,19] | [4,6,11] => True
  | _ => False

private instance (l : List ℕ) : Decidable (Covered l) := by
  unfold Covered
  split <;> infer_instance

/-- Upper bound for the amount spent at a single triangle corner. The
opposite edge need not qualify to receive the optional special payment. -/
def cornerSpend (l : List ℕ) (K : ℚ) (prev x next : ℕ) : ℚ :=
  if x = 3 then
    (if Medium next then endpoint prev K else 0) +
    (if Medium prev then endpoint next K else 0) +
    (if Bad prev ∧ Bad next then max 0 (special l K) else 0)
  else FaceTransfers.share prev x next

private def ringSpend (l : List ℕ) (K : ℚ) (cyc : List ℕ) : ℚ :=
  if pos : 0 < cyc.length then
    let _ : NeZero cyc.length := ⟨pos.ne'⟩
    ∑ i : Fin cyc.length, cornerSpend l K (cyc.get (i-1)) (cyc.get i) (cyc.get (i+1))
  else 0

private def check (t : FaceRow) : Bool := (List.range 42).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  if (∀ i ∈ t.initial, i ≤ m) ∧ 3 ≤ m ∧ 0 < K ∧ (1/105 ≤ K ∨ Covered l) then
    l.permutations'.all fun w =>
      let C := ringSpend l K w
      decide (C ≤ K-1/105 ∧ (K < 1/105 → C < K-1/105))
  else true

set_option maxHeartbeats 9000000 in
private theorem mediumBudgetChecked : faceRows.all check = true := by decide +kernel

private theorem spend_ofFn {q : ℕ} [NeZero q] (f : Fin q → ℕ) (l : List ℕ) (K : ℚ) :
    ringSpend l K (List.ofFn f) =
      ∑ i : Fin q, cornerSpend l K (f (i-1)) (f i) (f (i+1)) := by
  unfold ringSpend
  split_ifs with h
  · apply Finset.sum_equiv (finCongr (List.length_ofFn)) (by simp)
    intro i _
    simp [List.get_eq_getElem]
    congr 2 <;> apply Fin.ext <;> simp [Fin.sub_def,Fin.add_def]
  · simp at h
    exact (NeZero.ne q h).elim

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

noncomputable def spend (d : G.Dart) := cornerSpend (faceVector r d.fst) (curvature r d.fst)
  (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))

/-- The original transfers spend no curvature at vertices of a large face. -/
theorem spend_zero_of_big (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (d : G.Dart) (hbig : 42 ≤ faceSize r d)
    (v : Fin n) (hv : d.fst = v) (e : G.Dart) (he : e.fst = v) : spend r e = 0 := by
  obtain ⟨⟨p,hp,hvec⟩,_⟩ := big_corner r hf hd hk d hbig
  rw [hv] at hvec
  have atV (e : G.Dart) (he : e.fst = v) : faceSize r e ≤ 6 ∨ 42 ≤ faceSize r e := by
    have h := (mem_faceVector_iff r v _).mpr ⟨e,he,rfl⟩
    rw [hvec,List.mem_append,List.mem_singleton] at h
    have tiny : ∀ l ∈ bigPrefixes, ∀ x ∈ l, x ≤ 6 := by decide
    exact h.elim (fun hh => Or.inl (tiny p hp _ hh)) (fun eq => Or.inr (eq ▸ hbig))
  have noPay (e : G.Dart) (he : e.fst = v) : spend r e = 0 := by
    have back := atV (r.symm e) (((hr _ _).mp (Equiv.Perm.SameCycle.rfl.symm_apply_right (f := r) (x := e))).symm.trans he)
    have front := atV (r e) (((hr _ _).mp (Equiv.Perm.SameCycle.rfl.apply_right (f := r) (x := e))).symm.trans he)
    have noM (a : ℕ) (h : a ≤ 6 ∨ 42 ≤ a) : ¬ Medium a := by unfold Medium; omega
    have noB (a : ℕ) (h : a ≤ 6 ∨ 42 ≤ a) : ¬ Bad a := by unfold Bad; omega
    have no4 (g : G.Dart) (hg : g.fst = v) (h5 : faceSize r e = 5) : faceSize r g ≠ 4 := by
      intro h4
      have a := (mem_faceVector_iff r v 5).mpr ⟨e,he,h5⟩
      have b := (mem_faceVector_iff r v 4).mpr ⟨g,hg,h4⟩
      rw [hvec,List.mem_append,List.mem_singleton] at a b
      have excl : ∀ l ∈ bigPrefixes, ¬ (5 ∈ l ∧ 4 ∈ l) := by decide
      exact excl p hp ⟨a.resolve_right (by omega),b.resolve_right (by omega)⟩
    have rt (g : G.Dart) (hg : r.SameCycle e g) : g.fst = v := ((hr _ _).mp hg).symm.trans he
    have noToll := FaceTransfers.share_at_large_corner back (atV e he) front
      (fun h => ⟨no4 _ (rt _ Equiv.Perm.SameCycle.rfl.symm_apply_right) h,
        no4 _ (rt _ Equiv.Perm.SameCycle.rfl.apply_right) h⟩)
    simp [spend,cornerSpend,noM _ front,noM _ back,noB _ back,noToll]
  exact noPay e he

open Classical in
/-- The total available curvature at a vertex covers every payment from its
corners. At a covered deficit vertex the inequality is strict. -/
theorem available (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) 
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
    (v : Fin n) (ok : 1/105 ≤ curvature r v ∨ Covered (faceVector r v)) :
    let C := ∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), spend r e
    C ≤ curvature r v - 1/105 ∧ (curvature r v < 1/105 → C < curvature r v - 1/105) := by
  classical
  by_cases badCap : ¬ ∀ e : G.Dart, e.fst = v → faceSize r e ≤ 41
  · push Not at badCap
    obtain ⟨d,hv,hbig⟩ := badCap
    obtain ⟨⟨p,hp,hvec⟩,_⟩ := big_corner r hf hd hk d hbig
    rw [hv] at hvec
    have noCover : ¬ Covered (faceVector r v) := by
      rw [hvec]
      simp only [bigPrefixes,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Covered,Bad]
    have floor := ok.resolve_right noCover
    have zero := Finset.sum_eq_zero (s := Finset.univ.filter fun e : G.Dart => e.fst = v)
      (fun e he => spend_zero_of_big r hr hf hd hk d hbig v hv e (Finset.mem_filter.mp he).2)
    dsimp only
    rw [zero]
    exact ⟨sub_nonneg.mpr floor,fun h => (floor.not_gt h).elim⟩
  have cap := not_not.mp badCap
  let s := Finset.univ.filter fun e : G.Dart => e.fst = v
  let q := s.card
  have deg : q = Nat.card (G.neighborSet v) := by
    simp [q,s,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have big : 3 ≤ q := deg ▸ hd v
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨d,mem⟩ := Finset.card_pos.mp (by change 0 < q; omega : 0 < s.card)
  have dv := (Finset.mem_filter.mp mem).2
  have cy := Nonagon.orbit_cycle r d s (fun e => by simp [s,hr,dv,eq_comm])
  let a (i : Fin q) := (r^i.val) d
  have modEq (j k : ℕ) : (r^j) d = (r^k) d ↔ j ≡ k [MOD q] := cy.pow_apply_eq_pow_apply mem
  have inj : Function.Injective a := by
    intro i j h
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using (modEq _ _).mp h
  let emb : Fin q ↪ G.Dart := ⟨a,inj⟩
  have image : Finset.univ.map emb = s := by
    ext e
    constructor
    · rintro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      exact cy.1.mapsTo.iterate i.val mem
    · intro he
      obtain ⟨j,hj,eq⟩ := cy.exists_pow_eq mem he
      exact Finset.mem_map.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,eq⟩
  have av (i : Fin q) : (a i).fst = v := by
    have h : emb i ∈ Finset.univ.map emb := Finset.mem_map.mpr ⟨_,Finset.mem_univ i,rfl⟩
    rw [image] at h
    exact (Finset.mem_filter.mp h).2
  have next (i : Fin q) : r (a i) = a (i+1) := by
    change r ((r^i.val) d) = (r^(i+1).val) d
    rw [← Equiv.Perm.mul_apply,← pow_succ']
    apply (modEq _ _).mpr
    simp [Fin.val_add,Nat.ModEq]
  have prev (i : Fin q) : r.symm (a i) = a (i-1) :=
    r.injective (by rw [r.apply_symm_apply,next,sub_add_cancel])
  let f (i : Fin q) := faceSize r (a i)
  let w := List.ofFn f
  have perm : w.Perm (faceVector r v) := by
    apply Multiset.coe_eq_coe.mp
    have hv : (↑(faceVector r v) : Multiset ℕ) = s.val.map (faceSize r) := Multiset.sort_eq ..
    rw [hv,← image]
    simp [w,f,emb,Finset.map_val,Function.comp_def]
  obtain ⟨t,ht,m,hm,vec,eq⟩ := vertex_row r hf v (hd v) (hk v)
  have hs := (faceVector_spec r v hf).1
  rw [vec,List.pairwise_append] at hs
  have ord : ∀ i ∈ t.initial, i ≤ m := fun i hh => hs.2.2 i hh m (by simp)
  obtain ⟨e,hev,hsz⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  have bound := cap e hev
  have c := List.all_eq_true.mp mediumBudgetChecked t ht
  unfold check at c
  have facts := List.all_eq_true.mp c m (List.mem_range.mpr (by omega))
  rw [if_pos ⟨ord,hm,eq ▸ hk v,by simpa only [←eq,←vec] using ok⟩] at facts
  have h := of_decide_eq_true (List.all_eq_true.mp facts w (List.mem_permutations'.mpr (vec ▸ perm)))
  rw [← eq,← vec] at h
  change (∑ e ∈ s, spend r e) ≤ _ ∧ (_ → (∑ e ∈ s, spend r e) < _)
  rw [← image,Finset.sum_map]
  simpa only [w,spend_ofFn,spend,Function.Embedding.coeFn_mk,emb,av,prev,next,f] using h

end OMA.Ghidelli.MediumFace

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

/-- Two different big faces exhaust the curvature. Every vertex lies on
one of them and contributes exactly its reciprocal face size. -/
theorem two_big_flat
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)
    (a b : G.Dart) (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b)
    (hne : ¬ (faceSuccessor r).SameCycle a b) (v : Fin n) :
    ∃ m, 42 ≤ m ∧ (m = faceSize r a ∨ m = faceSize r b) ∧
      (faceVector r v = [4,4,m] ∨ faceVector r v = [3,3,3,m] ∨ faceVector r v = [3,6,m]) := by
  classical
  let ring (e : G.Dart) := (boundaryDarts r e).image fun d => d.fst
  let pay (e : G.Dart) (w : Fin n) : ℚ := if w ∈ ring e then (faceSize r e : ℚ)⁻¹ else 0
  have atVertex {e : G.Dart} {w : Fin n} (hw : w ∈ ring e) :
      ∃ d : G.Dart, d.fst = w ∧ (faceSuccessor r).SameCycle e d := by
    obtain ⟨d, hs, hv⟩ := Finset.mem_image.mp hw
    exact ⟨d, hv, (mem_boundaryDarts r).mp hs⟩
  have sep {w : Fin n} (wa : w ∈ ring a) (wb : w ∈ ring b) : False := by
    obtain ⟨x, hx, cx⟩ := atVertex wa
    obtain ⟨y, hy, cy⟩ := atVertex wb
    have sx := faceSize_eq_of_sameCycle r cx
    have sy := faceSize_eq_of_sameCycle r cy
    have hxy := largeDart_injective r hf hd hk (a₁ := ⟨x, by omega⟩) (a₂ := ⟨y, by omega⟩)
      (hx.trans hy.symm)
    have eqxy : x = y := congrArg Subtype.val hxy
    exact hne (cx.trans (eqxy ▸ cy.symm))
  have one (e : G.Dart) (hm : 42 ≤ faceSize r e) : ∑ w, pay e w = 1 := by
    have sz : (ring e).card = faceSize r e := largeFace_boundary_card r hf hd hk e (by omega)
    have nz : (faceSize r e : ℚ) ≠ 0 := by exact_mod_cast (by omega : faceSize r e ≠ 0)
    simp [pay, sz, nsmul_eq_mul, nz]
  have here {e : G.Dart} (hm : 42 ≤ faceSize r e) {w : Fin n} (hw : w ∈ ring e) :
      (∃ p ∈ bigPrefixes, faceVector r w = p ++ [faceSize r e]) ∧
        curvature r w = (faceSize r e : ℚ)⁻¹ + bigBonus (faceVector r w) / 60 := by
    obtain ⟨d, rfl, hc⟩ := atVertex hw
    have sz := faceSize_eq_of_sameCycle r hc
    rw [sz]
    exact big_corner r hf hd hk d (sz ▸ hm)
  have nonneg (w : Fin n) : 0 ≤ curvature r w - (pay a w + pay b w) := by
    by_cases wa : w ∈ ring a
    · have wb : w ∉ ring b := sep wa
      simp [pay, wa, wb, (here ha wa).2]
      positivity
    by_cases wb : w ∈ ring b
    · simp [pay, wa, wb, (here hb wb).2]
      positivity
    · simpa [pay, wa, wb] using (hk w).le
  have hsum : ∑ w, (curvature r w - (pay a w + pay b w)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, gaussBonnet G r he, one a ha, one b hb]
    norm_num
  have eqv := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => nonneg w)).mp hsum v (Finset.mem_univ _)
  have classify {e : G.Dart} (hm : 42 ≤ faceSize r e) (hw : v ∈ ring e)
      (flat : curvature r v = (faceSize r e : ℚ)⁻¹) :
      faceVector r v = [4,4,faceSize r e] ∨ faceVector r v = [3,3,3,faceSize r e] ∨
        faceVector r v = [3,6,faceSize r e] := by
    obtain ⟨⟨p, hp, hv⟩, hK⟩ := here hm hw
    rw [flat, hv] at hK
    simp only [bigPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hv, bigBonus] at hK ⊢
  by_cases wa : v ∈ ring a
  · have wb : v ∉ ring b := sep wa
    exact ⟨_, ha, Or.inl rfl, classify ha wa (by simpa [pay, wa, wb, sub_eq_zero] using eqv)⟩
  by_cases wb : v ∈ ring b
  · exact ⟨_, hb, Or.inr rfl, classify hb wb (by simpa [pay, wa, wb, sub_eq_zero] using eqv)⟩
  simp [pay, wa, wb] at eqv
  exact False.elim ((hk v).ne' eqv)

/-- On a map covered by two big faces a triangle cannot meet a hexagon.
A hexagon across one side of a triangle would force big faces across
both other sides, giving their common vertex two big incidences. -/
theorem two_big_no_hex
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)
    (a b : G.Dart) (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b)
    (hne : ¬ (faceSuccessor r).SameCycle a b) (v : Fin n) :
    ∃ m, 42 ≤ m ∧ (m = faceSize r a ∨ m = faceSize r b) ∧
      (faceVector r v = [4,4,m] ∨ faceVector r v = [3,3,3,m]) := by
  classical
  let p := faceSuccessor r
  let side := fun e : G.Dart => faceSize r (r.symm e)
  have same (e : G.Dart) : faceSize r (p e) = faceSize r e :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have next (e : G.Dart) : side (p e) = faceSize r (r e) := by
    have h := same e.symm
    rw [show p e.symm = r e from congrArg r e.symm_symm] at h
    simpa only [side, show r.symm (p e) = e.symm from r.symm_apply_apply _] using h.symm
  have ends (e : G.Dart) (h : faceSize r e = 3) :
      let l := (faceVector r e.fst).erase 3
      side e ∈ l ∧ side (p e) ∈ l.erase (side e) := by
    rw [next]
    simpa only [side, h] using Nonagon.corner r hr hd e
  have hexPair {x y m : ℕ} (hh : 42 ≤ m) (h : x ∈ [6,m]) (h' : y ∈ ([6,m] : List ℕ).erase x) :
      (x = 6 ∧ y = m) ∨ (x = m ∧ y = 6) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have ne : 6 ≠ m := by omega
    rcases h with h|h <;> rw [h] at h' ⊢ <;> simp_all
  have rules (e : G.Dart) (h : faceSize r e = 3) :
      (side e = 6 → 42 ≤ side (p e)) ∧ (side (p e) = 6 → 42 ≤ side e) ∧
      ¬ (42 ≤ side e ∧ 42 ≤ side (p e)) := by
    obtain ⟨m, hm, _, h4 | h3 | h6⟩ := two_big_flat r he hf hd hk a b ha hb hne e.fst
    · have mem := (mem_faceVector_iff r e.fst 3).mpr ⟨e, rfl, h⟩
      simp [h4] at mem
      omega
    · obtain ⟨mem, mem'⟩ := ends e h
      rw [h3] at mem mem'
      change side e ∈ [3,3,m] at mem
      change side (p e) ∈ ([3,3,m] : List ℕ).erase (side e) at mem'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h₁|h₁|h₁ <;> rw [h₁] at mem' ⊢ <;>
        simp_all [show 3 ≠ m by omega] <;> omega
    · obtain ⟨mem, mem'⟩ := ends e h
      rw [h6] at mem mem'
      rcases hexPair hm mem mem' with h'|h' <;> omega
  obtain ⟨m, hm, hm', hs | ht | hx⟩ := two_big_flat r he hf hd hk a b ha hb hne v
  · exact ⟨m, hm, hm', Or.inl hs⟩
  · exact ⟨m, hm, hm', Or.inr ht⟩
  obtain ⟨e, hv, h₃⟩ := (mem_faceVector_iff r v 3).mp (by simp [hx])
  obtain ⟨mem, mem'⟩ := ends e h₃
  rw [hv, hx] at mem mem'
  have pair := hexPair hm mem mem'
  have h₁ := rules (p e) ((same _).trans h₃)
  have h₂ := rules (p (p e)) ((same _).trans ((same _).trans h₃))
  have cy := Nonagon.orbit_cycle p e (boundaryDarts r e) (fun _ => mem_boundaryDarts r)
  have per := cy.pow_card_apply ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts, h₃] at per
  have close : p (p (p e)) = e := by simpa [pow_succ', Equiv.Perm.mul_apply] using per
  rw [close] at h₂
  omega


/-- A connected map with two big faces has either only square corners
off the big faces, or only triangular corners. -/
theorem two_big_uniform
    (hc : G.Connected) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)
    (a b : G.Dart) (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b)
    (hne : ¬ (faceSuccessor r).SameCycle a b) :
    (∀ v, ∃ m ≥ 42, faceVector r v = [4,4,m]) ∨
    (∀ v, ∃ m ≥ 42, faceVector r v = [3,3,3,m]) := by
  classical
  have types := two_big_no_hex r hr he hf hd hk a b ha hb hne
  let sq (v : Fin n) := 4 ∈ faceVector r v
  have square (v : Fin n) (hv : sq v) : ∃ m ≥ 42, faceVector r v = [4,4,m] := by
    obtain ⟨m, hm, _, hs|ht⟩ := types v
    · exact ⟨m, hm, hs⟩
    · change 4 ∈ faceVector r v at hv
      simp [ht] at hv
      omega
  have propagate {v w : Fin n} (edge : G.Adj v w) (hv : sq v) : sq w := by
    let d : G.Dart := ⟨(v,w), edge⟩
    let p := faceSuccessor r
    have right (e : G.Dart) : faceSize r (p e) = faceSize r e :=
      (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
    have hfst : (p d).fst = w :=
      ((hr d.symm (p d)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
    apply (mem_faceVector_iff r w 4).mpr
    by_cases h : faceSize r d = 4
    · exact ⟨p d, hfst, (right d).trans h⟩
    obtain ⟨m, hm, ht⟩ := square v hv
    have here : faceSize r d ∈ faceVector r v := (mem_faceVector_iff r v _).mpr ⟨d, rfl, rfl⟩
    simp [ht, h] at here
    have pair := (Nonagon.corner r hr hd d).2
    have mem := List.mem_of_mem_erase pair
    change faceSize r (r d) ∈ (faceVector r v).erase (faceSize r d) at mem
    simp [ht, here, show 4 ≠ m by omega] at mem
    have across := right d.symm
    rw [show p d.symm = r d from congrArg r d.symm_symm] at across
    exact ⟨d.symm, rfl, across.symm.trans mem⟩
  by_cases existsSq : ∃ v, sq v
  · obtain ⟨u, hu⟩ := existsSq
    left
    intro v
    apply square v
    have reach := (G.reachable_iff_reflTransGen u v).mp (hc.preconnected u v)
    induction reach with
    | refl => exact hu
    | tail _ h ih => exact propagate h ih
  · right
    intro v
    obtain ⟨m, hm, _, hs|ht⟩ := types v
    · exact False.elim (existsSq ⟨v, by simp [sq, hs]⟩)
    · exact ⟨m, hm, ht⟩

end OMA.Ghidelli

namespace OMA.Ghidelli.Belt
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart}

structure Frame (r : Equiv.Perm G.Dart) (q s : ℕ) where
  big : Fin n → G.Dart
  root : ∀ v, (big v).fst = v
  bigSize : ∀ v, 12 ≤ faceSize r (big v)
  small : ∀ d, d ≠ big d.fst → faceSize r d = s
  rotate : ∀ d, (r d).fst = d.fst
  closes : ∀ d (i : ℕ), (r ^ i) d = d ↔ q ∣ i
  offsets : ∀ d, ∃ i < q, d = (r ^ i) (big d.fst)

theorem frameOfUniform {q s : ℕ} 
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)
    (hu : ∀ v, ∃ m ≥ 12, faceVector r v = List.replicate (q-1) s ++ [m])
    (hq : 1 ≤ q) : Nonempty (Frame r q s) := by
  classical
  have ex (v : Fin n) : ∃ d : G.Dart, d.fst = v ∧ 12 ≤ faceSize r d := by
    obtain ⟨m, hm, hv⟩ := hu v
    obtain ⟨d,hv',hs'⟩ := (mem_faceVector_iff r v m).mp (by simp [hv])
    exact ⟨d,hv',by omega⟩
  choose b root size using ex
  let fiber (v : Fin n) := Finset.univ.filter fun d : G.Dart => d.fst = v
  have card (v : Fin n) : (fiber v).card = q := by
    obtain ⟨m, _, hv⟩ := hu v
    have len := (faceVector_spec r v hf).2.2.1
    rw [hv] at len
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at len
    simpa [fiber, G.dart_fst_fiber_card_eq_degree, Nat.card_eq_fintype_card,
      G.card_neighborSet_eq_degree] using (show Nat.card (G.neighborSet v) = q by omega)
  have mem (d : G.Dart) (e : G.Dart) : e ∈ fiber d.fst ↔ r.SameCycle d e := by
    simp [fiber, hr, eq_comm]
  have cyc (d : G.Dart) := Nonagon.orbit_cycle r d (fiber d.fst) (mem d)
  refine ⟨⟨b,root,size,?_,fun d => ((hr d (r d)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm,?_,?_⟩⟩
  · intro d h
    obtain ⟨m, hm, hv⟩ := hu d.fst
    have inc := (mem_faceVector_iff r d.fst _).mpr ⟨d,rfl,rfl⟩
    rw [hv,List.mem_append,List.mem_singleton] at inc
    rcases inc with h'|h'
    · exact (List.eq_of_mem_replicate h')
    · exact (h (congrArg Subtype.val (largeDart_injective r hf hd hk
        (a₁ := ⟨d,by omega⟩) (a₂ := ⟨b d.fst,by have := size d.fst; omega⟩) (root _).symm))).elim
  · intro d i
    rw [← card d.fst]
    exact (cyc d).pow_apply_eq ((mem d d).mpr Equiv.Perm.SameCycle.rfl)
  · intro d
    have cc := cyc (b d.fst)
    rw [root] at cc
    have hb : b d.fst ∈ fiber d.fst := Finset.mem_filter.mpr ⟨Finset.mem_univ _,root _⟩
    have hd' : d ∈ fiber d.fst := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    obtain ⟨i,hi,he⟩ := cc.exists_pow_eq hb hd'
    exact ⟨i,by simpa [card] using hi,he.symm⟩


namespace Frame

variable {q s : ℕ} (f : Frame r q s)

abbrev step (v : Fin n) := (f.big v).snd
abbrev mate (v : Fin n) := (r (f.big v)).snd

private theorem big_next (hs : s < 12) (v : Fin n) :
    r (f.big v).symm = f.big (f.step v) := by
  have same := faceSize_eq_of_sameCycle r (a := f.big v) Equiv.Perm.SameCycle.rfl.apply_right
  change faceSize r (f.big v) = faceSize r (r (f.big v).symm) at same
  by_contra ne
  have rt : (r (f.big v).symm).fst = f.step v := f.rotate _
  have h := f.small (r (f.big v).symm) (by simpa only [rt] using ne)
  have := f.bigSize v
  omega

private theorem shifted_small (v : Fin n) {i : ℕ} (hi : ¬ q ∣ i) :
    faceSize r ((r ^ i) (f.big v)) = s := by
  apply f.small
  have root (j : ℕ) : ((r ^ j) (f.big v)).fst = v := by
    induction j with
    | zero => simpa using f.root v
    | succ j ih => simpa only [pow_succ',Equiv.Perm.mul_apply,f.rotate] using ih
  rw [root]
  exact fun h => hi ((f.closes _ _).mp h)

private theorem lap {e : G.Dart} {k : ℕ} (h : faceSize r e = k) :
    ((faceSuccessor r)^k) e = e := by
  classical
  rw [← h, ← card_boundaryDarts r e]
  exact (Nonagon.orbit_cycle _ e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)

private theorem opposite_small (hq : 2 ≤ q) (hs : s < 12) (v : Fin n) :
    faceSize r (f.big v).symm = s := by
  have ne : (f.big v).symm ≠ f.big (f.step v) := by
    intro h
    have hh := f.big_next hs v
    rw [h] at hh
    have one := (f.closes (f.big (f.step v)) 1).mp (by simpa using hh)
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    omega
  exact f.small _ ne

private theorem mate_involution_of_reverse
    (rev : ∀ v, (r (f.big v)).symm = r (f.big (f.mate v))) :
    Function.Involutive f.mate := by
  intro v
  have h := congrArg (fun d : G.Dart => d.snd) (rev v)
  exact h.symm.trans ((f.rotate _).trans (f.root v))


private theorem beltRecognitionAcross (e : G.Dart) : faceSize r e.symm = faceSize r (r e) := by
  have h := faceSize_eq_of_sameCycle r (a := e.symm) Equiv.Perm.SameCycle.rfl.apply_right
  simpa only [show faceSuccessor r e.symm = r e from congrArg r e.symm_symm] using h

private theorem closes_three (f : Frame r 3 4) (e : G.Dart) : r (r (r e)) = e := by
  simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using
    ((f.closes e 3).mpr dvd_rfl)

private theorem closes_four (f : Frame r 4 3) (e : G.Dart) : r (r (r (r e))) = e := by
  simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using
    ((f.closes e 4).mpr dvd_rfl)

private theorem square_reverse (f : Frame r 3 4) (v : Fin n) :
    (r (f.big v)).symm = r (f.big (f.mate v)) := by
  let e := r (f.big v)
  have h₁ : faceSize r e = 4 := f.shifted_small v (i := 1) (by decide)
  have h₂ : faceSize r (r e) = 4 := f.shifted_small v (i := 2) (by decide)
  have hy := (beltRecognitionAcross e).trans h₂
  have hz := (beltRecognitionAcross (r := r) e.symm).symm
  rw [SimpleGraph.Dart.symm_symm,h₁] at hz
  obtain ⟨i,hi,eq⟩ := f.offsets e.symm
  change e.symm = (r ^ i) (f.big (f.mate v)) at eq
  have big := f.bigSize (f.mate v)
  interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.one_apply,Equiv.Perm.mul_apply] at eq
  · rw [eq] at hy; omega
  · exact eq
  · rw [eq,f.closes_three] at hz; omega

private theorem triangle_cross (f : Frame r 4 3) (v : Fin n) :
    (r (r (f.big v)).symm).symm = r (r (f.big (f.step v))) := by
  let b := f.big v
  have h := lap (f.opposite_small (by decide) (by decide) v)
  change r (r (r b.symm.symm).symm).symm = b.symm at h
  rw [SimpleGraph.Dart.symm_symm] at h
  have eq := congrArg r h
  rw [f.big_next (by decide) v] at eq
  apply (r ^ 2).injective
  change r (r ((r (r b).symm).symm)) = r (r (r (r (f.big (f.step v)))))
  rw [eq,f.closes_four]

private theorem triangle_reverse (f : Frame r 4 3) (v : Fin n) :
    (r (f.big v)).symm = r (f.big (f.mate v)) := by
  let e := r (f.big v)
  have h₁ : faceSize r e = 3 := f.shifted_small v (i := 1) (by decide)
  have h₂ : faceSize r (r e) = 3 := f.shifted_small v (i := 2) (by decide)
  have hy := (beltRecognitionAcross e).trans h₂
  have hz := (beltRecognitionAcross (r := r) e.symm).symm
  rw [SimpleGraph.Dart.symm_symm,h₁] at hz
  have ht := beltRecognitionAcross (r := r) (r e.symm)
  rw [show (r e.symm).symm = _ from f.triangle_cross v] at ht
  have oth : faceSize r (r (r (f.big (f.step v)))) = 3 :=
    f.shifted_small _ (i := 2) (by decide)
  rw [oth] at ht
  obtain ⟨i,hi,eq⟩ := f.offsets e.symm
  change e.symm = (r ^ i) (f.big (f.mate v)) at eq
  have big := f.bigSize (f.mate v)
  interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.one_apply,Equiv.Perm.mul_apply] at eq
  · rw [eq] at hy; omega
  · exact eq
  · rw [eq,f.closes_four] at ht; omega
  · rw [eq,f.closes_four] at hz; omega

private theorem square_commute (f : Frame r 3 4) (v : Fin n) :
    f.step (f.mate (f.step v)) = f.mate v := by
  have h := lap (f.opposite_small (by decide) (by decide) v)
  let b := f.big v
  change r (r (r (r b.symm.symm).symm).symm).symm = b.symm at h
  rw [SimpleGraph.Dart.symm_symm] at h
  have eq := congrArg r h
  change r (r (r (r (r (f.big v)).symm).symm).symm) = r (f.big v).symm at eq
  rw [f.big_next (by decide) v,f.square_reverse v] at eq
  have eq' := congrArg r eq
  rw [f.closes_three] at eq'
  have back := congrArg SimpleGraph.Dart.symm eq'
  simp only [SimpleGraph.Dart.symm_symm,f.square_reverse] at back
  have ee := r.injective back
  have snd := congrArg (fun d : G.Dart => d.snd) ee
  exact snd.symm.trans ((f.rotate _).trans ((f.rotate _).trans (f.root _)))

private theorem triangle_commute (f : Frame r 4 3) (v : Fin n) :
    f.step (f.mate (f.step v)) = f.mate v := by
  have cross (w : Fin n) := f.triangle_cross w
  simp only [f.triangle_reverse] at cross
  have eq := congrArg SimpleGraph.Dart.symm (cross v)
  rw [SimpleGraph.Dart.symm_symm] at eq
  have h := cross (f.mate (f.step v))
  rw [f.mate_involution_of_reverse f.triangle_reverse (f.step v), ← eq] at h
  have same := r.injective (r.injective h)
  simpa only [f.root] using (congrArg (fun d : G.Dart => d.fst) same).symm


theorem step_injective (hs : s < 12) : Function.Injective f.step := by
  intro v w h
  have eq := r.injective ((f.big_next hs v).trans ((congrArg f.big h).trans (f.big_next hs w).symm))
  simpa only [SimpleGraph.Dart.symm_symm,f.root] using congrArg
    (fun d : G.Dart => d.symm.fst) eq

private theorem from_back (hs : s < 12) (e : G.Dart)
    (hb : r e = f.big e.fst) : f.step e.snd = e.fst := by
  have h : e.symm = f.big e.snd := by
    by_contra h'
    have small := f.small e.symm h'
    have same := beltRecognitionAcross (r := r) e
    rw [hb] at same
    have := f.bigSize e.fst
    omega
  exact (congrArg (fun d : G.Dart => d.snd) h).symm

private theorem triangle_diagonal (f : Frame r 4 3) (v : Fin n) :
    (r (r (f.big v))).snd = f.step (f.mate v) := by
  have h := f.triangle_cross (f.mate v)
  rw [f.triangle_reverse, f.mate_involution_of_reverse f.triangle_reverse v] at h
  exact (congrArg (fun d : G.Dart => d.fst) h).trans ((f.rotate _).trans ((f.rotate _).trans (f.root _)))

/-- The boundary successor and the transverse neighbor describe every edge.
In a triangular belt there is also an edge to the successor of the transverse neighbor. -/
theorem neighbors (shape : q = 3 ∧ s = 4 ∨ q = 4 ∧ s = 3) (v w : Fin n) :
    G.Adj v w ↔ f.step v = w ∨ f.step w = v ∨ f.mate v = w ∨
      (q = 4 ∧ f.step (f.mate v) = w) := by
  constructor
  · intro edge
    let d : G.Dart := ⟨(v,w),edge⟩
    obtain ⟨i,hi,h⟩ := f.offsets d
    change d = (r ^ i) (f.big v) at h
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.one_apply,Equiv.Perm.mul_apply] at h
      · exact Or.inl (congrArg (fun e : G.Dart => e.snd) h).symm
      · exact Or.inr (Or.inr (Or.inl (congrArg (fun e : G.Dart => e.snd) h).symm))
      · exact Or.inr (Or.inl (f.from_back (by decide) d (by
          change r d = f.big v; rw [h,f.closes_three])))
    · interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.one_apply,Equiv.Perm.mul_apply] at h
      · exact Or.inl (congrArg (fun e : G.Dart => e.snd) h).symm
      · exact Or.inr (Or.inr (Or.inl (congrArg (fun e : G.Dart => e.snd) h).symm))
      · right; right; right
        exact ⟨rfl,(f.triangle_diagonal v).symm.trans (congrArg (fun e : G.Dart => e.snd) h).symm⟩
      · exact Or.inr (Or.inl (f.from_back (by decide) d (by
          change r d = f.big v; rw [h,f.closes_four])))
  · rintro (h|h|h|⟨h₄,h⟩)
    · simpa only [← h,step,f.root] using (f.big v).adj
    · simpa only [← h,step,f.root] using (f.big w).adj.symm
    · simpa only [← h,mate,f.rotate,f.root] using (r (f.big v)).adj
    · obtain ⟨rfl,rfl⟩ := shape.resolve_left (by omega)
      simpa only [← h,← f.triangle_diagonal,f.rotate,f.root] using (r (r (f.big v))).adj


theorem transverse (shape : q = 3 ∧ s = 4 ∨ q = 4 ∧ s = 3) :
    Function.Involutive f.mate ∧ ∀ v, f.step (f.mate (f.step v)) = f.mate v := by
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨f.mate_involution_of_reverse f.square_reverse,f.square_commute⟩
  · exact ⟨f.mate_involution_of_reverse f.triangle_reverse,f.triangle_commute⟩

/-- Number a large face cyclically. A dart on a different large face
exhibits a vertex outside this numbering. -/
theorem cyclicRow (hs : s < 12) (a b : G.Dart)
    (ha : 12 ≤ faceSize r a) (hb : 12 ≤ faceSize r b)
    (hdiff : ¬ (faceSuccessor r).SameCycle a b)
    {k : ℕ} [NeZero k] (hk : faceSize r a = k) :
    ∃ L : Fin k → Fin n, Function.Injective L ∧ (∀ i, f.step (L i) = L (i+1)) ∧
      ∃ v, v ∉ Set.range L := by
  classical
  let p := faceSuccessor r
  let d (i : Fin k) : G.Dart := (p ^ i.val) a
  have same (i : Fin k) : p.SameCycle a (d i) := Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  have pick (e : G.Dart) (h : 12 ≤ faceSize r e) : f.big e.fst = e := by
    by_contra ne
    have := f.small e (Ne.symm ne)
    omega
  have bd (i : Fin k) : f.big (d i).fst = d i :=
    pick _ ((faceSize_eq_of_sameCycle r (same i)) ▸ ha)
  have cy := Nonagon.orbit_cycle p a (boundaryDarts r a) (fun _ => mem_boundaryDarts r)
  have am := (mem_boundaryDarts r).mpr (Equiv.Perm.SameCycle.rfl (f := p) (x := a))
  have powers (i j : ℕ) : (p ^ i) a = (p ^ j) a ↔ i ≡ j [MOD k] := by
    simpa only [card_boundaryDarts,hk] using cy.pow_apply_eq_pow_apply am (m := i) (n := j)
  refine ⟨fun i => (d i).fst,?_,?_,b.fst,?_⟩
  · intro i j eq
    have h := congrArg f.big eq
    rw [bd,bd] at h
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using (powers _ _).mp h
  · intro i
    change (f.big (d i).fst).snd = (d (i+1)).fst
    rw [bd]
    have h : p (d i) = d (i+1) := by
      change p ((p ^ i.val) a) = (p ^ (i+1).val) a
      rw [← Equiv.Perm.mul_apply,← pow_succ']
      apply (powers _ _).mpr
      simp [Fin.val_add,Nat.ModEq]
    exact (f.rotate (d i).symm).symm.trans (congrArg (fun e : G.Dart => e.fst) h)
  · rintro ⟨i,eq⟩
    have h := congrArg f.big eq
    change f.big (d i).fst = f.big b.fst at h
    rw [bd,pick b hb] at h
    exact hdiff (h ▸ same i)

end Frame

end OMA.Ghidelli.Belt

namespace OMA.Ghidelli.Belt
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Two cyclic rows, with a matching and optionally the diagonals of a triangular belt. -/
def Related {k : ℕ} [NeZero k] (diag : Prop) (x y : Fin k × Fin 2) : Prop :=
  if x.2 = y.2 then x.1 + 1 = y.1 ∨ y.1 + 1 = x.1
  else x.1 = y.1 ∨ diag ∧ (if x.2 = 0 then y.1 + 1 = x.1 else x.1 + 1 = y.1)

theorem coordinates {k : ℕ} [NeZero k] {V : Type} {G : SimpleGraph V} (hc : G.Connected)
    (S J : V → V) (hinj : Function.Injective S) (inv : Function.Involutive J)
    (turn : ∀ v, S (J (S v)) = J v) (diag : Prop)
    (adj : ∀ v w, G.Adj v w ↔ S v = w ∨ S w = v ∨ J v = w ∨ diag ∧ S (J v) = w)
    (L : Fin k → V) (li : Function.Injective L) (next : ∀ i, S (L i) = L (i+1))
    (outside : ∃ v, v ∉ Set.range L) :
    ∃ e : (Fin k × Fin 2) ≃ V, ∀ x y, G.Adj (e x) (e y) ↔ Related diag x y := by
  classical
  let R (i : Fin k) := J (L i)
  have ri : Function.Injective R := inv.injective.comp li
  have prev (i : Fin k) : S (R i) = R (i-1) := by
    have h := turn (L (i-1))
    simpa only [next,sub_add_cancel,R] using h
  let both (v : V) := v ∈ Set.range L ∨ v ∈ Set.range R
  have cover (v : V) : both v := by
    have base : both (L 0) := Or.inl ⟨0,rfl⟩
    have stable {u w : V} (hu : both u) (edge : G.Adj u w) : both w := by
      rcases hu with ⟨i,rfl⟩|⟨i,rfl⟩
      · rcases (adj _ _).mp edge with h|h|h|⟨_,h⟩
        · exact Or.inl ⟨_,(next i).symm.trans h⟩
        · exact Or.inl ⟨i-1,hinj (by simp [next,h])⟩
        · exact Or.inr ⟨i,h⟩
        · exact Or.inr ⟨i-1,(prev i).symm.trans h⟩
      · rcases (adj _ _).mp edge with h|h|h|⟨_,h⟩
        · exact Or.inr ⟨_,(prev i).symm.trans h⟩
        · exact Or.inr ⟨i+1,hinj (by simp [prev,h])⟩
        · exact Or.inl ⟨i,(inv (L i)).symm.trans h⟩
        · exact Or.inl ⟨i+1,(next i).symm.trans (by simpa only [R,inv (L i)] using h)⟩
    have reach := (G.reachable_iff_reflTransGen _ _).mp (hc.preconnected (L 0) v)
    induction reach with
    | refl => exact base
    | tail _ h ih => exact stable ih h
  have sep (i j : Fin k) : L i ≠ R j := by
    intro clash
    have go (t : ℕ) : R (j + (Fin.ofNat k t)) = L (i - (Fin.ofNat k t)) := by
      induction t with
      | zero => simpa using clash.symm
      | succ t ih =>
        apply hinj
        have addOne : Fin.ofNat k (t+1) = Fin.ofNat k t + 1 := by
          apply Fin.ext
          simp [Fin.val_add,Nat.add_mod]
        rw [prev,next,addOne]
        convert ih using 2 <;> abel
    obtain ⟨w,hw⟩ := outside
    rcases cover w with h|⟨l,rfl⟩
    · exact hw h
    · apply hw
      refine ⟨i-(l-j),?_⟩
      simpa using (go (l-j).val).symm
  let g (x : Fin k × Fin 2) := if x.2 = 0 then L x.1 else R x.1
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨i,c⟩ ⟨j,d⟩ h
      fin_cases c <;> fin_cases d <;> simp [g] at h ⊢
      all_goals first | exact li h | exact ri h | exact (sep _ _ h).elim | exact (sep _ _ h.symm).elim
    · intro v
      rcases cover v with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ⟨(i,0),rfl⟩
      · exact ⟨(i,1),rfl⟩
  refine ⟨Equiv.ofBijective g bij,?_⟩
  rintro ⟨i,c⟩ ⟨j,d⟩
  change G.Adj (g _) (g _) ↔ _
  have mix (a b : Fin k) : R a ≠ L b := (sep b a).symm
  have flip (i : Fin k) : J (R i) = L i := inv _
  have flip' (i : Fin k) : J (L i) = R i := rfl
  fin_cases c <;> fin_cases d <;>
    simp [g,Related,adj,next,prev,flip,flip',li.eq_iff,ri.eq_iff,sep,mix,
      eq_comm,or_comm] <;>
    simp only [eq_sub_iff_add_eq] <;> tauto


theorem prism_adj {k : ℕ} [NeZero k] (hk : 3 ≤ k) (x y : Fin k × Fin 2) :
    ((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))).Adj x y ↔ Related False x y := by
  have one : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have cyc (a b : Fin k) : (SimpleGraph.cycleGraph k).Adj a b ↔ a+1=b ∨ b+1=a := by
    rw [SimpleGraph.cycleGraph_adj', ← one]
    simp only [← Fin.ext_iff,sub_eq_iff_eq_add']
    tauto
  by_cases h : x.2 = y.2 <;> simp [Related,h,cyc]

noncomputable def interleave (k : ℕ) : (Fin k × Fin 2) ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

private theorem next_iff {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i j : Fin k) :
    i+1 = j ↔ i.val+1 = j.val ∨ i.val+1 = k ∧ j.val = 0 := by
  rw [Fin.ext_iff,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < k by omega)]
  by_cases h : i.val+1 < k
  · rw [Nat.mod_eq_of_lt h]; omega
  · have eq : i.val+1 = k := by omega
    rw [eq,Nat.mod_self]; omega

private theorem valSub {k : ℕ} (x y : Fin k) :
    (x-y).val = if y.val ≤ x.val then x.val-y.val else k+x.val-y.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · exact Fin.coe_sub_iff_lt.mpr (by exact Nat.lt_of_not_ge h)

theorem antiprism_adj {k : ℕ} [NeZero k] (hk : 3 ≤ k) (x y : Fin k × Fin 2) :
    (antiprismGraph k).Adj (interleave k x) (interleave k y) ↔ Related True x y := by
  rcases x with ⟨i,c⟩
  rcases y with ⟨j,d⟩
  have val (i : Fin k) (c : Fin 2) : (interleave k (i,c)).val = c.val + 2*i.val := rfl
  change ((interleave k (i,c) ≠ interleave k (j,d)) ∧
    (((interleave k (j,d) - interleave k (i,c)).val ≤ 2) ∨
     ((interleave k (i,c) - interleave k (j,d)).val ≤ 2))) ↔ _
  rw [ne_eq,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  simp only [valSub,val]
  fin_cases c <;> fin_cases d <;>
    simp only [Related,next_iff hk,Fin.ext_iff,Fin.isValue,Fin.val_zero,
      ↓reduceIte,zero_add,one_ne_zero,zero_ne_one,true_and,and_false,and_true,not_false_eq_true] <;>
    split_ifs <;> omega

end OMA.Ghidelli.Belt

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart}

private theorem belt_coordinates {q s : ℕ} (f : Belt.Frame r q s)
    (shape : q = 3 ∧ s = 4 ∨ q = 4 ∧ s = 3)
    (hc : G.Connected) (a b : G.Dart) (ha : 12 ≤ faceSize r a) (hb : 12 ≤ faceSize r b)
    (hne : ¬ (faceSuccessor r).SameCycle a b) [NeZero (faceSize r a)] :
    ∃ e : (Fin (faceSize r a) × Fin 2) ≃ Fin n,
      ∀ x y, G.Adj (e x) (e y) ↔ Belt.Related (q = 4) x y := by
  have hs : s < 12 := by omega
  obtain ⟨L,li,next,outside⟩ := f.cyclicRow hs a b ha hb hne rfl
  obtain ⟨inv,turn⟩ := f.transverse shape
  exact Belt.coordinates hc f.step f.mate (f.step_injective hs) inv turn _ (f.neighbors shape)
    L li next outside

/-- The two boundary cycles and the square faces between them form a prism. -/
private theorem prism_of_two_uniform_squares
    (hc : G.Connected) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (a b : G.Dart) (ha : 12 ≤ faceSize r a)
    (hb : 12 ≤ faceSize r b) (hne : ¬ (faceSuccessor r).SameCycle a b)
    (hu : ∀ v, ∃ m ≥ 12, faceVector r v = [4,4,m]) :
    Nonempty (G ≃g (SimpleGraph.cycleGraph (faceSize r a)).boxProd (⊤ : SimpleGraph (Fin 2))) := by
  let _ : NeZero (faceSize r a) := ⟨by omega⟩
  obtain ⟨f⟩ := Belt.frameOfUniform (q := 3) (s := 4) hr hf hd hk hu (by decide)
  obtain ⟨e,adj⟩ := belt_coordinates f (Or.inl ⟨rfl,rfl⟩) hc a b ha hb hne
  refine ⟨RelIso.symm { toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  simp only [show (3 = 4) = False by decide] at adj
  exact (adj x y).trans (Belt.prism_adj (by omega : 3 ≤ faceSize r a) x y).symm

/-- Interleaving the two cycles turns the triangular belt into the square of a cycle. -/
private theorem antiprism_of_two_uniform_triangles
    (hc : G.Connected) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (a b : G.Dart) (ha : 12 ≤ faceSize r a)
    (hb : 12 ≤ faceSize r b) (hne : ¬ (faceSuccessor r).SameCycle a b)
    (hu : ∀ v, ∃ m ≥ 12, faceVector r v = [3,3,3,m]) :
    Nonempty (G ≃g antiprismGraph (faceSize r a)) := by
  let _ : NeZero (faceSize r a) := ⟨by omega⟩
  obtain ⟨f⟩ := Belt.frameOfUniform (q := 4) (s := 3) hr hf hd hk hu (by decide)
  obtain ⟨e,adj⟩ := belt_coordinates f (Or.inr ⟨rfl,rfl⟩) hc a b ha hb hne
  let z := Belt.interleave (faceSize r a)
  refine ⟨{ toEquiv := e.symm.trans z, map_rel_iff' := ?_ }⟩
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  simpa only [Equiv.trans_apply,Equiv.symm_apply_apply,eq_self] using
    (Belt.antiprism_adj (by omega : 3 ≤ faceSize r a) x y).trans (by simpa using (adj x y).symm)

/-- If every vertex has the flat square or triangle pattern, a single large
face accounts for exactly one unit of curvature. The second unit forces
another large face. This also rules out a belt folded onto one boundary. -/
private theorem second_face (a : G.Dart) (ha : 12 ≤ faceSize r a)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)
    (hu : ∀ v, ∃ m ≥ 12, faceVector r v = [4,4,m] ∨ faceVector r v = [3,3,3,m]) :
    ∃ b, 12 ≤ faceSize r b ∧ ¬ (faceSuccessor r).SameCycle a b := by
  classical
  by_contra! onlyFace
  let ring := (boundaryDarts r a).image fun d => d.fst
  have atV (v : Fin n) : v ∈ ring ∧ curvature r v = (faceSize r a : ℚ)⁻¹ := by
    obtain ⟨m,hm,hv⟩ := hu v
    have mem : m ∈ faceVector r v := by rcases hv with h|h <;> simp [h]
    obtain ⟨e,hv',hsize⟩ := (mem_faceVector_iff r v m).mp mem
    have hc := onlyFace e (by omega)
    refine ⟨Finset.mem_image.mpr ⟨e,(mem_boundaryDarts r).mpr hc,hv'⟩,?_⟩
    rw [(faceSize_eq_of_sameCycle r hc).trans hsize,(faceVector_spec r v hf).2.2.2]
    rcases hv with h|h <;> rw [h] <;> norm_num <;> ring
  have allRing : ring = Finset.univ := Finset.eq_univ_of_forall fun v => (atV v).1
  have sz : ring.card = faceSize r a := largeFace_boundary_card r hf hd hk a ha
  rw [allRing,Finset.card_univ,Fintype.card_fin] at sz
  have total := gaussBonnet G r he
  rw [Finset.sum_congr rfl (fun v _ => (atV v).2)] at total
  have nz : (faceSize r a : ℚ) ≠ 0 := by exact_mod_cast (by omega : faceSize r a ≠ 0)
  simp [nsmul_eq_mul,sz,nz] at total

/-- Recognition requires only one distinguished face. All other large face
sizes and the correspondence between their vertices follow from the map. -/
theorem prism_of_uniform_squares (hc : G.Connected)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (a : G.Dart) (ha : 12 ≤ faceSize r a)
    (hu : ∀ v, ∃ m ≥ 12, faceVector r v = [4,4,m]) :
    Nonempty (G ≃g (SimpleGraph.cycleGraph (faceSize r a)).boxProd (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨b,hb,hne⟩ := second_face a ha he hf hd hk (fun v => by
    obtain ⟨m,hm,h⟩ := hu v; exact ⟨m,hm,Or.inl h⟩)
  exact prism_of_two_uniform_squares hc hr hf hd hk a b ha hb hne hu

theorem antiprism_of_uniform_triangles (hc : G.Connected)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (a : G.Dart) (ha : 12 ≤ faceSize r a)
    (hu : ∀ v, ∃ m ≥ 12, faceVector r v = [3,3,3,m]) :
    Nonempty (G ≃g antiprismGraph (faceSize r a)) := by
  obtain ⟨b,hb,hne⟩ := second_face a ha he hf hd hk (fun v => by
    obtain ⟨m,hm,h⟩ := hu v; exact ⟨m,hm,Or.inr h⟩)
  exact antiprism_of_two_uniform_triangles hc hr hf hd hk a b ha hb hne hu

/-- In a PCC map, every dart of a face with at least 42 sides belongs
to the same face as every other such dart. -/
theorem no_two_big_faces (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a b : G.Dart) (ha : 42 ≤ faceSize r a) (hb : 42 ≤ faceSize r b) :
    (faceSuccessor r).SameCycle a b := by
  by_contra hne
  have x := hp.2.2.1 (faceSize r a) (by omega)
  rcases two_big_uniform r hp.1 hr he hf hp.2.1 hk a b ha hb hne with sq|tri
  · exact x.1 (prism_of_two_uniform_squares hp.1 hr hf hp.2.1 hk a b (by omega) (by omega) hne (fun v => by
      obtain ⟨m,hm,h⟩ := sq v; exact ⟨m,by omega,h⟩))
  · exact x.2 (antiprism_of_two_uniform_triangles hp.1 hr hf hp.2.1 hk a b (by omega) (by omega) hne (fun v => by
      obtain ⟨m,hm,h⟩ := tri v; exact ⟨m,by omega,h⟩))

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Nonagon

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

open Classical in
private theorem count_corners (v : Fin n) (m : ℕ) :
    (faceVector r v).count m =
      ((Finset.univ.filter fun d : G.Dart => d.fst = v).filter fun d => m = faceSize r d).card := by
  classical
  rw [← Multiset.coe_count, faceVector, Multiset.sort_eq, Multiset.count_map]
  rfl

open Classical in
theorem charge_by_vertex (m : ℕ) (f : Fin n → ℚ) :
    (∑ d : G.Dart, if faceSize r d = m then f d.fst else 0) =
      ∑ v, ((faceVector r v).count m : ℚ) * f v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)]
  apply Finset.sum_congr rfl
  intro v _
  rw [count_corners]
  let s := Finset.univ.filter fun d : G.Dart => d.fst = v
  calc
    _ = ∑ d ∈ s, if m = faceSize r d then f v else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [(Finset.mem_filter.mp hd).2, eq_comm (a := faceSize r d)]
    _ = _ := by rw [← Finset.sum_filter]; simp [s, nsmul_eq_mul]

/-- Closed nonagon walks absorb the deficit of the (4,7,9) vertices.
A nonagon or a decagon forces total excess strictly greater than 1/105. -/
theorem bound_of_faces_le_ten
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 10)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v) :
    n ≤ 208 := by
  classical
  let count := fun m : ℕ => (Finset.univ.filter fun d : G.Dart => faceSize r d = m).card
  have count_ge (d : G.Dart) : faceSize r d ≤ count (faceSize r d) := by
    rw [← card_boundaryDarts r d]
    apply Finset.card_le_card
    intro e he'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [card_boundaryDarts]
      exact (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp he')).symm⟩
  have total := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => (budget r hf hb hd hk v).1)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gaussBonnet G r he] at total
  have shares : (∑ d, contribution r d) =
      ∑ v, ((faceVector r v).count 9 : ℚ) * share (faceVector r v) (curvature r v) :=
    charge_by_vertex r 9 (fun v => share (faceVector r v) (curvature r v))
  have tens := charge_by_vertex r 10 (fun _ => (1 : ℚ))
  simp only [mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at tens
  have tens' : (count 10 : ℚ) = ∑ v, ((faceVector r v).count 10 : ℚ) := by simpa [count] using tens
  rw [← shares, ← tens'] at total
  have laps := Finset.sum_le_sum (s := Finset.univ) (fun d _ => lap r hr hf hb hd hk d)
  rw [Finset.sum_comm] at laps
  have shift (i : ℕ) : (∑ d, contribution r ((faceSuccessor r ^ i) d)) = ∑ d, contribution r d :=
    Equiv.sum_comp (faceSuccessor r ^ i) _
  simp only [shift, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    Nat.cast_ofNat] at laps
  change (count 9 : ℚ) * 18 ≤ 9 * ∑ d, contribution r d at laps
  by_cases small : ∀ d, faceSize r d ≤ 8
  · exact bound_of_faces_le_eight r hr he hf small hd hk
  push Not at small
  obtain ⟨d, hl⟩ := small
  have sizes : faceSize r d = 9 ∨ faceSize r d = 10 := by have := hb d; omega
  have c := count_ge d
  have many : 9 ≤ count 9 + count 10 := by rcases sizes with h|h <;> rw [h] at c <;> omega
  have cm : (9 : ℚ) ≤ count 9 + count 10 := by exact_mod_cast many
  have hn : n < 209 := by exact_mod_cast (show (n : ℚ) < 209 by linarith)
  omega

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private def remainingSizes : List ℕ := [3,5,6,7,10,13,30]
private def remainingTypes : List (List ℕ) := [[5,6,7],[3,3,5,7],[3,10,13],[3,7,30]]

private def floorCheck (t : FaceRow) : Bool :=
  (List.range 42).all fun m =>
    let l := t.initial ++ [m]
    let k := prefixBase t.initial + (m : ℚ)⁻¹
    decide ((∀ a ∈ t.initial, a ≤ m) → 3 ≤ m → 1/105 ≤ k → k ≤ 2/105 →
      (∀ a ∈ l, a ∉ remainingSizes → (l.count a : ℚ) < (105 * a) * (k - 1/105)) ∧
      ((∀ a ∈ l, a ∈ remainingSizes) → l ∈ remainingTypes))

set_option maxHeartbeats 2400000 in
private theorem floorChecked : faceRows.all floorCheck = true := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

private theorem reduced_vectors (hn : 209 ≤ n)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 41)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (floor : ∀ v, 1/105 ≤ curvature r v) :
    ∀ v, faceVector r v ∈ remainingTypes := by
  classical
  let excess (v : Fin n) := curvature r v - 1/105
  have nn (v : Fin n) : 0 ≤ excess v := sub_nonneg.mpr (floor v)
  have hn' : (209 : ℚ) ≤ n := by exact_mod_cast hn
  have total : ∑ v, excess v ≤ 1/105 := by
    simp only [excess, Finset.sum_sub_distrib, gaussBonnet G r he, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hn']
  have facts (v : Fin n) :
      (∀ a ∈ faceVector r v, a ∉ remainingSizes →
        ((faceVector r v).count a : ℚ) < (105 * a) * excess v) ∧
      ((∀ a ∈ faceVector r v, a ∈ remainingSizes) → faceVector r v ∈ remainingTypes) := by
    have lo := floor v
    have top := (Finset.single_le_sum (fun w _ => nn w) (Finset.mem_univ v)).trans total
    have hi : curvature r v ≤ 2/105 := by dsimp [excess] at top; linarith only [top]
    obtain ⟨t, ht, m, hm, hv, he'⟩ := vertex_row r hf v (hd v) (by linarith only [lo])
    have hs := (faceVector_spec r v hf).1
    rw [hv, List.pairwise_append] at hs
    have ho : ∀ a ∈ t.initial, a ≤ m := fun a ha => hs.2.2 a ha m (by simp)
    obtain ⟨d, _, hx⟩ := (mem_faceVector_iff r v m).mp (by simp [hv])
    have hu := hb d
    have cert := List.all_eq_true.mp floorChecked t ht
    unfold floorCheck at cert
    have h := List.all_eq_true.mp cert m (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h
    simpa only [excess, hv, he'] using h ho hm (he' ▸ lo) (he' ▸ hi)
  intro v
  apply (facts v).2
  intro m hmem
  by_contra hbad
  obtain ⟨a, _, ha⟩ := (mem_faceVector_iff r v m).mp hmem
  let c (w : Fin n) : ℚ := (faceVector r w).count m
  have lt (w : Fin n) (hm : m ∈ faceVector r w) : c w < (105 * m) * excess w :=
    (facts w).1 m hm hbad
  have le (w : Fin n) : c w ≤ (105 * m) * excess w := by
    by_cases hm : m ∈ faceVector r w
    · exact (lt w hm).le
    simp only [c, List.count_eq_zero_of_not_mem hm, Nat.cast_zero]
    exact mul_nonneg (by positivity) (nn w)
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun w _ => le w)
      ⟨v, Finset.mem_univ _, lt v hmem⟩
  rw [← Finset.mul_sum] at strict
  have bound := mul_le_mul_of_nonneg_left total (show (0 : ℚ) ≤ 105*m by positivity)
  have num := charge_by_vertex r m (fun _ => (1 : ℚ))
  simp only [mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at num
  have faces : m ≤ (Finset.univ.filter fun d : G.Dart => faceSize r d = m).card := by
    rw [← ha, ← card_boundaryDarts r a]
    apply Finset.card_le_card
    intro d hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [card_boundaryDarts]
      exact (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp hm)).symm⟩
  have count_le : (m : ℚ) ≤ ∑ w, c w := by
    change (m : ℚ) ≤ ∑ w, ((faceVector r w).count m : ℚ)
    rw [← num]
    exact_mod_cast faces
  linarith only [strict, bound, count_le]


private def fits (l : List ℕ) (a b : ℕ) : Bool :=
  decide (3 ∈ l ∧ a ∈ l.erase 3 ∧ b ∈ (l.erase 3).erase a)

private def allowed (a b : ℕ) : Bool := remainingTypes.any fun l => fits l a b

private theorem triangle_certificate : ∀ l ∈ remainingTypes, ∀ a ∈ l.erase 3,
    ∀ b ∈ (l.erase 3).erase a, ∀ c ∈ remainingSizes,
      3 ∈ l → allowed b c → allowed c a → l = [3,3,5,7] := by decide +kernel

private theorem diamond_on_triangle (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (types : ∀ v, faceVector r v ∈ remainingTypes) (d : G.Dart) (h3 : faceSize r d = 3) :
    faceVector r d.fst = [3,3,5,7] := by
  classical
  let p := faceSuccessor r
  let before := fun e : G.Dart => faceSize r (r.symm e)
  have same (e : G.Dart) : faceSize r (p e) = faceSize r e :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have next (e : G.Dart) : before (p e) = faceSize r (r e) := by
    have opposite := same e.symm
    have pp : p e.symm = r e := congrArg r e.symm_symm
    rw [pp] at opposite
    simpa only [before, show r.symm (p e) = e.symm from r.symm_apply_apply _] using opposite.symm
  have corner (e : G.Dart) (h : faceSize r e = 3) :
      fits (faceVector r e.fst) (before e) (before (p e)) = true := by
    obtain ⟨ha,hb⟩ := Nonagon.corner r hr hd e
    rw [h] at ha hb
    rw [next]
    exact decide_eq_true ⟨(mem_faceVector_iff r _ _).mpr ⟨e, rfl, h⟩, ha, hb⟩
  have edge (e : G.Dart) (h : faceSize r e = 3) : allowed (before e) (before (p e)) :=
    List.any_eq_true.mpr ⟨_, types _, corner e h⟩
  have cy := Nonagon.orbit_cycle p d (boundaryDarts r d) (fun _ => mem_boundaryDarts r)
  have per := cy.pow_card_apply ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts, h3] at per
  have close : p (p (p d)) = d := by simpa [pow_succ', Equiv.Perm.mul_apply] using per
  have e1 := edge (p d) (by simp only [same, h3])
  have e2 := edge (p (p d)) (by simp only [same, h3])
  rw [close] at e2
  have h0 := of_decide_eq_true (corner d h3)
  have h1 := of_decide_eq_true (corner (p (p d)) (by simp only [same, h3]))
  have allSizes : ∀ l ∈ remainingTypes, ∀ a ∈ l, a ∈ remainingSizes := by decide
  have hc := allSizes _ (types _) (before (p (p d))) (List.mem_of_mem_erase h1.2.1)
  exact triangle_certificate _ (types _) _ h0.2.1 _ h0.2.2 _ hc h0.1 e1 e2

/-- For faces of size at most 41, any graph with at least 209 vertices
has a vertex strictly below the 1/105 curvature threshold. -/
theorem bound_of_curvature_floor
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 41)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (floor : ∀ v, 1/105 ≤ curvature r v) :
    n ≤ 208 := by
  by_contra! hn
  have types := reduced_vectors r hn he hf hb hd floor
  have small (d : G.Dart) : faceSize r d ≤ 8 := by
    have h := types d.fst
    have mem := (mem_faceVector_iff r d.fst _).mpr ⟨d, rfl, rfl⟩
    simp only [remainingTypes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h
    · rw [h] at mem; simp at mem; omega
    · rw [h] at mem; simp at mem; omega
    all_goals
      obtain ⟨e, he', h₃⟩ := (mem_faceVector_iff r d.fst 3).mp (by simp [h])
      have same := diamond_on_triangle r hr hd types e h₃
      simp [he', h] at same
  have hk (v : Fin n) : 0 < curvature r v := lt_of_lt_of_le (by norm_num) (floor v)
  exact (by omega : ¬ n ≤ 208) (bound_of_faces_le_eight r hr he hf small hd hk)

/-- With the curvature floor and 209 or more vertices, any face of size
at least 42 must have at least 104 sides. -/
theorem floor_big_face_size (hn : 209 ≤ n)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (floor : ∀ v, 1/105 ≤ curvature r v) (a : G.Dart) (ha : 42 ≤ faceSize r a) :
    104 ≤ faceSize r a := by
  classical
  have hk (v : Fin n) : 0 < curvature r v := lt_of_lt_of_le (by norm_num) (floor v)
  let s := (boundaryDarts r a).image fun d => d.fst
  have sz : s.card = faceSize r a := largeFace_boundary_card r hf hd hk a (by omega)
  have nz : (faceSize r a : ℚ) ≠ 0 := by exact_mod_cast (by omega : faceSize r a ≠ 0)
  have localSum : 1 - (faceSize r a : ℚ)/105 ≤ ∑ v ∈ s, (curvature r v - 1/105) := calc
    _ = ∑ _v ∈ s, ((faceSize r a : ℚ)⁻¹ - 1/105) := by
      simp [nsmul_eq_mul, sz, nz, div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨d, hm, rfl⟩ := Finset.mem_image.mp hv
      have eqs := faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp hm)
      rw [eqs]
      exact sub_le_sub_right (largeFace_curvature r hf hd hk d (eqs ▸ ha)) _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => curvature r v - 1/105)
    (Finset.subset_univ s) (fun v _ _ => sub_nonneg.mpr (floor v))
  have hall : ∑ v, (curvature r v - 1/105) = 2 - n * (1/105 : ℚ) := by
    simp [Finset.sum_sub_distrib, gaussBonnet G r he, nsmul_eq_mul]
  rw [hall] at hle
  have h209 : (209 : ℚ) ≤ n := by exact_mod_cast hn
  exact_mod_cast (show (104 : ℚ) ≤ faceSize r a by linarith only [localSum, hle, h209])

theorem bound_of_floor_and_faces_le_103
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hb : ∀ d, faceSize r d ≤ 103)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (floor : ∀ v, 1/105 ≤ curvature r v) :
    n ≤ 208 := by
  by_contra! hn
  have small (d : G.Dart) : faceSize r d ≤ 41 := by
    by_contra! hh
    have := floor_big_face_size r hn he hf hd floor d hh
    have := hb d
    omega
  have := bound_of_curvature_floor r hr he hf small hd floor
  omega

/-- Without any face-size cap, a putative counterexample whose vertices
all meet the curvature floor has a face of size exactly 104 or 105. -/
theorem exceptional_face_of_curvature_floor (hn : 209 ≤ n)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (floor : ∀ v, 1/105 ≤ curvature r v) :
    ∃ d, faceSize r d = 104 ∨ faceSize r d = 105 := by
  classical
  have big : ∃ d, 104 ≤ faceSize r d := by
    by_contra! small
    have := bound_of_floor_and_faces_le_103 r hr he hf (fun d => Nat.le_of_lt_succ (small d)) hd floor
    omega
  obtain ⟨d, h104⟩ := big
  have hk (v : Fin n) : 0 < curvature r v := lt_of_lt_of_le (by norm_num) (floor v)
  obtain ⟨⟨p, hp, hv⟩, hK⟩ := big_corner r hf hd hk d (by omega)
  have hsum := Finset.single_le_sum (s := Finset.univ) (f := fun w => curvature r w - 1/105)
    (fun w _ => sub_nonneg.mpr (floor w)) (Finset.mem_univ d.fst)
  rw [Finset.sum_sub_distrib, gaussBonnet G r he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn' : (209 : ℚ) ≤ n := by exact_mod_cast hn
  have hi : curvature r d.fst ≤ 2/105 := by linarith only [hn', hsum]
  have invpos : 0 < (faceSize r d : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < faceSize r d))
  have eq : curvature r d.fst = (faceSize r d : ℚ)⁻¹ := by
    rw [hv] at hK
    simp only [bigPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [bigBonus] at hK <;> linarith only [hK, hi, invpos]
  have lo := floor d.fst
  rw [eq, inv_eq_one_div] at lo
  have up := (div_le_div_iff_of_pos_left (by norm_num : (0:ℚ)<1)
    (by norm_num : (0:ℚ)<105) (by exact_mod_cast (by omega : 0 < faceSize r d))).mp lo
  have m105 : faceSize r d ≤ 105 := by exact_mod_cast up
  exact ⟨d, by omega⟩

end OMA.Ghidelli

namespace OMA.Ghidelli.LowBelt
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

def OnBig (v : Fin n) : Prop := ∃ e : G.Dart, e.fst = v ∧ 42 ≤ faceSize r e

/-- The boundary of a large face and its neighboring vertices. -/
def NearBig (v : Fin n) : Prop := OnBig r v ∨ ∃ u, OnBig r u ∧ G.Adj u v

private def forcesBig (l : List ℕ) : Prop :=
  (4 ∈ l ∧ 4 ∈ l.erase 4) ∨
  (3 ∈ l ∧ ∃ a ∈ [3,6], ∃ b ∈ [3,6], a ∈ l.erase 3 ∧ b ∈ (l.erase 3).erase a)

private instance (l : List ℕ) : Decidable (forcesBig l) := by unfold forcesBig; infer_instance

private def lowCheck (t : FaceRow) : Bool := (List.range 42).all fun m =>
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  decide ((∀ a ∈ t.initial, a ≤ m) → 3 ≤ m → 0 < K → K ≤ 1/42 →
    ¬ forcesBig (t.initial ++ [m]))

set_option maxHeartbeats 2400000 in
private theorem lowCurvatureBeltChecked : faceRows.all lowCheck = true := by decide +kernel

variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (hi : ∀ v, NearBig r v → curvature r v ≤ 1/42)

include hf hd hk hi in
private theorem forced (v : Fin n) (near : NearBig r v) (h : forcesBig (faceVector r v)) : OnBig r v := by
  obtain ⟨t,ht,m,hm,hv,eq⟩ := vertex_row r hf v (hd v) (hk v)
  obtain ⟨d,hv',hd'⟩ := (mem_faceVector_iff r v m).mp (by simp [hv])
  by_cases large : 42 ≤ m
  · exact ⟨d,hv',by omega⟩
  have hs := (faceVector_spec r v hf).1
  rw [hv,List.pairwise_append] at hs
  have ord : ∀ i ∈ t.initial, i ≤ m := fun i hh => hs.2.2 _ hh _ (by simp)
  have c := List.all_eq_true.mp lowCurvatureBeltChecked t ht
  unfold lowCheck at c
  exact False.elim ((of_decide_eq_true (List.all_eq_true.mp c m
    (List.mem_range.mpr (by omega)))) ord hm (eq ▸ hk v) (eq ▸ hi v near) (hv ▸ h))

include hf hd hk hi in
private theorem flat {v : Fin n} (h : OnBig r v) :
    ∃ m ≥ 42, faceVector r v = [3,6,m] ∨ faceVector r v = [4,4,m] ∨
      faceVector r v = [3,3,3,m] := by
  have upper := hi v (Or.inl h)
  obtain ⟨d,rfl,hbig⟩ := h
  obtain ⟨⟨p,hp,eq⟩,hK⟩ := big_corner r hf hd hk d hbig
  have pos : 0 < (faceSize r d : ℚ)⁻¹ := by positivity
  refine ⟨_,hbig,?_⟩
  rw [eq] at hK ⊢
  simp only [bigPrefixes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [bigBonus] at hK ⊢ <;> linarith

private theorem lowCurvatureBeltAcross (d : G.Dart) : faceSize r d.symm = faceSize r (r d) := by
  have h := faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right
  simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using h

private theorem size_next (d : G.Dart) : faceSize r (faceSuccessor r d) = faceSize r d :=
  (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem tri_period (e : G.Dart) (h : faceSize r e = 3) :
    let p := faceSuccessor r
    p (p (p e)) = e := by
  classical
  have lap := (Nonagon.orbit_cycle _ e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,h] at lap
  simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using lap

include hr hf hd hk hi in
/-- If a triangle shares an edge with a large face, its third vertex also
lies on a large face when curvature on and beside large faces is at most 1/42. -/
theorem triangle_tip (e : G.Dart) (h : faceSize r e = 3) (base : 42 ≤ faceSize r e.symm) :
    OnBig r ((faceSuccessor r) ((faceSuccessor r) e)).fst := by
  let p := faceSuccessor r
  let side (d : G.Dart) := faceSize r d.symm
  have corner (d : G.Dart) (h₃ : faceSize r d = 3) :
      let l := (faceVector r (p d).fst).erase 3
      side d ∈ l ∧ side (p d) ∈ l.erase (side d) := by
    have hh := Nonagon.corner r hr hd (p d)
    have hx : r.symm (p d) = d.symm := r.symm_apply_apply _
    simpa only [side,hx,show faceSize r (p d) = 3 from (size_next r d).trans h₃,
      ← lowCurvatureBeltAcross r] using hh
  have edge (d : G.Dart) (h₃ : faceSize r d = 3) :
      (42 ≤ side d → side (p d) ∈ [3,6]) ∧ (42 ≤ side (p d) → side d ∈ [3,6]) := by
    let v := (p d).fst
    have mem := corner d h₃
    have incidence {a : ℕ} (ha : a ∈ (faceVector r v).erase 3) (large : 42 ≤ a) : OnBig r v := by
      obtain ⟨x,hx,hs⟩ := (mem_faceVector_iff r v a).mp (List.mem_of_mem_erase ha)
      exact ⟨x,hx,by omega⟩
    have solve (hv : OnBig r v) :
        (42 ≤ side d → side (p d) ∈ [3,6]) ∧ (42 ≤ side (p d) → side d ∈ [3,6]) := by
      obtain ⟨m,hm,hh|hh|hh⟩ := flat r hf hd hk hi hv
      · change side d ∈ (faceVector r v).erase 3 ∧ _ at mem
        rw [hh] at mem
        rcases mem with ⟨ha,hb⟩
        simp only [List.erase_cons_head,List.mem_cons,List.not_mem_nil,or_false] at ha
        have clean : [6,m].erase m = [6] := by
          rw [List.erase_cons_tail (by simp; omega),List.erase_cons_head]
        rcases ha with ha|ha <;> simp [ha,clean] at hb ⊢; omega
      · have incidence₃ := (mem_faceVector_iff r v 3).mpr ⟨p d,rfl,(size_next r d).trans h₃⟩
        rw [hh] at incidence₃; simp at incidence₃; omega
      · change side d ∈ (faceVector r v).erase 3 ∧ _ at mem
        rw [hh] at mem
        rcases mem with ⟨ha,hb⟩
        simp only [List.erase_cons_head,List.mem_cons,List.not_mem_nil,or_false] at ha
        have neq : ¬ (3 == m) := by simp; omega
        have clean : [3,3,m].erase m = [3,3] := by
          rw [List.erase_cons_tail neq,List.erase_cons_tail neq,List.erase_cons_head]
        rcases ha with ha|ha|ha <;> simp [ha,clean] at hb ⊢; omega
    exact ⟨fun ha => (solve (incidence mem.1 ha)).1 ha,fun hb =>
      (solve (incidence (List.mem_of_mem_erase mem.2) hb)).2 hb⟩
  have close : p (p (p e)) = e := tri_period r e h
  have h₁ := (size_next r e).trans h
  have h₂ := (size_next r (p e)).trans h₁
  have a := (edge e h).1 base
  have b := (edge (p (p e)) h₂).2
  rw [close] at b
  have root (d : G.Dart) : (p d).fst = d.snd :=
    ((hr d.symm (p d)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have near : NearBig r (p (p e)).fst := Or.inr ⟨(p e).fst,
    ⟨e.symm,(root e).symm,base⟩,by rw [root (p e)]; exact (p e).adj⟩
  exact forced r hf hd hk hi _ near (Or.inr ⟨(mem_faceVector_iff r _ 3).mpr ⟨_,rfl,h₂⟩,
    _,a,_,b base,corner (p e) h₁⟩)


include hr hf in
private theorem nearby (d : G.Dart) (hb : OnBig r d.fst) (hx : faceSize r d < 42)
    (hy : faceSize r (r d) < 42) :
    let q := (faceVector r d.fst).length
    (q = 3 → 42 ≤ faceSize r (r.symm d) ∧ 42 ≤ faceSize r (r (r d))) ∧
    (q = 4 → 42 ≤ faceSize r (r.symm d) ∨ 42 ≤ faceSize r (r (r d))) := by
  classical
  let s := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have mem (e : G.Dart) : e ∈ s ↔ r.SameCycle d e := by simp [s,hr,eq_comm]
  have cy := Nonagon.orbit_cycle r d s mem
  have here := (mem d).mpr Equiv.Perm.SameCycle.rfl
  have sz : s.card = (faceVector r d.fst).length := by
    rw [(faceVector_spec r _ hf).2.2.1]
    simp [s,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  obtain ⟨e,he,hs⟩ := hb
  obtain ⟨i,hi,eq⟩ := cy.exists_pow_eq here ((mem e).mpr ((hr d e).mpr he.symm))
  rw [← eq] at hs
  have per := cy.pow_card_apply here
  rw [sz] at hi per
  constructor
  · intro h
    rw [h] at hi per
    have back : r (r d) = r.symm d := r.eq_symm_apply.mpr per
    interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at hs
    all_goals first | exact ⟨back ▸ hs,hs⟩ | omega
  · intro h
    rw [h] at hi per
    have back : r (r (r d)) = r.symm d := r.eq_symm_apply.mpr per
    interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at hs
    all_goals first | exact Or.inr hs | exact Or.inl (back ▸ hs) | omega

include hr hf hd hk hi in
theorem closed_under_adjacency {v w : Fin n} (edge : G.Adj v w) (hv : OnBig r v) :
    OnBig r w := by
  let d : G.Dart := ⟨(v,w),edge⟩
  let p := faceSuccessor r
  have root (e : G.Dart) : (p e).fst = e.snd :=
    ((hr e.symm (p e)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have back := lowCurvatureBeltAcross r d
  by_cases ha : 42 ≤ faceSize r d
  · exact ⟨p d,root d,(size_next r d) ▸ ha⟩
  by_cases hb : 42 ≤ faceSize r (r d)
  · exact ⟨d.symm,rfl,back.symm ▸ hb⟩
  have near := nearby r hr hf d hv (by omega) (by omega)
  have from_left (h : faceSize r d = 3) (hh : 42 ≤ faceSize r (r.symm d)) : OnBig r w := by
    let e := p.symm d
    have step : p e = d := p.apply_symm_apply _
    have b : e.symm = r.symm d := by
      apply r.injective
      exact step.trans (r.apply_symm_apply _).symm
    have same := size_next r e
    change faceSize r (p e) = _ at same
    rw [step,h] at same
    have tip := triangle_tip r hr hf hd hk hi e same.symm (b ▸ hh)
    change OnBig r (p (p e)).fst at tip
    rwa [step,root] at tip
  have from_right (h : faceSize r (r d) = 3) (hh : 42 ≤ faceSize r (r (r d))) : OnBig r w := by
    let e := p d.symm
    have eq : e = r d := congrArg r d.symm_symm
    have h' := back.trans h
    have tip := triangle_tip r hr hf hd hk hi e (eq ▸ h)
      ((lowCurvatureBeltAcross r e).symm ▸ (eq ▸ hh))
    change OnBig r (p (p (p d.symm))).fst at tip
    rwa [show p (p (p d.symm)) = d.symm from tri_period r _ h'] at tip
  have squares (h : faceSize r d = 4) (h' : faceSize r (r d) = 4) : OnBig r w := by
    have hd' := back.trans h'
    have inc := (Nonagon.corner r hr hd d.symm).2
    have hs := List.mem_of_mem_erase inc
    have eq := (lowCurvatureBeltAcross r d.symm).symm
    rw [SimpleGraph.Dart.symm_symm,h] at eq
    rw [eq,hd'] at hs
    exact forced r hf hd hk hi w (Or.inr ⟨v,hv,edge⟩) (Or.inl ⟨(mem_faceVector_iff r _ _).mpr ⟨d.symm,rfl,hd'⟩,hs⟩)
  have inc := (mem_faceVector_iff r d.fst _).mpr ⟨d,rfl,rfl⟩
  have inc' := List.mem_of_mem_erase (Nonagon.corner r hr hd d).2
  obtain ⟨m,hm,hv'|hv'|hv'⟩ := flat r hf hd hk hi (v := d.fst) hv
  · have far := near.1 (by simp [hv'])
    rw [hv'] at inc inc'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with h|h|h
    · exact from_left h far.1
    · rw [h] at inc'
      simp at inc'
      exact from_right (by omega) far.2
    · omega
  · rw [hv'] at inc inc'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    have h : faceSize r d = 4 := by omega
    rw [h] at inc'; simp at inc'
    exact squares h (by omega)
  · have far := near.2 (by simp [hv'])
    rw [hv'] at inc inc'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    have h : faceSize r d = 3 := by omega
    rw [h] at inc'; simp at inc'
    exact far.elim (from_left h) (from_right (by omega))

end OMA.Ghidelli.LowBelt

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Face vectors of curvature strictly between zero and 1/105 when
all faces have at most 103 sides. Intervals are inclusive. -/
def deficitRows : List (List ℕ × ℕ × ℕ) :=
  [([3,7],31,41), ([3,8],20,23), ([3,9],16,17), ([3,10],14,14),
   ([3,11],12,13), ([4,5],17,19), ([4,6],11,11), ([4,7],9,9), ([3,3,4],11,11)]

def DeficitVector (l : List ℕ) : Prop :=
  ∃ row ∈ deficitRows, ∃ m, row.2.1 ≤ m ∧ m ≤ row.2.2 ∧ l = row.1 ++ [m]

private def deficitCheck (t : FaceRow) : Bool :=
  (List.range 104).all fun m =>
    let k := prefixBase t.initial + (m : ℚ)⁻¹
    decide ((∀ a ∈ t.initial, a ≤ m) → 3 ≤ m → 0 < k → k < 1/105 →
      ∃ row ∈ deficitRows, row.1 = t.initial ∧ row.2.1 ≤ m ∧ m ≤ row.2.2)

set_option maxHeartbeats 2600000 in
private theorem counterexampleTypesChecked : faceRows.all deficitCheck = true := by decide +kernel

/-- Every deficit at a vertex is either one of the nine bounded families or occurs
at a corner of a face with at least 106 sides. -/
theorem deficit_at_vertex {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (v : Fin n) (hv : curvature r v < 1/105) :
    DeficitVector (faceVector r v) ∨ ∃ d : G.Dart, d.fst = v ∧ 106 ≤ faceSize r d := by
  obtain ⟨t, ht, m, hm, hvec, hK⟩ := vertex_row r hf v (hd v) (hk v)
  have hs := (faceVector_spec r v hf).1
  rw [hvec, List.pairwise_append] at hs
  have ord : ∀ i ∈ t.initial, i ≤ m := fun i hi => hs.2.2 i hi m (by simp)
  obtain ⟨d, hvd, hx⟩ := (mem_faceVector_iff r v m).mp (by simp [hvec])
  by_cases hi : 104 ≤ m
  · right
    have hm' : 42 ≤ faceSize r d := by omega
    have lo := largeFace_curvature r hf hd hk d hm'
    rw [hvd, hx, inv_eq_one_div] at lo
    have cmp := (div_lt_div_iff₀ (show (0 : ℚ) < m by exact_mod_cast (by omega : 0 < m))
      (by norm_num : (0 : ℚ) < 105)).mp (lo.trans_lt hv)
    have upper : 105 < m := by exact_mod_cast (by linarith only [cmp] : (105 : ℚ) < m)
    exact ⟨d,hvd,by omega⟩
  left
  have cert := List.all_eq_true.mp counterexampleTypesChecked t ht
  unfold deficitCheck at cert
  have ck := List.all_eq_true.mp cert m (List.mem_range.mpr (by omega))
  obtain ⟨row, hrow, hpfx, start, stop⟩ :=
    (of_decide_eq_true ck) ord hm (hK ▸ hk v) (hK ▸ hv)
  exact ⟨row, hrow, m, start, stop, by simpa only [hpfx] using hvec⟩

/-- Every possible counterexample needs a face of size at least eleven.
It also needs one of nine families of deficit vectors or a face of size
at least 104. -/
theorem counterexample_types {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (hn : 209 ≤ n) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) :
    (∃ d, 11 ≤ faceSize r d) ∧
      ((∃ d, 104 ≤ faceSize r d) ∨ ∃ v, DeficitVector (faceVector r v)) := by
  constructor
  · by_contra! small
    have := bound_of_faces_le_ten r hr he hf (fun d => Nat.le_of_lt_succ (small d)) hd hk
    omega
  by_cases hb : ∃ d, 104 ≤ faceSize r d
  · exact Or.inl hb
  right
  push Not at hb
  have low : ∃ v, curvature r v < 1/105 := by
    by_contra! h
    have := bound_of_floor_and_faces_le_103 r hr he hf (fun d => Nat.le_of_lt_succ (hb d)) hd h
    omega
  obtain ⟨v, hv⟩ := low
  rcases deficit_at_vertex r hf hd hk v hv with hh|⟨d,_,hh⟩
  · exact ⟨v,hh⟩
  · have := hb d
    omega

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

/-- On or beside the unique large face of a PCC map, some vertex has curvature above 1/42. -/
theorem large_face_forces_surplus (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (ha : 42 ≤ faceSize r a) :
    ∃ v, LowBelt.NearBig r v ∧ 1/42 < curvature r v := by
  classical
  by_contra! hi
  have allBig (v : Fin n) : LowBelt.OnBig r v := by
    have path := (G.reachable_iff_reflTransGen _ _).mp (hp.1.preconnected a.fst v)
    induction path with
    | refl => exact ⟨a,rfl,ha⟩
    | tail _ h ih => exact LowBelt.closed_under_adjacency r hr hf hp.2.1 hk hi h ih
  let ring := (boundaryDarts r a).image fun d => d.fst
  have allRing : ring = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨d,hv,hd⟩ := allBig v
    exact Finset.mem_image.mpr ⟨d,(mem_boundaryDarts r).mpr
      (no_two_big_faces hp hr he hf hk a d ha hd),hv⟩
  have zero (v : Fin n) : bigBonus (faceVector r v) = 0 := by
    obtain ⟨d,rfl,hd⟩ := allBig v
    obtain ⟨⟨p,hp',eq⟩,hK⟩ := big_corner r hf hp.2.1 hk d hd
    have upper := hi d.fst (Or.inl (allBig d.fst))
    have pos : 0 < (faceSize r d : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < faceSize r d))
    rw [eq] at hK ⊢
    simp only [bigPrefixes,List.mem_cons,List.not_mem_nil,or_false] at hp'
    rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [bigBonus] at hK ⊢ <;> linarith
  have balance := big_ring_balance r hf hp.2.1 hk he a ha
  change (∑ v ∈ ring, (bigBonus (faceVector r v) : ℚ)) / 60 + ∑ v ∈ ringᶜ, curvature r v = 1 at balance
  simp [allRing,zero] at balance

/-- The 208 bound under the pointwise curvature floor, with no hypothesis on face sizes. -/
theorem pcc_bound_of_curvature_floor (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (floor : ∀ v, 1/105 ≤ curvature r v) : n ≤ 208 := by
  classical
  by_contra! hn
  have hk (v : Fin n) : 0 < curvature r v := lt_of_lt_of_le (by norm_num) (floor v)
  obtain ⟨a,ha⟩ := exceptional_face_of_curvature_floor r hn hr he hf hp.2.1 floor
  obtain ⟨v,_,hv⟩ := large_face_forces_surplus r hp hr he hf hk a (by omega)
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun w => curvature r w - 1/105)
    (fun w _ => sub_nonneg.mpr (floor w)) (Finset.mem_univ v)
  rw [Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have hn' : (209 : ℚ) ≤ n := by exact_mod_cast hn
  linarith

/-- No face-size hypothesis is needed to locate a strict deficit in a putative counterexample. -/
theorem pcc_counterexample_deficit (hp : IsPCC G) (hn : 209 ≤ n)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
    ∃ v, curvature r v < 1/105 ∧ (DeficitVector (faceVector r v) ∨
      ∃ d : G.Dart, d.fst = v ∧ 106 ≤ faceSize r d) := by
  have low : ∃ v, curvature r v < 1/105 := by
    by_contra! floor
    have := pcc_bound_of_curvature_floor r hp hr he hf floor
    omega
  obtain ⟨v,hv⟩ := low
  exact ⟨v,hv,deficit_at_vertex r hf hp.2.1 hk v hv⟩

end OMA.Ghidelli

namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

private noncomputable def enter (d : G.Dart) : ℚ :=
  if faceSize r d = 3 ∧ Medium (side r d) then
    endpoint (faceSize r (r.symm d)) (curvature r d.fst) else 0

private noncomputable def leave (d : G.Dart) : ℚ :=
  if faceSize r d = 3 ∧ Medium (faceSize r (r.symm d)) then
    endpoint (side r d) (curvature r d.fst) else 0

private noncomputable def tip (d : G.Dart) : ℚ :=
  if faceSize r d = 3 ∧ Medium (side r ((faceSuccessor r) d)) ∧
      Bad (faceSize r (r.symm d)) ∧ Bad (side r d) then
    special (faceVector r d.fst) (curvature r d.fst) else 0

private theorem mediumFaceBoundAcross (e : G.Dart) : side r e = faceSize r (r e) := by
  have h := faceSize_eq_of_sameCycle r (a := e.symm) Equiv.Perm.SameCycle.rfl.apply_right
  simpa only [side,show faceSuccessor r e.symm = r e from congrArg r e.symm_symm] using h

private theorem spent_le (e : G.Dart) : enter r e + leave r e + tip r e + FaceTransfers.charge r e ≤ spend r e := by
  unfold enter leave tip spend cornerSpend FaceTransfers.charge
  rw [mediumFaceBoundAcross]
  split_ifs <;> simp_all [FaceTransfers.share_triangle]

private theorem nonnegative (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (e : G.Dart) :
    let p := faceSuccessor r
    0 ≤ enter r e + leave r (p e) + tip r (p (p e)) := by
  classical
  let p := faceSuccessor r
  have sz (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have pre (d : G.Dart) : faceSize r (r.symm (p d)) = side r d :=
    congrArg (faceSize r) (r.symm_apply_apply _)
  change 0 ≤ enter r e + leave r (p e) + tip r (p (p e))
  by_cases h : faceSize r e = 3
  · have lap := (Nonagon.orbit_cycle p e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
      ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
    rw [card_boundaryDarts,h] at lap
    have close : p (p (p e)) = e := by simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using lap
    have back : faceSize r (r.symm e) = side r (p (p e)) := by
      simpa only [close] using pre (p (p e))
    have base : side r ((faceSuccessor r) (p (p e))) = side r e := congrArg (side r) close
    by_cases m : Medium (side r e)
    · have gain := edgeCharge_gt r hr hf hd hk e h m
      have eq : enter r e + leave r (p e) + tip r (p (p e)) = edgeCharge r e := by
        simp only [enter,leave,tip,pre,sz,h,true_and,m,if_true,base,back]
        simp only [edgeCharge,p,and_comm]
      rw [eq]
      linarith
    · simp [enter,leave,tip,pre,sz,h,m,base]
  · simp [enter,leave,tip,sz,h]

open Classical in
theorem total_spend_nonneg (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) : 0 ≤ ∑ e, spend r e := by
  classical
  let p := faceSuccessor r
  have paid := Finset.sum_nonneg (s := Finset.univ) (fun e _ => nonnegative r hr hf hd hk e)
  change 0 ≤ ∑ e, (enter r e + leave r (p e) + tip r (p (p e))) at paid
  simp only [Finset.sum_add_distrib,Equiv.sum_comp] at paid
  have twice : (∑ e, tip r (p (p e))) = ∑ e, tip r e := Equiv.sum_comp (p*p) _
  rw [twice] at paid
  have sp := Finset.sum_le_sum (s := Finset.univ) (fun e _ => spent_le r e)
  simp only [Finset.sum_add_distrib] at sp
  linarith only [paid,sp,FaceTransfers.total_nonneg r]

/-- The Section 10 transfers prove the 209 bound when all strict deficits
have a type listed in Covered. -/
theorem bound_of_covered_deficits (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
    (covered : ∀ v, curvature r v < 1/105 → Covered (faceVector r v)) : n ≤ 209 := by
  classical
  by_cases floor : ∀ v, 1/105 ≤ curvature r v
  · have := pcc_bound_of_curvature_floor r hp hr he hf floor
    omega
  push Not at floor
  obtain ⟨v,hv⟩ := floor
  have localBound (w : Fin n) := available r hr hf hd hk w
    (or_iff_not_imp_left.mpr (fun h => covered w (lt_of_not_ge h)))
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun w _ => (localBound w).1)
    ⟨v,Finset.mem_univ _,(localBound v).2 hv⟩
  rw [Finset.sum_fiberwise] at strict
  rw [Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at strict
  have h : (n : ℚ) < 210 := by linarith only [strict,total_spend_nonneg r hr hf hd hk]
  have : n < 210 := by exact_mod_cast h
  omega


/-- Under the same deficit hypothesis this supplies the ordinary set in the
OMA reduction H3. All vertices can be taken as ordinary. -/
theorem ordinary_of_covered_deficits (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (covered : ∀ v, curvature r v < 1/105 → Covered (faceVector r v)) :
    ∃ ordinary : Finset (Fin n), ordinary.Nonempty ∧
      (∀ v ∉ ordinary, curvature r v = 1/105) ∧
      0 ≤ ∑ v ∈ ordinary, (curvature r v - 2/209) := by
  classical
  have hn := bound_of_covered_deficits r hp hr he hf hp.2.1 hk covered
  obtain ⟨v⟩ := hp.1.nonempty
  refine ⟨Finset.univ,⟨v,Finset.mem_univ _⟩,by simp,?_⟩
  rw [Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hn' : (n : ℚ) ≤ 209 := by exact_mod_cast hn
  linarith

/-- The bounded deficit families still needed to rule out 210 vertices. -/
def remainingRows : List (List ℕ × ℕ × ℕ) :=
  [([3,7],40,41),([3,3,4],11,11)]

private theorem narrow {l : List ℕ} (h : DeficitVector l) (hc : ¬ Covered l) :
    ∃ row ∈ remainingRows, ∃ m, row.2.1 ≤ m ∧ m ≤ row.2.2 ∧ l = row.1 ++ [m] := by
  obtain ⟨row,hr,m,hl,hu,rfl⟩ := h
  have maxSize : ∀ row ∈ deficitRows, row.2.2 ≤ 41 := by decide
  have finite : ∀ r ∈ deficitRows, ∀ m ∈ List.range 42, r.2.1 ≤ m → m ≤ r.2.2 →
      Covered (r.1 ++ [m]) ∨ ∃ t ∈ remainingRows, t.1 = r.1 ∧ t.2.1 ≤ m ∧ m ≤ t.2.2 := by
    decide +kernel
  obtain ⟨t,ht,eq,hl',hu'⟩ := (finite row hr m (List.mem_range.mpr (by have := maxSize row hr; omega)) hl hu).resolve_left hc
  exact ⟨t,ht,m,hl',hu',by rw [eq]⟩

/-- A failure of the 209 bound needs a deficit outside the triangle and face-boundary
families handled by these transfers, or a deficit on a face of size 106 or more. -/
theorem remaining_obstruction (hp : IsPCC G) (hn : 210 ≤ n)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
    ∃ v, curvature r v < 1/105 ∧
      ((∃ row ∈ remainingRows, ∃ m, row.2.1 ≤ m ∧ m ≤ row.2.2 ∧ faceVector r v = row.1 ++ [m]) ∨
        ∃ d : G.Dart, d.fst = v ∧ 106 ≤ faceSize r d) := by
  have bad : ¬ ∀ v, curvature r v < 1/105 → Covered (faceVector r v) := by
    intro h
    have := bound_of_covered_deficits r hp hr he hf hp.2.1 hk h
    omega
  push Not at bad
  obtain ⟨v,hv,miss⟩ := bad
  exact ⟨v,hv,(deficit_at_vertex r hf hp.2.1 hk v hv).imp (fun h => narrow h miss) id⟩

end OMA.Ghidelli.MediumFace

namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private theorem negative_term {α : Type*} {s : Finset α} {f : α → ℚ}
    (h : ∑ a ∈ s, f a < 0) : ∃ a ∈ s, f a < 0 := by
  by_contra! nonneg
  exact h.not_ge (Finset.sum_nonneg nonneg)

private def baseline (K : ℚ) : ℚ := if K < 1/105 then 2/209 else 1/105

private def fortyCheck (t : FaceRow) : Bool := ([40,41] : List ℕ).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  decide (0 < K →
    ((m : ℚ)⁻¹ - (if l = [3,7,m] then 1/42 else 0) ≤ K) ∧
    ∀ x ∈ l, ∀ a ∈ l.erase x, ∀ b ∈ (l.erase x).erase a, cornerSpend l K a x b = 0)

set_option maxHeartbeats 1200000 in
private theorem forty_checked : faceRows.all fortyCheck = true := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

private theorem forty_spec
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (d : G.Dart) (N : ℕ)
    (hN : N = 40 ∨ N = 41) (hsize : faceSize r d = N) :
    ((N : ℚ)⁻¹ - (if faceVector r d.fst = [3,7,N] then 1/42 else 0) ≤ curvature r d.fst) ∧
    ∀ e : G.Dart, e.fst = d.fst → spend r e = 0 := by
  obtain ⟨t,ht,m,_,vec,curv⟩ := vertex_row r hf d.fst (hd _) (hk _)
  have occ := (mem_faceVector_iff r d.fst N).mpr ⟨d,rfl,hsize⟩
  rw [vec,List.mem_append,List.mem_singleton] at occ
  have small : ∀ t ∈ faceRows, ∀ a ∈ t.initial, a < 40 := by decide
  obtain rfl : N = m := occ.resolve_left (fun h => by have := small _ ht _ h; omega)
  have h := List.all_eq_true.mp forty_checked t ht
  unfold fortyCheck at h
  have hm : N ∈ ([40,41] : List ℕ) := by rcases hN with rfl|rfl <;> decide
  have hh := of_decide_eq_true (List.all_eq_true.mp h N hm)
    (curv ▸ hk _)
  rw [← vec,← curv] at hh
  refine ⟨hh.1,?_⟩
  intro e eq
  obtain ⟨ha,hb⟩ := Nonagon.corner r hr hd e
  rw [spend,eq]
  rw [eq] at ha hb
  exact hh.2 _ ((mem_faceVector_iff r _ _).mpr ⟨e,eq,rfl⟩) _ ha _ hb

private noncomputable def surplus (d : G.Dart) : ℚ :=
  if 40 ≤ faceSize r d then curvature r d.fst - baseline (curvature r d.fst) else 0

open Classical in
private theorem long_available
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (v : Fin n) (noEleven : faceVector r v ≠ [3,3,4,11]) :
    let C := ∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (spend r e + surplus r e)
    C ≤ curvature r v - 1/105 ∧ (curvature r v < 1/105 → C < curvature r v - 1/105) := by
  classical
  by_cases hit : ∃ d : G.Dart, d.fst = v ∧ 40 ≤ faceSize r d
  · obtain ⟨d,rfl,long⟩ := hit
    have zero (e : G.Dart) (eq : e.fst = d.fst) : spend r e = 0 := by
      by_cases big : 42 ≤ faceSize r d
      · exact spend_zero_of_big r hr hf hd hk d big _ rfl _ eq
      · exact (forty_spec r hr hf hd hk d _ (by omega) rfl).2 e eq
    have hsum : (∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d.fst), (spend r e + surplus r e)) =
        curvature r d.fst - baseline (curvature r d.fst) := by
      rw [Finset.sum_eq_single d]
      · simp [zero d rfl,surplus,long]
      · intro e he ne
        have eq := (Finset.mem_filter.mp he).2
        have small : ¬ 40 ≤ faceSize r e := by
          intro big
          exact ne (congrArg Subtype.val (largeDart_injective r hf hd hk
            (a₁ := ⟨e,by omega⟩) (a₂ := ⟨d,by omega⟩) eq))
        simp [zero _ eq,surplus,small]
      · simp
    dsimp only
    rw [hsum]
    unfold baseline
    split_ifs <;> constructor <;> (try intro h) <;> linarith
  · push Not at hit
    have zero (e : G.Dart) (eq : e.fst = v) : surplus r e = 0 := by
      simp [surplus,not_le.mpr (hit e eq)]
    have ok : 1/105 ≤ curvature r v ∨ Covered (faceVector r v) := by
      apply or_iff_not_imp_left.mpr
      intro low
      rcases deficit_at_vertex r hf hd hk v (lt_of_not_ge low) with hv|⟨e,eq,big⟩
      · obtain ⟨row,hr',m,lo,hi,vec⟩ := hv
        have cap : m < 40 := by
          obtain ⟨e,eq,hm⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
          simpa only [hm] using hit e eq
        have cert : ∀ t ∈ deficitRows, ∀ i ∈ List.range 40, t.2.1 ≤ i → i ≤ t.2.2 →
            Covered (t.1 ++ [i]) ∨ t.1 ++ [i] = [3,3,4,11] := by
          decide +kernel
        rw [vec] at noEleven ⊢
        exact (cert row hr' m (List.mem_range.mpr cap) lo hi).resolve_right noEleven
      · have := hit e eq
        omega
    dsimp only
    have hs := Finset.sum_eq_zero (s := Finset.univ.filter fun e : G.Dart => e.fst = v)
      (fun e he => zero e (Finset.mem_filter.mp he).2)
    simpa only [Finset.sum_add_distrib,hs,add_zero] using available r hr hf hd hk v ok

open Classical in
/-- A counterexample without a (3,3,4,11) vertex has a single face whose
boundary vertices together fall short of their assigned curvature. -/
theorem exists_negative_face (hp : IsPCC G) (hn : 210 ≤ n)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (noEleven : ∀ v, faceVector r v ≠ [3,3,4,11]) :
    ∃ d : G.Dart, 40 ≤ faceSize r d ∧
      (∑ e ∈ boundaryDarts r d, (curvature r e.fst -
        (if curvature r e.fst < 1/105 then 2/209 else 1/105))) < 0 := by
  classical
  have low : ¬ ∀ v, 1/105 ≤ curvature r v := by
    intro floor
    have := pcc_bound_of_curvature_floor r hp hr he hf floor
    omega
  push Not at low
  obtain ⟨v,hv⟩ := low
  have b (w : Fin n) := long_available r hr hf hp.2.1 hk w (noEleven w)
  have ltSum := Finset.sum_lt_sum (s := Finset.univ) (fun w _ => (b w).1)
    ⟨v,Finset.mem_univ _,(b v).2 hv⟩
  rw [Finset.sum_fiberwise,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    gaussBonnet G r he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ltSum
  have hq : (210 : ℚ) ≤ n := by exact_mod_cast hn
  have neg : ∑ e, surplus r e < 0 := by linarith only [ltSum,total_spend_nonneg r hr hf hp.2.1 hk,hq]
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise Finset.univ q] at neg
  obtain ⟨f,_,hneg⟩ := negative_term neg
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective f
  have eqs : Finset.univ.filter (fun e => q e = q a) = boundaryDarts r a := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_boundaryDarts]
    exact ⟨fun h => Quotient.exact h.symm, fun h => (Quotient.sound h).symm⟩
  rw [eqs] at hneg
  have rewriteSum : (∑ e ∈ boundaryDarts r a, surplus r e) =
      ∑ e ∈ boundaryDarts r a, if 40 ≤ faceSize r a then curvature r e.fst - baseline (curvature r e.fst) else 0 := by
    apply Finset.sum_congr rfl
    intro e he'
    simp only [surplus,← faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp he')]
  rw [rewriteSum] at hneg
  by_cases h : 40 ≤ faceSize r a
  · exact ⟨a,h,by simpa only [if_pos h,baseline] using hneg⟩
  · simp [h] at hneg

open Classical in
/-- If a PCC map has at least 210 vertices, then it contains a (3,3,4,11)
vertex, a face of size at least 106, or a *single* 40- or 41-gon with
at least 26 distinct (3,7,N) vertices on its boundary. -/
theorem crowded_face_obstruction (hp : IsPCC G) (hn : 210 ≤ n)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
    (∃ v, faceVector r v = [3,3,4,11]) ∨
    (∃ d : G.Dart, 106 ≤ faceSize r d) ∨
    ∃ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) ∧
      26 ≤ ((boundaryDarts r a).filter fun d => faceVector r d.fst = [3,7,faceSize r a]).card := by
  classical
  by_cases exc : ∃ v, faceVector r v = [3,3,4,11]
  · exact Or.inl exc
  right
  push Not at exc
  obtain ⟨a,long,neg⟩ := exists_negative_face r hp hn hr he hf hk exc
  let S := boundaryDarts r a
  let N := faceSize r a
  have sz (e : G.Dart) (h : e ∈ S) : faceSize r e = N :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp h)).symm
  have card : S.card = N := card_boundaryDarts r a
  by_cases big : 42 ≤ N
  · left
    obtain ⟨e,he',poor⟩ := negative_term neg
    have low : curvature r e.fst < 1/105 := by
      by_contra! floor
      rw [if_neg (not_lt.mpr floor)] at poor
      linarith
    have lb := largeFace_curvature r hf hp.2.1 hk e ((sz e he').symm ▸ big)
    rw [sz e he',inv_eq_one_div] at lb
    have positive : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
    have lt := (div_lt_div_iff₀ positive (by norm_num : (0:ℚ)<105)).mp (lb.trans_lt low)
    have far : 105 < N := by exact_mod_cast (by linarith only [lt] : (105:ℚ) < N)
    exact ⟨a,far⟩
  right
  have shape : N = 40 ∨ N = 41 := by change 40 ≤ N at long; omega
  refine ⟨a,shape,?_⟩
  let poor (e : G.Dart) := faceVector r e.fst = [3,7,N]
  have sumlb := Finset.sum_le_sum (s := S) (fun e he' =>
    (forty_spec r hr hf hp.2.1 hk e N shape (sz e he')).1)
  have base (e : G.Dart) : baseline (curvature r e.fst) ≤ 2/209 := by
    unfold baseline; split <;> norm_num
  have cut := Finset.sum_le_sum (s := S) (fun e _ => base e)
  change ∑ e ∈ S, (curvature r e.fst - baseline (curvature r e.fst)) < 0 at neg
  change (∑ e ∈ S, ((N : ℚ)⁻¹ - (if poor e then 1/42 else 0))) ≤ _ at sumlb
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card] at sumlb neg cut
  by_contra! few
  change (S.filter poor).card < 26 at few
  have hq : ((S.filter poor).card : ℚ) ≤ 25 := by exact_mod_cast (by omega : (S.filter poor).card ≤ 25)
  have count : (∑ e ∈ S, if poor e then (1/42 : ℚ) else 0) = (S.filter poor).card * (1/42 : ℚ) := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  rw [count,mul_inv_cancel₀ (by exact_mod_cast (by omega : N ≠ 0))] at sumlb
  have lim : (N : ℚ) ≤ 41 := by exact_mod_cast (by omega : N ≤ 41)
  linarith

end OMA.Ghidelli.MediumFace

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1.H1 := by
  classical
  intro n G hp hn r hr he hf hk
  have h := OMA.Ghidelli.MediumFace.crowded_face_obstruction r hp hn hr he hf hk
  rcases h with v|b|⟨a,ha,count⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl b)
  · refine Or.inr (Or.inr ⟨a,ha,?_⟩)
    apply count.trans (Finset.card_le_card ?_)
    intro e em
    obtain ⟨cycle,vec⟩ := Finset.mem_filter.mp em
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(OMA.Ghidelli.mem_boundaryDarts r).mp cycle,vec⟩
