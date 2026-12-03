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

private def nonagonChargeCheckRow (t : FaceRow) : Bool :=
  (List.range 11).all fun m =>
    let l := t.initial ++ [m]
    let k := prefixBase t.initial + (m : ℚ)⁻¹
    decide ((∀ a ∈ t.initial, a ≤ m) → 3 ≤ m → 0 < k →
      (l.count 9 : ℚ) * share l k + 2 * l.count 10 ≤ 1260 * (k - 1/105)) &&
    (l.erase 9).all fun a => ((l.erase 9).erase a).all fun b =>
      decide ((∀ i ∈ t.initial, i ≤ m) → 3 ≤ m → 0 < k → 9 ∈ l →
        (toll (label a) (label b) : ℚ) ≤ share l k)

set_option maxHeartbeats 1600000 in
private theorem nonagonChargeChecked : faceRows.all nonagonChargeCheckRow = true := by decide +kernel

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
  unfold nonagonChargeCheckRow at h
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

namespace OMA.Ghidelli.Collar
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Curvature estimates for every off-boundary vertex used in Ghidelli's Lemma 13.5.
Sublist tests count repeated face sizes in the sorted vector. -/
def Bounds (l : List ℕ) (K : ℚ) : Prop :=
  ([4,4].Sublist l → 1/42 < K) ∧
  ([3,3,3].Sublist l → 1/42 < K) ∧
  ([3,3,5].Sublist l → 1/105 ≤ K) ∧
  ([3,5,6].Sublist l → 1/30 ≤ K) ∧
  ([3,6,6].Sublist l → 1/6 ≤ K) ∧
  ([3,3,6].Sublist l → l ≠ [3,3,5,6] → 1/12 ≤ K) ∧
  (l = [3,3,5,6] → K = 1/30) ∧
  ([5,6].Sublist l → 1/105 ≤ K)

private instance (l : List ℕ) (K : ℚ) : Decidable (Bounds l K) := by
  unfold Bounds; infer_instance

private def largeFaceChargesCheckRow (t : FaceRow) : Bool := (List.range 42).all fun m =>
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  decide ((∀ a ∈ t.initial, a ≤ m) → 3 ≤ m → 0 < K → Bounds (t.initial ++ [m]) K)

set_option maxHeartbeats 2400000 in
private theorem largeFaceChargesChecked : faceRows.all largeFaceChargesCheckRow = true := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart}

theorem outside_bounds (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (ha : 42 ≤ faceSize r a) (v : Fin n)
    (outside : ∀ e ∈ boundaryDarts r a, e.fst ≠ v) : Bounds (faceVector r v) (curvature r v) := by
  obtain ⟨t,ht,m,hm,vec,eq⟩ := vertex_row r hf v (hp.2.1 v) (hk v)
  have hs := (faceVector_spec r v hf).1
  rw [vec,List.pairwise_append] at hs
  have ord : ∀ i ∈ t.initial, i ≤ m := fun i hh => hs.2.2 i hh m (by simp)
  obtain ⟨e,hv,hsz⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  have lt : m < 42 := by
    by_contra! big
    exact outside e ((mem_boundaryDarts r).mpr (no_two_big_faces hp hr he hf hk a e ha (by omega))) hv
  have c := List.all_eq_true.mp largeFaceChargesChecked t ht
  unfold largeFaceChargesCheckRow at c
  rw [vec,eq]
  exact (of_decide_eq_true (List.all_eq_true.mp c m (List.mem_range.mpr lt))) ord hm (eq ▸ hk v)

/-- The five possible boundary corners at the end of an edge shared with a triangle. -/
inductive EndType | triple | three | four | five | six
deriving DecidableEq

def weight : EndType → ℚ
  | .triple | .three => 1/2
  | _ => 1

def bonus : EndType → ℚ
  | .three => 1/6
  | .four => 1/12
  | .five => 1/30
  | _ => 0

/-- The curvature allocated by the two endpoints, above their shares of 1/N. -/
def endpointBonus (x y : EndType) := weight x * bonus x + weight y * bonus y

/-- Endpoint types which supply the strict 1/42 margin without any off-face contribution. -/
theorem endpoints_suffice (x y : EndType)
    (easy : x = .three ∨ y = .three ∨ x = .four ∨ y = .four ∨ x = .five ∧ y = .five) :
    (weight x + weight y)/42 < endpointBonus x y := by
  cases x <;> cases y <;> norm_num [endpointBonus,weight,bonus] at *
  all_goals revert easy; decide

/-- In the remaining cases the triangle tip is incident to these three faces.
The numbers are the two adjacent side sizes and the triangle itself. -/
inductive TipCase | tripleTriple | tripleFive | tripleSix | fiveSix | sixSix
deriving DecidableEq

def ends : TipCase → EndType × EndType
  | .tripleTriple => (.triple,.triple)
  | .tripleFive => (.triple,.five)
  | .tripleSix => (.triple,.six)
  | .fiveSix => (.five,.six)
  | .sixSix => (.six,.six)

def tipFaces : TipCase → List ℕ
  | .tripleTriple => [3,3,3]
  | .tripleFive => [3,3,5]
  | .tripleSix => [3,3,6]
  | .fiveSix => [3,5,6]
  | .sixSix => [3,6,6]

/-- A lower bound on the usable fraction of the tip's curvature. -/
def tipShare : TipCase → ℚ
  | .tripleTriple | .tripleSix => 1
  | _ => 1/2

/-- The five triangle-tip estimates, including the extra donor at a (3,3,5,6)
tip between the triple-triangle and hexagon endpoints. A (5,6) donor supplies
at least 1/210 even when it splits its curvature in half. -/
theorem tip_charge (c : TipCase) (l : List ℕ) (K extra : ℚ) (bounds : Bounds l K)
    (faces : (tipFaces c).Sublist l) (nonneg : 0 ≤ extra)
    (donor : c = .tripleSix → l = [3,3,5,6] → 1/210 ≤ extra) :
    let (x,y) := ends c
    (weight x + weight y)/42 < endpointBonus x y + tipShare c * K + extra := by
  obtain ⟨_,h333,h335,h356,h366,h336,exception,_⟩ := bounds
  cases c with
  | tripleTriple =>
    have h := h333 faces
    norm_num [ends,weight,endpointBonus,bonus,tipShare]; linarith
  | tripleFive =>
    have h := h335 faces
    norm_num [ends,weight,endpointBonus,bonus,tipShare]; linarith
  | fiveSix =>
    have h := h356 faces
    norm_num [ends,weight,endpointBonus,bonus,tipShare]; linarith
  | sixSix =>
    have h := h366 faces
    norm_num [ends,weight,endpointBonus,bonus,tipShare]; linarith
  | tripleSix =>
    norm_num [ends,weight,endpointBonus,bonus,tipShare]
    by_cases h : l = [3,3,5,6]
    · linarith only [exception h,donor rfl h]
    · linarith only [h336 faces h,nonneg]

end OMA.Ghidelli.Collar

namespace OMA.Ghidelli.Collar
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

private theorem period (d : G.Dart) :
    (faceSuccessor r ^ faceSize r d) d = d := by
  classical
  have h := (Nonagon.orbit_cycle (faceSuccessor r) d _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rwa [card_boundaryDarts] at h

private theorem squareCollarAcross (d : G.Dart) : faceSize r d.symm = faceSize r (r d) := by
  simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
    faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right

/-- In a ring made entirely of (4,4,N) corners, every transverse edge
ends outside the ring. Otherwise the quadrilaterals propagate the pairing
around the ring, closing it under all three graph neighbors. -/
theorem square_spoke_outside (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (large : 42 ≤ faceSize r a)
    (squares : ∀ d ∈ boundaryDarts r a, faceVector r d.fst = [4,4,faceSize r a])
    (d : G.Dart) (dm : d ∈ boundaryDarts r a) :
    ∀ b ∈ boundaryDarts r a, b.fst ≠ (r d).snd := by
  classical
  let p := faceSuccessor r
  let S := boundaryDarts r a
  have mem (e : G.Dart) : e ∈ S ↔ p.SameCycle a e := mem_boundaryDarts r
  have next {e : G.Dart} (h : e ∈ S) : p e ∈ S := (mem _).mpr ((mem _).mp h).apply_right
  have prev {e : G.Dart} (h : e ∈ S) : p.symm e ∈ S := (mem _).mpr ((mem _).mp h).symm_apply_right
  have rot (e : G.Dart) : (r e).fst = e.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have sz {e : G.Dart} (h : e ∈ S) : faceSize r e = faceSize r a :=
    (faceSize_eq_of_sameCycle r ((mem _).mp h)).symm
  have localShape (e : G.Dart) (h : e ∈ S) :
      r (r (r e)) = e ∧ faceSize r (r e) = 4 ∧ faceSize r (r.symm e) = 4 ∧
      ∀ t : G.Dart, t.fst = e.fst → t = e ∨ t = r e ∨ t = r (r e) := by
    let A := Finset.univ.filter fun x : G.Dart => x.fst = e.fst
    have am (x : G.Dart) : x ∈ A ↔ r.SameCycle e x := by simp [A,hr,eq_comm]
    have cy := Nonagon.orbit_cycle r e A am
    have root := (am e).mpr Equiv.Perm.SameCycle.rfl
    have card : A.card = 3 := by
      have len := (faceVector_spec r e.fst hf).2.2.1
      rw [squares e h] at len
      simpa [A,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using len.symm
    have lap := cy.pow_card_apply root
    rw [card] at lap
    obtain ⟨u,v⟩ := Nonagon.corner r hr hp.2.1 e
    rw [squares _ h,sz h] at u v
    have er : ([4,4,faceSize r a] : List ℕ).erase (faceSize r a) = [4,4] := by
      simp [List.erase_cons_tail,show (4 == faceSize r a) = false by simp; omega]
    rw [er] at u v
    have back : faceSize r (r.symm e) = 4 := by simpa using u
    refine ⟨by simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using lap,
      by simpa [back] using v,back,?_⟩
    intro t ht
    obtain ⟨i,hi,eq⟩ := cy.exists_pow_eq root ((am t).mpr ((hr _ _).mpr ht.symm))
    rw [card] at hi
    interval_cases i <;> simp_all [pow_two,Equiv.Perm.mul_apply]
  let paired (e : G.Dart) := ∃ f ∈ S, (r e).symm = r f
  have fromHit (e f : G.Dart) (hm : e ∈ S) (fm : f ∈ S) (hit : f.fst = (r e).snd) : paired e := by
    obtain ⟨cube,_,back,all⟩ := localShape f fm
    have es := localShape e hm
    have rev : r (r e) = r.symm e := r.eq_symm_apply.mpr es.1
    have small := (squareCollarAcross r (r e)).trans (rev ▸ es.2.2.1)
    rcases all (r e).symm hit.symm with h|h|h
    · rw [h,sz fm] at small; omega
    · exact ⟨f,fm,h⟩
    · have eq := congrArg r h
      rw [cube] at eq
      have hh := squareCollarAcross r (r e).symm
      rw [SimpleGraph.Dart.symm_symm,eq,sz fm,es.2.1] at hh
      omega
  have propagate (e : G.Dart) (em : e ∈ S) (h : paired e) : paired (p e) := by
    obtain ⟨f,fm,pair⟩ := h
    have sh := localShape e em
    have sf := localShape f fm
    have sq := (squareCollarAcross r e).trans sh.2.1
    have lap := period r e.symm
    rw [sq] at lap
    have pf : p (p e.symm) = r (r f) := by
      change r (r e.symm.symm).symm = _
      rw [SimpleGraph.Dart.symm_symm,pair]
    have ff : r (r f) = r.symm f := r.eq_symm_apply.mpr sf.1
    have three : p (p (p e.symm)) = r (p.symm f) := by rw [pf,ff]; rfl
    have endSq : p (r (p.symm f)) = e.symm := by
      rw [← three]
      simpa only [p,pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using lap
    have cube := (localShape (p e) (next em)).1
    refine ⟨p.symm f,prev fm,?_⟩
    have revEq : (r (p.symm f)).symm = r (p e) := by
      apply r.injective
      apply r.injective
      change r (p (r (p.symm f))) = _
      rw [endSq,cube]
      rfl
    simpa only [SimpleGraph.Dart.symm_symm] using (congrArg SimpleGraph.Dart.symm revEq).symm
  intro b bm hit
  have start := fromHit d b dm bm hit
  have every (e : G.Dart) (em : e ∈ S) : paired e := by
    have cy := Nonagon.orbit_cycle p a S mem
    obtain ⟨i,hi,eq⟩ := cy.exists_pow_eq dm em
    clear hi
    subst e
    clear em
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact propagate _ (cy.1.mapsTo.iterate i dm) ih
  let onRing (v : Fin n) := ∃ e ∈ S, e.fst = v
  have closed {v w : Fin n} (h : G.Adj v w) (hv : onRing v) : onRing w := by
    obtain ⟨e,em,rfl⟩ := hv
    let t : G.Dart := ⟨(_,w),h⟩
    obtain ⟨cube,_,_,all⟩ := localShape e em
    change onRing t.snd
    rcases all t rfl with eq|eq|eq
    · rw [eq]; exact ⟨p e,next em,rot e.symm⟩
    · obtain ⟨f,fm,pair⟩ := every e em
      rw [eq]
      exact ⟨f,fm,(rot f).symm.trans (congrArg (fun z : G.Dart => z.fst) pair).symm⟩
    · rw [eq,show r (r e) = r.symm e from r.eq_symm_apply.mpr cube]
      exact ⟨p.symm e,prev em,rfl⟩
  have all (v : Fin n) : onRing v := by
    have reach := (G.reachable_iff_reflTransGen d.fst v).mp (hp.1.preconnected d.fst v)
    induction reach with
    | refl => exact ⟨d,dm,rfl⟩
    | tail _ h ih => exact closed h ih
  have iso := prism_of_uniform_squares hp.1 hr he hf hp.2.1 hk a (by omega) fun v => by
    obtain ⟨e,em,rfl⟩ := all v
    exact ⟨_,by omega,squares _ em⟩
  exact (hp.2.2.1 _ (by omega)).1 iso

private def squareCheck (t : FaceRow) : Bool := (List.range 42).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  decide ((∀ i ∈ t.initial, i ≤ m) → 3 ≤ m → 0 < K → 4 ∈ l.erase 4 → 4 ∈ l →
    ((l.count 4 : ℚ)/41 ≤ K ∨
      ((∃ a ∈ l, a ≠ 4) ∧ ((l.count 4 : ℚ)-1)/41 ≤ K)))

set_option maxHeartbeats 900000 in
private theorem square_checked : faceRows.all squareCheck = true := by decide +kernel

open Classical in
/-- Square-pair darts based at the same off-face vertex can collectively
draw 1/41 per dart. A cyclic block of squares next to a non-square
has fewer square-pair darts than incident squares. -/
private theorem square_budget
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (v : Fin n)
    (cap : ∀ d : G.Dart, d.fst = v → faceSize r d ≤ 41)
    (U : Finset G.Dart) (hu : ∀ d ∈ U, d.fst = v ∧ faceSize r d = 4 ∧ faceSize r (r d) = 4) :
    (U.card : ℚ)/41 ≤ curvature r v := by
  classical
  by_cases empty : U = ∅
  · simpa [empty] using (hk v).le
  obtain ⟨d,dm⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨t,ht,m,hm,vec,K⟩ := vertex_row r hf v (hd v) (hk v)
  have order := (faceVector_spec r v hf).1
  rw [vec,List.pairwise_append] at order
  have ord : ∀ i ∈ t.initial, i ≤ m := fun i hi => order.2.2 i hi m (by simp)
  obtain ⟨e,ev,em⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  have maxm := cap e ev
  have test := List.all_eq_true.mp square_checked t ht
  unfold squareCheck at test
  have res := of_decide_eq_true (List.all_eq_true.mp test m (List.mem_range.mpr (by omega)))
    ord hm (K ▸ hk v)
  rw [←vec,←K] at res
  have pair (e : G.Dart) (h : e ∈ U) :
      faceSize r (r.symm e) ∈ (faceVector r v).erase 4 ∧
      4 ∈ ((faceVector r v).erase 4).erase (faceSize r (r.symm e)) := by
    obtain ⟨hv,hs,hs'⟩ := hu e h
    simpa only [hv,hs,hs'] using Nonagon.corner r hr hd e
  have hits := hu d dm
  let V := Finset.univ.filter fun e : G.Dart => e.fst = v
  let F := V.filter fun e => 4 = faceSize r e
  have fc : (faceVector r v).count 4 = F.card := by
    rw [← Multiset.coe_count,faceVector,Multiset.sort_eq,Multiset.count_map]
    rfl
  have sub : U ⊆ F := by
    intro e he
    obtain ⟨hv,hs,_⟩ := hu e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,hs.symm⟩
  rcases res (List.mem_of_mem_erase (pair d dm).2)
      ((mem_faceVector_iff r _ 4).mpr ⟨_,hits.1,hits.2.1⟩) with deg|⟨⟨k,km,kn⟩,deg⟩
  · have le : (U.card : ℚ) ≤ F.card := by exact_mod_cast Finset.card_le_card sub
    rw [fc] at deg
    linarith
  · have neq : U ≠ F := by
      intro full
      obtain ⟨w,wv,wk⟩ := (mem_faceVector_iff r v k).mp km
      have mem (e : G.Dart) : e ∈ V ↔ r.SameCycle d e := by simp [V,hr,hits.1,eq_comm]
      have cy := Nonagon.orbit_cycle r d V mem
      have root := (mem d).mpr Equiv.Perm.SameCycle.rfl
      obtain ⟨i,_,eq⟩ := cy.exists_pow_eq root ((mem w).mpr ((hr _ _).mpr (hits.1.trans wv.symm)))
      have all (j : ℕ) : faceSize r ((r^j) d) = 4 := by
        induction j with
        | zero => simpa using hits.2.1
        | succ j ih =>
          rw [pow_succ',Equiv.Perm.mul_apply]
          apply (hu _ _).2.2
          rw [full]
          exact Finset.mem_filter.mpr ⟨cy.1.mapsTo.iterate j root,ih.symm⟩
      exact kn (wk.symm.trans (eq ▸ all i))
    have lt : U.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩)
    have le : (U.card : ℚ) + 1 ≤ F.card := by exact_mod_cast lt
    rw [fc] at deg
    linarith

open Classical in
/-- A 42-sided or larger face cannot have an entirely square collar. -/
theorem not_all_square_corners (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (large : 42 ≤ faceSize r a) :
    ¬ ∀ d ∈ boundaryDarts r a, faceVector r d.fst = [4,4,faceSize r a] := by
  classical
  intro sq
  let S := boundaryDarts r a
  let ring := S.image fun z : G.Dart => z.fst
  let spoke (d : G.Dart) := (r d).symm
  let T := S.image spoke
  have size : T.card = faceSize r a := by
    rw [Finset.card_image_of_injective _ (show Function.Injective spoke from
      SimpleGraph.Dart.symm_involutive.injective.comp r.injective)]
    exact card_boundaryDarts r a
  have outside (e : G.Dart) (hm : e ∈ T) : e.fst ∉ ring := by
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp hm
    intro inside
    obtain ⟨f,fm,eq⟩ := Finset.mem_image.mp inside
    exact square_spoke_outside r hp hr he hf hk a (by omega) sq d dm f fm eq
  have shapes (e : G.Dart) (hm : e ∈ T) : faceSize r e = 4 ∧ faceSize r (r e) = 4 := by
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp hm
    have rot (x : G.Dart) : (r x).fst = x.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
    have vec := sq d dm
    have hd := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp dm)).symm
    have er : [4,4,faceSize r a].erase (faceSize r a) = [4,4] := by
      simp [List.erase_cons_tail,show (4 == faceSize r a) = false by simp; omega]
    obtain ⟨back,front⟩ := Nonagon.corner r hr hp.2.1 d
    rw [vec,hd,er] at back front
    have hb : faceSize r (r.symm d) = 4 := by simpa using back
    have h₁ : faceSize r (r d) = 4 := by simpa [hb] using front
    obtain ⟨_,next⟩ := Nonagon.corner r hr hp.2.1 (r d)
    rw [rot,vec,h₁,r.symm_apply_apply,hd] at next
    change faceSize r (r (r d)) ∈ [4,faceSize r a].erase (faceSize r a) at next
    have h₂ : faceSize r (r (r d)) = 4 := by
      simpa [List.erase_cons_tail,show (4 == faceSize r a) = false by simp; omega] using next
    exact ⟨(squareCollarAcross r (r d)).trans h₂,(squareCollarAcross r (spoke d)).symm.trans h₁⟩
  have total := big_ring_balance r hf hp.2.1 hk he a (by omega)
  change (∑ v ∈ ring, (bigBonus (faceVector r v) : ℚ))/60 + ∑ v ∈ ringᶜ, curvature r v = 1 at total
  have noBonus : ∑ v ∈ ring, (bigBonus (faceVector r v) : ℚ) = 0 := Finset.sum_eq_zero (by
    intro v h
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp h
    simp [sq _ dm,bigBonus])
  rw [noBonus,zero_div,zero_add] at total
  have pay (v : Fin n) (hv : v ∈ ringᶜ) :
      ((T.filter fun e => e.fst = v).card : ℚ)/41 ≤ curvature r v := by
    apply square_budget r hr hf hp.2.1 hk
    · intro e eq
      by_contra! big
      have cy := no_two_big_faces hp hr he hf hk a e (by omega) big
      exact (Finset.mem_compl.mp hv) (Finset.mem_image.mpr ⟨e,(mem_boundaryDarts r).mpr cy,eq⟩)
    · intro d hm
      obtain ⟨dm,eq⟩ := Finset.mem_filter.mp hm
      exact ⟨eq,shapes d dm⟩
  have count := Finset.sum_le_sum pay
  rw [← Finset.sum_div,← Nat.cast_sum,total] at count
  have card : ∑ v ∈ ringᶜ, (T.filter fun e => e.fst = v).card = T.card :=
    Finset.card_eq_sum_card_fiberwise (fun e em => Finset.mem_compl.mpr (outside e em)) |>.symm
  rw [card,size] at count
  have hq : (42 : ℚ) ≤ faceSize r a := by exact_mod_cast large
  linarith

/-- Even in a mixed collar, a (4,4,N) vertex sends its square-square
edge off the big face. A return to the face propagates a paired strip;
a triangle at the end of the strip would repeat a large corner. -/
theorem square_spoke_outside_mixed (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a d : G.Dart) (large : 42 ≤ faceSize r a) (dm : d ∈ boundaryDarts r a)
    (shape : faceVector r d.fst = [4,4,faceSize r a]) :
    ∀ b ∈ boundaryDarts r a, b.fst ≠ (r d).snd := by
  classical
  let p := faceSuccessor r
  let S := boundaryDarts r a
  have mem (e : G.Dart) : e ∈ S ↔ p.SameCycle a e := mem_boundaryDarts r
  have next {e : G.Dart} (h : e ∈ S) : p e ∈ S := (mem _).mpr ((mem _).mp h).apply_right
  have prev {e : G.Dart} (h : e ∈ S) : p.symm e ∈ S := (mem _).mpr ((mem _).mp h).symm_apply_right
  have rot (e : G.Dart) : (r e).fst = e.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have sz {e : G.Dart} (h : e ∈ S) : faceSize r e = faceSize r a :=
    (faceSize_eq_of_sameCycle r ((mem _).mp h)).symm
  have types (e : G.Dart) (em : e ∈ S) (four : 4 ∈ faceVector r e.fst) :
      faceVector r e.fst = [3,4,faceSize r a] ∨ faceVector r e.fst = [4,4,faceSize r a] := by
    obtain ⟨⟨t,ht,vec⟩,_⟩ := big_corner r hf hp.2.1 hk e ((sz em).symm ▸ large)
    rw [vec,sz em,List.mem_append,List.mem_singleton] at four
    have inc := four.resolve_right (by omega)
    have cert : ∀ l ∈ bigPrefixes, 4 ∈ l → l = [3,4] ∨ l = [4,4] := by decide
    rcases cert t ht inc with h|h <;> simp [vec,h,sz em]
  have cube (e : G.Dart) (em : e ∈ S) (four : 4 ∈ faceVector r e.fst) :
      r (r (r e)) = e := by
    let V := Finset.univ.filter fun x : G.Dart => x.fst = e.fst
    have vm (x : G.Dart) : x ∈ V ↔ r.SameCycle e x := by simp [V,hr,eq_comm]
    have lap := (Nonagon.orbit_cycle r e V vm).pow_card_apply ((vm _).mpr Equiv.Perm.SameCycle.rfl)
    have len := (faceVector_spec r e.fst hf).2.2.1
    have deg : Nat.card (G.neighborSet e.fst) = 3 := by
      rcases types e em four with h|h <;> simpa [h] using len.symm
    have card : V.card = 3 := by simpa [V,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using deg
    rw [card] at lap
    simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using lap
  have form (e : G.Dart) (em : e ∈ S) (four : 4 ∈ faceVector r e.fst) :
      (faceSize r (r e) = 3 ∨ faceSize r (r e) = 4) ∧
      (faceSize r (r.symm e) = 4 → faceSize r (r e) = 4 →
        faceVector r e.fst = [4,4,faceSize r a]) := by
    obtain ⟨u,v⟩ := Nonagon.corner r hr hp.2.1 e
    rw [sz em] at u v
    have ne3 : (3 == faceSize r a) = false := by simp; omega
    have ne4 : (4 == faceSize r a) = false := by simp; omega
    rcases types e em four with h|h <;> rw [h] at u v ⊢ <;>
      simp [List.erase_cons_tail,ne3,ne4] at u v
    · constructor
      · rcases u with q|q <;> simp_all
      · intro x y
        simp_all
    · simp_all
  let paired (e : G.Dart) := ∃ f ∈ S, (r e).symm = r f ∧ 4 ∈ faceVector r f.fst ∧ 4 ∈ faceVector r e.fst
  have noTri (e : G.Dart) (em : e ∈ S) (h : paired e) : faceSize r (r e) = 4 := by
    obtain ⟨f,fm,pair,hf',he'⟩ := h
    apply (form e em he').1.resolve_left
    intro tri
    have lap := period r e.symm
    rw [(squareCollarAcross r e).trans tri] at lap
    have pf : p (p e.symm) = r (r f) := by
      change r (r e.symm.symm).symm = _
      rw [SimpleGraph.Dart.symm_symm,pair]
    have ff := r.eq_symm_apply.mpr (cube f fm hf')
    have three : p (p (p e.symm)) = r (p.symm f) := by rw [pf,ff]; rfl
    have endTri : r (p.symm f) = e.symm := by
      rw [← three]
      simpa only [p,pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using lap
    have same : r (r (p.symm f)) = p e := congrArg r endTri
    have eq := largeDart_injective r hf hp.2.1 hk
      (a₁ := ⟨p.symm f,by rw [sz (prev fm)]; omega⟩)
      (a₂ := ⟨p e,by rw [sz (next em)]; omega⟩)
      (by change (p.symm f).fst = (p e).fst; rw [←same,rot,rot])
    have oe := congrArg Subtype.val eq
    change p.symm f = p e at oe
    have fixed : r (r (p.symm f)) = p.symm f := same.trans oe.symm
    have cyc := Nonagon.orbit_cycle r (p.symm f)
      (Finset.univ.filter fun z : G.Dart => z.fst = (p.symm f).fst)
      (fun z => by simp [hr,eq_comm])
    have dvd := (cyc.pow_apply_eq (by simp : p.symm f ∈ Finset.univ.filter fun z : G.Dart => z.fst = (p.symm f).fst) (n := 2)).mp (by simpa [pow_two] using fixed)
    have deg := hp.2.1 (p.symm f).fst
    simp only [G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] at dvd
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have advance (e : G.Dart) (em : e ∈ S) (h : paired e) : paired (p e) := by
    have sq := noTri e em h
    obtain ⟨f,fm,pair,hf',he'⟩ := h
    have cycle := period r e.symm
    have opposite := (squareCollarAcross r e).trans sq
    rw [opposite] at cycle
    have pf : p (p e.symm) = r (r f) := by
      change r (r e.symm.symm).symm = _
      rw [SimpleGraph.Dart.symm_symm,pair]
    have ff := r.eq_symm_apply.mpr (cube f fm hf')
    have three : p (p (p e.symm)) = r (p.symm f) := by rw [pf,ff]; rfl
    have endSq : p (r (p.symm f)) = e.symm := by
      rw [←three]
      simpa only [p,pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using cycle
    have en : 4 ∈ faceVector r (p e).fst := (mem_faceVector_iff r _ _).mpr ⟨e.symm,(rot e.symm).symm,opposite⟩
    have trisz := faceSize_eq_of_sameCycle r (a := e.symm)
      (Equiv.Perm.SameCycle.rfl.apply_right.apply_right.apply_right (f := p))
    rw [three,opposite] at trisz
    have fn' : 4 ∈ faceVector r (p.symm f).fst :=
      (mem_faceVector_iff r _ _).mpr ⟨_,rot (p.symm f),trisz.symm⟩
    refine ⟨p.symm f,prev fm,?_,fn',en⟩
    have revEq : (r (p.symm f)).symm = r (p e) := by
      apply r.injective
      apply r.injective
      change r (p (r (p.symm f))) = _
      rw [endSq,cube (p e) (next em) en]
      rfl
    simpa only [SimpleGraph.Dart.symm_symm] using (congrArg SimpleGraph.Dart.symm revEq).symm
  intro b bm hit
  obtain ⟨u,v⟩ := Nonagon.corner r hr hp.2.1 d
  rw [sz dm,shape] at u v
  have ne : (4 == faceSize r a) = false := by simp; omega
  simp [List.erase_cons_tail,ne] at u
  simp [List.erase_cons_tail,ne,u] at v
  have fd : 4 ∈ faceVector r d.fst := by simp [shape]
  have rd := r.eq_symm_apply.mpr (cube d dm fd)
  let z := (r d).symm
  have z4 : faceSize r z = 4 := (squareCollarAcross r (r d)).trans (rd ▸ u)
  have rz4 : faceSize r (r z) = 4 := (squareCollarAcross r z).symm.trans v
  have fb : 4 ∈ faceVector r b.fst := (mem_faceVector_iff r _ _).mpr ⟨z,hit.symm,z4⟩
  have eq : z = r b := by
    have cy := Nonagon.orbit_cycle r b (Finset.univ.filter fun e : G.Dart => e.fst = b.fst)
      (fun e => by simp [hr,eq_comm])
    obtain ⟨i,ilen,eq⟩ := cy.exists_pow_eq (by simp : b ∈ Finset.univ.filter fun e : G.Dart => e.fst = b.fst) (by simp [z,hit] : z ∈ Finset.univ.filter fun e : G.Dart => e.fst = b.fst)
    have len := (faceVector_spec r b.fst hf).2.2.1
    have deg : Nat.card (G.neighborSet b.fst) = 3 := by
      rcases types b bm fb with h|h <;> simpa [h] using len.symm
    simp only [G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card,deg] at ilen
    interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
    · rw [←eq,sz bm] at z4; omega
    · exact eq.symm
    · rw [←eq,cube b bm fb,sz bm] at rz4; omega
  have start : paired d := ⟨b,bm,eq,fb,fd⟩
  have all (e : G.Dart) (em : e ∈ S) : paired e := by
    obtain ⟨i,hi,eq⟩ := (Nonagon.orbit_cycle p a S mem).exists_pow_eq dm em
    clear hi
    subst e
    clear em
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact advance _ ((Nonagon.orbit_cycle p a S mem).1.mapsTo.iterate i dm) ih
  apply not_all_square_corners r hp hr he hf hk a large
  intro e em
  have pairedE := all e em
  obtain ⟨_,_,_,_,has4⟩ := pairedE
  have other := noTri (p.symm e) (prev em) (all _ (prev em))
  have reverse : (p.symm e).symm = r.symm e := SimpleGraph.Dart.symm_symm _
  rw [←squareCollarAcross,reverse] at other
  exact (form e em has4).2 other (noTri e em (all e em))

end OMA.Ghidelli.Collar

namespace OMA.Ghidelli.Collar
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

/-- A triangle across an edge of a large face has its third vertex outside
that face. If it returns to the boundary, the middle triangle at its tip
forces two more returning triangles. Injectivity forces the whole ring. -/
theorem triangle_tip_outside (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a d : G.Dart) (large : 42 ≤ faceSize r a) (dm : d ∈ boundaryDarts r a)
    (tri : faceSize r d.symm = 3) :
    ∀ b ∈ boundaryDarts r a, b.fst ≠ ((faceSuccessor r ^ 2) d.symm).fst := by
  classical
  let p := faceSuccessor r
  let S := boundaryDarts r a
  let N := faceSize r a
  let tip (e : G.Dart) := p (p e.symm)
  let apex (e : G.Dart) := r (r (tip e))
  let ring (v : Fin n) := ∃ e ∈ S, e.fst = v
  let X := S.filter fun e => faceSize r e.symm = 3 ∧ ring (tip e).fst
  have mem (e : G.Dart) : e ∈ S ↔ p.SameCycle a e := mem_boundaryDarts r
  have next {e : G.Dart} (h : e ∈ S) : p e ∈ S := (mem _).mpr ((mem _).mp h).apply_right
  have prev {e : G.Dart} (h : e ∈ S) : p.symm e ∈ S := (mem _).mpr ((mem _).mp h).symm_apply_right
  have sz {e : G.Dart} (h : e ∈ S) : faceSize r e = N := (faceSize_eq_of_sameCycle r ((mem _).mp h)).symm
  have rot (e : G.Dart) : (r e).fst = e.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have root (e : G.Dart) : (p e).fst = e.snd := rot e.symm
  have same (e : G.Dart) : faceSize r (p e) = faceSize r e :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have across (e : G.Dart) : faceSize r (r e) = faceSize r e.symm := by
    simpa only [show p e.symm = r e from congrArg r e.symm_symm] using same e.symm
  have back (e : G.Dart) : r.symm (p e) = e.symm := r.symm_apply_apply _
  have lap (e : G.Dart) (h : faceSize r e = 3) : p (p (p e)) = e := by
    have l := (Nonagon.orbit_cycle p e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
      ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
    rw [card_boundaryDarts,h] at l
    simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using l
  have unique (x y : G.Dart) (hx : 42 ≤ faceSize r x) (hy : 42 ≤ faceSize r y)
      (hv : x.fst = y.fst) : x = y :=
    congrArg Subtype.val (largeDart_injective r hf hp.2.1 hk (a₁ := ⟨x,by omega⟩) (a₂ := ⟨y,by omega⟩) hv)
  have nonconsecutive (e : G.Dart) (h : 42 ≤ faceSize r e.symm) : faceSize r (p e).symm < 42 := by
    by_contra! h'
    have eq := unique (r.symm (p e)) (r (p e)) (by rwa [back]) (by rwa [across])
      (by rw [rot,back,root]; rfl)
    have cy := Nonagon.orbit_cycle r (p e) (Finset.univ.filter fun x : G.Dart => x.fst = (p e).fst)
      (fun x => by simp [hr,eq_comm])
    have fixed := congrArg r eq.symm
    rw [r.apply_symm_apply] at fixed
    have dvd := (cy.pow_apply_eq (by simp : p e ∈ Finset.univ.filter fun z : G.Dart => z.fst = (p e).fst) (n := 2)).mp (by simpa [pow_two] using fixed)
    simp only [G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] at dvd
    have lo := hp.2.1 (p e).fst
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have inspect (e : G.Dart) (hx : e ∈ X) :
      apex e ∈ S ∧ faceVector r (tip e).fst = [3,3,3,N] ∧
      r (apex e) = r.symm (tip e) ∧ faceSize r (r (tip e)) = 3 ∧ faceSize r (r (apex e)) = 3 := by
    obtain ⟨em,ht,⟨b,bm,bv⟩⟩ := Finset.mem_filter.mp hx
    have cap : 42 ≤ faceSize r b := by rw [sz bm]; exact large
    have close := lap e.symm ht
    have sz0 : faceSize r (tip e) = 3 := (same _).trans ((same _).trans ht)
    have small1 : faceSize r (r.symm (tip e)) < 42 := by
      rw [show r.symm (tip e) = (p e.symm).symm from back _]
      apply nonconsecutive
      simpa [sz em] using large
    have small2 : faceSize r (r (tip e)) < 42 := by
      rw [across]
      by_contra! h
      have := nonconsecutive (tip e) h
      change faceSize r (p (p (p e.symm))).symm < 42 at this
      rw [close,SimpleGraph.Dart.symm_symm,sz em] at this
      omega
    obtain ⟨⟨l,hl,vec⟩,_⟩ := big_corner r hf hp.2.1 hk b cap
    rw [bv,sz bm] at vec
    let t := tip e
    let V := Finset.univ.filter fun z : G.Dart => z.fst = t.fst
    have vm (z : G.Dart) : z ∈ V ↔ r.SameCycle t z := by simp [V,hr,eq_comm]
    have cy := Nonagon.orbit_cycle r t V vm
    have here := (vm t).mpr Equiv.Perm.SameCycle.rfl
    have card : V.card = (l ++ [N]).length := by
      rw [←vec,(faceVector_spec r _ hf).2.2.1]
      simp [V,t,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    have row : l.length = 2 ∨ l = [3,3,3] := by
      have test : ∀ k ∈ bigPrefixes, k.length = 2 ∨ k = [3,3,3] := by decide
      exact test l hl
    obtain ⟨i,ilen,eq⟩ := cy.exists_pow_eq here ((vm _).mpr ((hr _ _).mpr bv.symm))
    have per := cy.pow_card_apply here
    rw [card,List.length_append,List.length_singleton] at per ilen
    change faceSize r t = 3 at sz0
    change faceSize r (r.symm t) < 42 at small1
    change faceSize r (r t) < 42 at small2
    have eqB : r (r t) = b ∧ l = [3,3,3] ∧ r (r (r t)) = r.symm t := by
      rcases row with len|rfl
      · rw [len] at ilen per
        have ret : r (r t) = r.symm t := r.eq_symm_apply.mpr per
        interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        all_goals rw [←eq] at cap
        · omega
        · omega
        · rw [ret] at cap; omega
      · change i < 4 at ilen
        have ret : r (r (r t)) = r.symm t := r.eq_symm_apply.mpr per
        refine ⟨?_,rfl,ret⟩
        interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at eq
        · rw [←eq] at cap; omega
        · rw [←eq] at cap; omega
        · exact eq
        · rw [←eq,ret] at cap; omega
    have size3 (z : G.Dart) (hz : z.fst = t.fst) (small : faceSize r z < 42) : faceSize r z = 3 := by
      have inc := (mem_faceVector_iff r _ _).mpr ⟨z,hz,rfl⟩
      change faceSize r z ∈ faceVector r (tip e).fst at inc
      rw [vec,eqB.2.1] at inc
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at inc
      change 42 ≤ N at large
      omega
    exact ⟨by change r (r t) ∈ S; rwa [eqB.1],by rw [vec,eqB.2.1]; rfl,eqB.2.2,
      size3 _ (rot _) small2,by change faceSize r (r (r (r t))) = 3; rw [eqB.2.2]; exact size3 _ (((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm) small1⟩
  have step (e : G.Dart) (em : e ∈ X) : apex e ∈ X ∧ p.symm (apex e) ∈ X := by
    obtain ⟨bm,_,eq,sz1,sz2⟩ := inspect e em
    obtain ⟨sm,ht,_⟩ := Finset.mem_filter.mp em
    have eq' : r.symm (apex e) = r (tip e) := r.symm_apply_apply _
    have h : faceSize r (apex e).symm = 3 := (across _).symm.trans sz2
    have t : tip (apex e) = r (p e.symm) := by
      change p (p (apex e).symm) = _
      rw [show p (apex e).symm = r (apex e) from congrArg r (apex e).symm_symm,eq]
      rw [show r.symm (tip e) = (p e.symm).symm from back _]
      exact congrArg r (p e.symm).symm_symm
    have hs : (p.symm (apex e)).symm = r (tip e) :=
      (SimpleGraph.Dart.symm_symm _).trans eq'
    have close := lap (p.symm (apex e)).symm (hs ▸ sz1)
    have tt : tip (p.symm (apex e)) = (tip e).symm := by
      apply p.injective
      exact close.trans (hs.trans (congrArg r (tip e).symm_symm).symm)
    refine ⟨Finset.mem_filter.mpr ⟨bm,h,⟨e,sm,?_⟩⟩,
      Finset.mem_filter.mpr ⟨prev bm,hs ▸ sz1,⟨p e,next sm,?_⟩⟩⟩
    · rw [t,rot,root]; rfl
    · rw [tt,root]
      have endRoot := congrArg (fun z : G.Dart => z.fst) (lap e.symm ht)
      rw [root] at endRoot
      exact endRoot.symm
  have inj : Function.Injective apex := r.injective.comp (r.injective.comp
    (p.injective.comp (p.injective.comp SimpleGraph.Dart.symm_involutive.injective)))
  have imageEq : X.image apex = X := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr (fun e h => (step e h).1)) (by rw [Finset.card_image_of_injective _ inj])
  have closed {e : G.Dart} (h : e ∈ X) : p.symm e ∈ X := by
    rw [←imageEq] at h
    obtain ⟨f,fm,rfl⟩ := Finset.mem_image.mp h
    exact (step f fm).2
  intro b bm hit
  have start : d ∈ X := Finset.mem_filter.mpr ⟨dm,tri,b,bm,hit⟩
  have all (e : G.Dart) (em : e ∈ S) : e ∈ X := by
    have cy := Nonagon.orbit_cycle p a S mem
    obtain ⟨i,_,eq⟩ := cy.exists_pow_eq em dm
    have h (j : ℕ) : (p.symm ^ j) d ∈ X := by
      induction j with
      | zero => simpa using start
      | succ j ih => simpa only [pow_succ',Equiv.Perm.mul_apply] using closed ih
    have undo : (p.symm^i) d = e := by
      rw [←eq]
      change ((p⁻¹)^i) ((p^i) e) = e
      rw [inv_pow]; exact (p^i).symm_apply_apply e
    exact undo ▸ h i
  have triple (e : G.Dart) (em : e ∈ S) : faceVector r e.fst = [3,3,3,N] := by
    have h := all e em
    rw [←imageEq] at h
    obtain ⟨f,hm,rfl⟩ := Finset.mem_image.mp h
    simpa only [apex,rot] using (inspect f hm).2.1
  have adjacent {v w : Fin n} (vw : G.Adj v w) (vm : ring v) : ring w := by
    obtain ⟨e,em,rfl⟩ := vm
    let z : G.Dart := ⟨(_,w),vw⟩
    let V := Finset.univ.filter fun x : G.Dart => x.fst = e.fst
    have vm' (x : G.Dart) : x ∈ V ↔ r.SameCycle e x := by simp [V,hr,eq_comm]
    have cy := Nonagon.orbit_cycle r e V vm'
    have card : V.card = 4 := by
      have len := (faceVector_spec r e.fst hf).2.2.1
      rw [triple e em] at len
      simpa [V,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using len.symm
    have here := (vm' _).mpr Equiv.Perm.SameCycle.rfl
    have per := cy.pow_card_apply here
    rw [card] at per
    have back3 : r (r (r e)) = r.symm e := r.eq_symm_apply.mpr per
    obtain ⟨i,hi,eq⟩ := cy.exists_pow_eq here ((vm' z).mpr ((hr _ _).mpr rfl))
    rw [card] at hi
    change ring z.snd
    rw [←eq]
    interval_cases i <;> simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
    · exact ⟨p e,next em,root e⟩
    · have ret := (Finset.mem_filter.mp (all e em)).2.2
      change ring (p (p e.symm)).fst at ret
      rwa [root,show p e.symm = r e from congrArg r e.symm_symm] at ret
    · let g := p.symm e
      have gx := all g (prev em)
      have tipEq : tip g = (r (r e)).symm := by
        apply p.injective
        have h := lap g.symm (Finset.mem_filter.mp gx).2.1
        change p (tip g) = g.symm at h
        rw [h,show p (r (r e)).symm = r (r (r e)) from congrArg r (r (r e)).symm_symm,back3]
        exact SimpleGraph.Dart.symm_symm _
      have ret := (Finset.mem_filter.mp gx).2.2
      rwa [tipEq] at ret
    · rw [back3]; exact ⟨p.symm e,prev em,rfl⟩
  have every (v : Fin n) : ring v := by
    have reach := (G.reachable_iff_reflTransGen d.fst v).mp (hp.1.preconnected d.fst v)
    induction reach with
    | refl => exact ⟨d,dm,rfl⟩
    | tail _ h ih => exact adjacent h ih
  have iso := antiprism_of_uniform_triangles hp.1 hr he hf hp.2.1 hk a (by omega) fun v => by
    obtain ⟨e,em,rfl⟩ := every v
    exact ⟨N,by change 42 ≤ N at large; omega,triple _ em⟩
  exact (hp.2.2.1 _ (by omega)).2 iso

end OMA.Ghidelli.Collar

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

namespace OMA.Ghidelli.Collar
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

private def ringSum (cost : ℕ → ℕ → ℕ → ℚ) (cyc : List ℕ) : ℚ :=
  if pos : 0 < cyc.length then
    let _ : NeZero cyc.length := ⟨pos.ne'⟩
    ∑ i : Fin cyc.length, cost (cyc.get (i-1)) (cyc.get i) (cyc.get (i+1))
  else 0

private theorem sum_ofFn {q : ℕ} [NeZero q] (f : Fin q → ℕ) (cost : ℕ → ℕ → ℕ → ℚ) :
    ringSum cost (List.ofFn f) =
      ∑ i : Fin q, cost (f (i-1)) (f i) (f (i+1)) := by
  unfold ringSum
  split_ifs with h
  · apply Finset.sum_equiv (finCongr (List.length_ofFn)) (by simp)
    intro i _
    simp [List.get_eq_getElem]
    congr 2 <;> apply Fin.ext <;> simp [Fin.sub_def,Fin.add_def]
  · simp at h
    exact (NeZero.ne q h).elim

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

open Classical in
private theorem cyclic_sum (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n)
    (cost : ℕ → ℕ → ℕ → ℚ) (tag : ℕ → ℕ) :
    ∃ w : List ℕ, w.Perm ((faceVector r v).map tag) ∧
      (∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        cost (tag (faceSize r (r.symm e))) (tag (faceSize r e)) (tag (faceSize r (r e)))) = ringSum cost w := by
  classical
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
  refine ⟨w.map tag, perm.map _,?_⟩
  change (∑ e ∈ s, _) = _
  rw [←image, Finset.sum_map]
  simp only [w,List.map_ofFn]
  rw [sum_ofFn]
  simp only [emb,Function.Embedding.coeFn_mk,prev,next,Function.comp_apply,f]

def endUnits (a : ℕ) : ℚ := if a = 3 then -1 else if a = 6 then -2 else 2

def tipUnits (a b : ℕ) : ℚ :=
  if (a = 3 ∨ a = 6) ∧ (b = 3 ∨ b = 6) then -(endUnits a + endUnits b) else 0

def innerCost (a x b : ℕ) : ℚ :=
  (if x = 3 then tipUnits a b else 0) + (if x = 4 ∧ b = 4 then 2 else 0)

def rimCost (a x b : ℕ) : ℚ :=
  (if x = 3 ∧ 42 ≤ b then endUnits a else 0) +
  (if x = 3 ∧ 42 ≤ a then endUnits b else 0) -
  (if 42 ≤ a ∧ x = 4 ∧ b = 4 then 2 else 0)

private def checkOutside (t : FaceRow) := (List.range 42).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  decide ((∀ i ∈ t.initial, i ≤ m) → 3 ≤ m → 0 < K →
    ∀ w ∈ l.permutations', ringSum innerCost w ≤ 210 * K)

set_option maxHeartbeats 3500000 in
private theorem outside_checked : faceRows.all checkOutside = true := by decide +kernel

open Classical in
theorem inner_budget (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (v : Fin n) (outside : ∀ e : G.Dart, e.fst = v → faceSize r e < 42) :
    (∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      innerCost (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))) ≤ 210 * curvature r v := by
  obtain ⟨t,ht,m,hm,vec,eq⟩ := vertex_row r hf v (hd v) (hk v)
  have hs := (faceVector_spec r v hf).1
  rw [vec,List.pairwise_append] at hs
  have ord : ∀ i ∈ t.initial, i ≤ m := fun i hh => hs.2.2 i hh m (by simp)
  obtain ⟨e,ev,em⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  have cap := outside e ev
  have test := List.all_eq_true.mp outside_checked t ht
  unfold checkOutside at test
  obtain ⟨w,perm,sum⟩ := cyclic_sum r hr hd v innerCost id
  simp only [List.map_id] at perm
  simp only [id_eq] at sum
  rw [sum,eq]
  exact of_decide_eq_true (List.all_eq_true.mp test m (List.mem_range.mpr (by omega)))
    ord hm (eq ▸ hk _) w (List.mem_permutations'.mpr (vec ▸ perm))

open Classical in
theorem rim_budget (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (d : G.Dart) (large : 42 ≤ faceSize r d) :
    (∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d.fst),
      rimCost (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))) ≤
      210 * ((bigBonus (faceVector r d.fst) : ℚ)/60) - 2 := by
  classical
  obtain ⟨⟨t,ht,vec⟩,_⟩ := big_corner r hf hd hk d large
  let tag (x : ℕ) := min x 42
  have cost (a x b : ℕ) : rimCost (tag a) (tag x) (tag b) = rimCost a x b := by
    have eq (j k : ℕ) (h : k < 42) : tag j = k ↔ j = k := by unfold tag; omega
    have big (j : ℕ) : 42 ≤ tag j ↔ 42 ≤ j := by unfold tag; omega
    simp only [rimCost,endUnits,eq _ 3 (by decide),eq _ 4 (by decide),eq _ 6 (by decide),big]
  have unchanged : t.map tag = t := by
    simp only [bigPrefixes,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have mapped : (faceVector r d.fst).map tag = t ++ [42] := by
    rw [vec,List.map_append,unchanged]; simp [tag,Nat.min_eq_right large]
  have bonus : bigBonus (faceVector r d.fst) = bigBonus (t ++ [42]) := by
    rw [vec]
    simp only [bigPrefixes,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have cert : ∀ l ∈ bigPrefixes, ∀ w ∈ (l ++ [42]).permutations',
      ringSum rimCost w ≤ 210 * ((bigBonus (l ++ [42]) : ℚ)/60) - 2 := by decide +kernel
  obtain ⟨w,perm,sum⟩ := cyclic_sum r hr hd d.fst rimCost tag
  simp only [cost] at sum
  rw [sum,bonus]
  exact cert t ht w (List.mem_permutations'.mpr (mapped ▸ perm))

end OMA.Ghidelli.Collar

namespace OMA.Ghidelli.Collar
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

private noncomputable def leftEnd (e : G.Dart) : ℚ :=
  if faceSize r e = 3 ∧ 42 ≤ faceSize r (r e) then endUnits (faceSize r (r.symm e)) else 0

private noncomputable def rightEnd (e : G.Dart) : ℚ :=
  if faceSize r e = 3 ∧ 42 ≤ faceSize r (r.symm e) then endUnits (faceSize r (r e)) else 0

private noncomputable def third (e : G.Dart) : ℚ :=
  if faceSize r e = 3 ∧ 42 ≤ faceSize r ((faceSuccessor r e).symm) then
    tipUnits (faceSize r (r.symm e)) (faceSize r (r e)) else 0

private noncomputable def square (e : G.Dart) : ℚ :=
  if 42 ≤ faceSize r (r.symm e) ∧ faceSize r e = 4 ∧ faceSize r (r e) = 4 then 2 else 0

private noncomputable def cost (e : G.Dart) : ℚ :=
  leftEnd r e + rightEnd r e + third r e - square r e + square r e.symm

private theorem opposite (e : G.Dart) : faceSize r (r e) = faceSize r e.symm := by
  simpa only [show faceSuccessor r e.symm = r e from congrArg r e.symm_symm] using
    (faceSize_eq_of_sameCycle r (a := e.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem triLap (e : G.Dart) (h : faceSize r e = 3) :
    let p := faceSuccessor r
    p (p (p e)) = e := by
  classical
  have l := (Nonagon.orbit_cycle (faceSuccessor r) e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,h] at l
  simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using l

private theorem edge_nonneg (e : G.Dart) :
    let p := faceSuccessor r
    0 ≤ leftEnd r e + rightEnd r (p e) + third r (p (p e)) := by
  let p := faceSuccessor r
  have sz (x : G.Dart) : faceSize r (p x) = faceSize r x :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have back (x : G.Dart) : r.symm (p x) = x.symm := r.symm_apply_apply _
  change 0 ≤ leftEnd r e + rightEnd r (p e) + third r (p (p e))
  by_cases ht : faceSize r e = 3
  · have close : p (p (p e)) = e := triLap r e ht
    have eq : faceSize r (r.symm e) = faceSize r (p (p e)).symm := by
      rw [←back (p (p e)),close]
    by_cases hb : 42 ≤ faceSize r e.symm
    · simp only [leftEnd,rightEnd,third,sz,ht,true_and,opposite,back,eq,
        show faceSuccessor r (p (p e)) = e from close,hb,if_true]
      unfold tipUnits endUnits
      split_ifs <;> norm_num <;> omega
    · simp [leftEnd,rightEnd,third,sz,ht,opposite,back,
        show faceSuccessor r (p (p e)) = e from close,hb]
  · simp [leftEnd,rightEnd,third,sz,ht]

open Classical in
private theorem total_cost : 0 ≤ ∑ e, cost r e := by
  classical
  let p := faceSuccessor r
  have h := Finset.sum_nonneg (s := Finset.univ) (fun e _ => edge_nonneg r e)
  change 0 ≤ ∑ e, (leftEnd r e + rightEnd r (p e) + third r ((p*p) e)) at h
  simp only [Finset.sum_add_distrib,Equiv.sum_comp] at h
  let rev : Equiv.Perm G.Dart := ⟨SimpleGraph.Dart.symm,SimpleGraph.Dart.symm,
    SimpleGraph.Dart.symm_involutive,SimpleGraph.Dart.symm_involutive⟩
  have cancel : ∑ e : G.Dart, square r e.symm = ∑ e, square r e := Equiv.sum_comp rev _
  simp only [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,cancel,sub_add_cancel]
  exact h

/-- No PCC map has a face of 106 or more sides. One unit of curvature
belongs to the face itself, and its collar requires at least N/105 more. -/
theorem no_face_ge_106 (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (a : G.Dart) :
    faceSize r a ≤ 105 := by
  classical
  by_contra! far
  have large : 42 ≤ faceSize r a := by omega
  let S := boundaryDarts r a
  let R := S.image fun e => e.fst
  have rot (e : G.Dart) : (r e).fst = e.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have prev (e : G.Dart) : (r.symm e).fst = e.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm
  have orbit (e : G.Dart) (h : 42 ≤ faceSize r e) : e ∈ S :=
    (mem_boundaryDarts r).mpr (no_two_big_faces hp hr he hf hk a e large h)
  let V (v : Fin n) := Finset.univ.filter fun d : G.Dart => d.fst = v
  let C (v : Fin n) := ∑ e ∈ V v, cost r e
  have on (v : Fin n) (hv : v ∈ R) : C v ≤ 210*((bigBonus (faceVector r v) : ℚ)/60)-2 := by
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp hv
    have same := faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp dm)
    have budget := rim_budget r hr hf hp.2.1 hk d (same ▸ large)
    refine le_trans (Finset.sum_le_sum (s := V d.fst) (fun e em => ?_)) budget
    have ev := (Finset.mem_filter.mp em).2
    have noTip : third r e = 0 := by
      unfold third
      split_ifs with cond
      · obtain ⟨tr,big⟩ := cond
        let b := (faceSuccessor r e).symm
        have cyc : (faceSuccessor r ^ 2) b.symm = e := by
          simpa only [b,SimpleGraph.Dart.symm_symm,pow_two,Equiv.Perm.mul_apply] using triLap r e tr
        have tr' : faceSize r b.symm = 3 := by
          simp only [b,SimpleGraph.Dart.symm_symm,←faceSize_eq_of_sameCycle r
            (a := e) Equiv.Perm.SameCycle.rfl.apply_right,tr]
        have ne := triangle_tip_outside r hp hr he hf hk a b large (orbit b big) tr' d dm
        exact (ne (by rw [cyc,ev])).elim
      · rfl
    have noSquare : square r e.symm = 0 := by
      unfold square
      split_ifs with cond
      · obtain ⟨big,h₄,h₄'⟩ := cond
        let b := r.symm e.symm
        have vec := (big_corner r hf hp.2.1 hk b big).1
        obtain ⟨l,hl,vl⟩ := vec
        have rb : r b = e.symm := r.apply_symm_apply _
        have corners := Nonagon.corner r hr hp.2.1 e.symm
        rw [h₄,h₄'] at corners
        have hvb : e.symm.fst = b.fst := (prev _).symm
        rw [hvb,vl] at corners
        have small : 4 ∈ (l ++ [faceSize r b]).erase 4 := List.mem_of_mem_erase corners.2
        have l4 : l = [4,4] := by
          have incl := List.mem_of_mem_erase small
          rw [List.mem_append,List.mem_singleton] at incl
          change 42 ≤ faceSize r b at big
          have cert : ∀ t ∈ bigPrefixes, 4 ∈ t → t = [3,4] ∨ t = [4,4] := by decide
          rcases cert l hl (incl.resolve_right (by omega)) with h|h
          · rw [h] at small
            change 4 ∈ [3,faceSize r b] at small
            simp at small
            omega
          · exact h
        have sb := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp (orbit b big))).symm
        have ne := square_spoke_outside_mixed r hp hr he hf hk a b large (orbit b big)
          (by rw [vl,l4,sb]; rfl) d dm
        exact (ne (by rw [rb]; exact ev.symm)).elim
      · rfl
    rw [cost,noTip,noSquare,add_zero,add_zero]
    exact le_rfl
  have off (v : Fin n) (hv : v ∈ Rᶜ) : C v ≤ 210*curvature r v := by
    have cap (e : G.Dart) (ev : e.fst = v) : faceSize r e < 42 := by
      by_contra! big
      exact (Finset.mem_compl.mp hv) (Finset.mem_image.mpr ⟨e,orbit _ big,ev⟩)
    refine le_trans (Finset.sum_le_sum (s := V v) (fun e em => ?_)) (inner_budget r hr hf hp.2.1 hk v cap)
    have ev := (Finset.mem_filter.mp em).2
    have noL := not_le.mpr (cap _ ((rot e).trans ev))
    have noR := not_le.mpr (cap _ ((prev e).trans ev))
    have hthird : third r e ≤ (if faceSize r e = 3 then tipUnits (faceSize r (r.symm e)) (faceSize r (r e)) else 0) := by
      unfold third tipUnits endUnits
      split_ifs <;> norm_num <;> omega
    have hSquare : square r e.symm ≤ (if faceSize r e = 4 ∧ faceSize r (r e) = 4 then 2 else 0) := by
      simp only [square,opposite,SimpleGraph.Dart.symm_symm]
      split_ifs <;> norm_num
      all_goals omega
    have zero : square r e = 0 := by simp [square,noR]
    simp only [cost,leftEnd,rightEnd,zero,noL,noR,and_false,if_false,zero_add,sub_zero,innerCost]
    exact add_le_add hthird hSquare
  have rim := Finset.sum_le_sum on
  have rest := Finset.sum_le_sum off
  have balance := big_ring_balance r hf hp.2.1 hk he a large
  change (∑ v ∈ R, (bigBonus (faceVector r v) : ℚ))/60 + ∑ v ∈ Rᶜ, curvature r v = 1 at balance
  have all : 0 ≤ ∑ v, C v := by
    change 0 ≤ ∑ v, ∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), cost r e
    rw [Finset.sum_fiberwise]
    exact total_cost r
  rw [← Finset.sum_add_sum_compl R C] at all
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul] at rim
  rw [←Finset.mul_sum] at rest
  have size := largeFace_boundary_card r hf hp.2.1 hk a (by omega)
  change R.card = faceSize r a at size
  rw [size] at rim
  have hq : (106:ℚ) ≤ faceSize r a := by exact_mod_cast far
  linarith

end OMA.Ghidelli.Collar

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1.H2 := by
  intro n G hp _ r hr he hf hk
  rintro ⟨a,large⟩
  have := OMA.Ghidelli.Collar.no_face_ge_106 r hp hr he hf hk a
  omega
