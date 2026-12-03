import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1

-- LocalCurvature
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
private def reciprocalSize (m : ℕ) : ℚ := (m : ℚ)⁻¹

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

-- FaceTypes
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
def prefixBase (p : List ℕ) : ℚ :=
  1 - ((p.length + 1 : ℕ) : ℚ) / 2 + (p.map fun x : ℕ => (x : ℚ)⁻¹).sum

structure FaceRow where
  initial : List ℕ
  largestAllowed : Option ℕ
  firstBelow : Option ℕ
deriving DecidableEq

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

-- FaceBoundary
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
theorem faceSize_eq_of_sameCycle {a b : G.Dart} (h : (faceSuccessor r).SameCycle a b) :
    faceSize r a = faceSize r b := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro e
  exact ⟨h.symm.trans, h.trans⟩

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
theorem largeDart_injective :
    Function.Injective (fun d : {d : G.Dart // 12 ≤ faceSize r d} => d.val.fst) := by
  intro a b he
  apply Subtype.ext
  by_contra hne
  exact (Nat.not_lt_of_ge b.2) (two_large_incidences r hf _ (hd _) (hk _) _ _ rfl he.symm hne a.2)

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

-- GaussBonnet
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

-- LargeFaces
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

end OMA.Ghidelli

-- BigFaceRing
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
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

-- DiamondCycles
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
def Diamond (l : List ℕ) := l = [5,6,7] ∨ l = [3,3,5,7]

private abbrev Word := List ℕ

private abbrev Transitions := List (Word × Word)

private def words : List Word :=
  (([5,6,7] : Word).permutations' ++ ([3,3,5,7] : Word).permutations').eraseDups

private def diamondSide (x : Word) : ℕ := x[0]!

private def turn (x : Word) : Word := x.rotate 1

private def initial : Transitions :=
  ((words.product words).filter fun (x,y) => diamondSide x == diamondSide y &&
    words.any fun u => turn u == y && diamondSide u == diamondSide (turn x))

private def walk (edges : Transitions) : ℕ → Word → Word → Bool
  | 0, x, z => x == z
  | k+1, x, z => edges.any fun (a,b) => a == x && walk edges k b z

private def prune (edges : Transitions) : Transitions :=
  let cycles := edges.filter fun (x,y) => walk edges (diamondSide x - 1) y x
  cycles.filter fun (x,y) => cycles.any fun (u,v) => turn u == y && turn x == v

set_option maxRecDepth 8192 in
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
    angular r d ∈ words ∧ diamondSide (angular r d) = faceSize r d := by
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
    unfold diamondSide angular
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

theorem exists_nonDiamond [Nonempty (Fin n)] (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) : ∃ v, ¬ Diamond (faceVector r v) := by
  classical
  by_contra! hall
  let p := faceSuccessor r
  let w := angular r
  have hw := angular_spec r hr hall
  have t (d : G.Dart) : turn (w d) = w (r d) := (angular_turn r d).symm
  have hsize (d : G.Dart) : diamondSide (w d) = faceSize r d := (hw d).2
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
    have close (e : G.Dart) : walk es (diamondSide (w e) - 1) (w (p e)) (w e) = true := by
      have hlen := hf e
      have he := face_period r e
      have heq : (p ^ (faceSize r e - 1)) (p e) = e := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega)]
        exact he
      simpa only [hsize, heq] using walk_sound p w es h (p e) (faceSize r e - 1)
    let cycles := es.filter fun (x,y) => walk es (diamondSide x - 1) y x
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

-- SmallFaces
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

theorem face_ge_nine_of_209 {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) : ∃ d, 9 ≤ faceSize r d := by
  by_contra! hb
  exact exclude_209_by_gap (curvature r) (Fintype.card_fin _) (gaussBonnet G r he)
    (fun v => smallFace_gap r hf (fun d => Nat.le_of_lt_succ (hb d)) v (hd v) (hk v))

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

end OMA.Ghidelli

-- NonagonBoundary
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

end OMA.Ghidelli.Nonagon

-- TwoBigFaces
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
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

-- BeltRecognition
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

private theorem across (e : G.Dart) : faceSize r e.symm = faceSize r (r e) := by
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
  have hy := (across e).trans h₂
  have hz := (across (r := r) e.symm).symm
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
  have hy := (across e).trans h₂
  have hz := (across (r := r) e.symm).symm
  rw [SimpleGraph.Dart.symm_symm,h₁] at hz
  have ht := across (r := r) (r e.symm)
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
    have same := across (r := r) e
    rw [hb] at same
    have := f.bigSize e.fst
    omega
  exact (congrArg (fun d : G.Dart => d.snd) h).symm

private theorem triangle_diagonal (f : Frame r 4 3) (v : Fin n) :
    (r (r (f.big v))).snd = f.step (f.mate v) := by
  have h := f.triangle_cross (f.mate v)
  rw [f.triangle_reverse, f.mate_involution_of_reverse f.triangle_reverse v] at h
  exact (congrArg (fun d : G.Dart => d.fst) h).trans ((f.rotate _).trans ((f.rotate _).trans (f.root _)))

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

-- BeltCoordinates
namespace OMA.Ghidelli.Belt
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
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

-- NoTwoBigFaces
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

-- SquareCollar
namespace OMA.Ghidelli.Collar
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private theorem period (d : G.Dart) :
    (faceSuccessor r ^ faceSize r d) d = d := by
  classical
  have h := (Nonagon.orbit_cycle (faceSuccessor r) d _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rwa [card_boundaryDarts] at h

private theorem across (d : G.Dart) : faceSize r d.symm = faceSize r (r d) := by
  simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
    faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right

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
    have small := (across r (r e)).trans (rev ▸ es.2.2.1)
    rcases all (r e).symm hit.symm with h|h|h
    · rw [h,sz fm] at small; omega
    · exact ⟨f,fm,h⟩
    · have eq := congrArg r h
      rw [cube] at eq
      have hh := across r (r e).symm
      rw [SimpleGraph.Dart.symm_symm,eq,sz fm,es.2.1] at hh
      omega
  have propagate (e : G.Dart) (em : e ∈ S) (h : paired e) : paired (p e) := by
    obtain ⟨f,fm,pair⟩ := h
    have sh := localShape e em
    have sf := localShape f fm
    have sq := (across r e).trans sh.2.1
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
    exact ⟨(across r (r d)).trans h₂,(across r (spoke d)).symm.trans h₁⟩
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
    rw [(across r e).trans tri] at lap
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
    have opposite := (across r e).trans sq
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
  have z4 : faceSize r z = 4 := (across r (r d)).trans (rd ▸ u)
  have rz4 : faceSize r (r z) = 4 := (across r z).symm.trans v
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
  rw [←across,reverse] at other
  exact (form e em has4).2 other (noTri e em (all e em))

end OMA.Ghidelli.Collar

-- TriangleCollar
namespace OMA.Ghidelli.Collar
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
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

-- MediumFaceDischarge
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
def endpoint (a : ℕ) (K : ℚ) := if a ≤ 5 then (K - 2/209)/2 else K - 2/209

def Medium (m : ℕ) := m = 12 ∨ 14 ≤ m ∧ m ≤ 39

instance (m : ℕ) : Decidable (Medium m) := by unfold Medium; infer_instance

def Bad (a : ℕ) := 7 ≤ a ∧ a ≤ 11

instance (a : ℕ) : Decidable (Bad a) := by unfold Bad; infer_instance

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

-- CollarBudget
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

-- SingleBigFace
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

-- HeartSeedCollar
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Collar
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private def checkOutside (t : FaceRow) := (List.range 42).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  decide ((∀ i ∈ t.initial, i ≤ m) → 3 ≤ m → 0 < K →
    ∀ w ∈ l.permutations', OMA.Ghidelli.Collar.ringSum innerCost w ≤ 210 * K - 5/41)

set_option maxHeartbeats 3500000 in
private theorem outside_checked : faceRows.all checkOutside = true := by decide +kernel

open Classical in
private theorem inner_margin (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (v : Fin n) (outside : ∀ e : G.Dart, e.fst = v → faceSize r e < 42) :
    (∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      innerCost (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))) ≤ 210 * curvature r v - 5/41 := by
  obtain ⟨t,ht,m,hm,vec,eq⟩ := vertex_row r hf v (hd v) (hk v)
  have hs := (faceVector_spec r v hf).1
  rw [vec,List.pairwise_append] at hs
  have ord : ∀ i ∈ t.initial, i ≤ m := fun i hh => hs.2.2 i hh m (by simp)
  obtain ⟨e,ev,em⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  have cap := outside e ev
  have test := List.all_eq_true.mp outside_checked t ht
  unfold checkOutside at test
  obtain ⟨w,perm,sum⟩ := OMA.Ghidelli.Collar.cyclic_sum r hr hd v innerCost id
  simp only [List.map_id] at perm
  simp only [id_eq] at sum
  rw [sum,eq]
  exact of_decide_eq_true (List.all_eq_true.mp test m (List.mem_range.mpr (by omega)))
    ord hm (eq ▸ hk _) w (List.mem_permutations'.mpr (vec ▸ perm))

theorem collar_size_inequality (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (a : G.Dart) (large : 42 ≤ faceSize r a) :
    2*(faceSize r a : ℚ) + ((n : ℚ) - faceSize r a)*(5/41) ≤ 210 := by
  classical
  let S := boundaryDarts r a
  let R := S.image fun e => e.fst
  have rot (e : G.Dart) : (r e).fst = e.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have prev (e : G.Dart) : (r.symm e).fst = e.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm
  have orbit (e : G.Dart) (h : 42 ≤ faceSize r e) : e ∈ S :=
    (mem_boundaryDarts r).mpr (no_two_big_faces hp hr he hf hk a e large h)
  let V (v : Fin n) := Finset.univ.filter fun d : G.Dart => d.fst = v
  let C (v : Fin n) := ∑ e ∈ V v, OMA.Ghidelli.Collar.cost r e
  have on (v : Fin n) (hv : v ∈ R) : C v ≤ 210*((bigBonus (faceVector r v) : ℚ)/60)-2 := by
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp hv
    have same := faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp dm)
    have budget := rim_budget r hr hf hp.2.1 hk d (same ▸ large)
    refine le_trans (Finset.sum_le_sum (s := V d.fst) (fun e em => ?_)) budget
    have ev := (Finset.mem_filter.mp em).2
    have noTip : OMA.Ghidelli.Collar.third r e = 0 := by
      simp only [OMA.Ghidelli.Collar.third]
      split_ifs with cond
      · obtain ⟨tr,big⟩ := cond
        let b := (faceSuccessor r e).symm
        have cyc : (faceSuccessor r ^ 2) b.symm = e := by
          simpa only [b,SimpleGraph.Dart.symm_symm,pow_two,Equiv.Perm.mul_apply] using OMA.Ghidelli.Collar.triLap r e tr
        have tr' : faceSize r b.symm = 3 := by
          simp only [b,SimpleGraph.Dart.symm_symm,←faceSize_eq_of_sameCycle r
            (a := e) Equiv.Perm.SameCycle.rfl.apply_right,tr]
        have ne := triangle_tip_outside r hp hr he hf hk a b large (orbit b big) tr' d dm
        exact (ne (by rw [cyc,ev])).elim
      · rfl
    have noSquare : OMA.Ghidelli.Collar.square r e.symm = 0 := by
      unfold OMA.Ghidelli.Collar.square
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
    rw [OMA.Ghidelli.Collar.cost,noTip,noSquare,add_zero,add_zero]
    exact le_rfl
  have off (v : Fin n) (hv : v ∈ Rᶜ) : C v ≤ 210*curvature r v - 5/41 := by
    have cap (e : G.Dart) (ev : e.fst = v) : faceSize r e < 42 := by
      by_contra! big
      exact (Finset.mem_compl.mp hv) (Finset.mem_image.mpr ⟨e,orbit _ big,ev⟩)
    refine le_trans (Finset.sum_le_sum (s := V v) (fun e em => ?_)) (inner_margin r hr hf hp.2.1 hk v cap)
    have ev := (Finset.mem_filter.mp em).2
    have noL := not_le.mpr (cap _ ((rot e).trans ev))
    have noR := not_le.mpr (cap _ ((prev e).trans ev))
    have hthird : OMA.Ghidelli.Collar.third r e ≤ (if faceSize r e = 3 then tipUnits (faceSize r (r.symm e)) (faceSize r (r e)) else 0) := by
      unfold OMA.Ghidelli.Collar.third tipUnits endUnits
      split_ifs <;> norm_num <;> omega
    have hSquare : OMA.Ghidelli.Collar.square r e.symm ≤ (if faceSize r e = 4 ∧ faceSize r (r e) = 4 then 2 else 0) := by
      simp only [OMA.Ghidelli.Collar.square,OMA.Ghidelli.Collar.opposite,SimpleGraph.Dart.symm_symm]
      split_ifs <;> norm_num
      all_goals omega
    have zero : OMA.Ghidelli.Collar.square r e = 0 := by simp [OMA.Ghidelli.Collar.square,noR]
    simp only [OMA.Ghidelli.Collar.cost,OMA.Ghidelli.Collar.leftEnd,OMA.Ghidelli.Collar.rightEnd,zero,noL,noR,and_false,if_false,zero_add,sub_zero,innerCost]
    exact add_le_add hthird hSquare
  have rim := Finset.sum_le_sum on
  have rest := Finset.sum_le_sum off
  have balance := big_ring_balance r hf hp.2.1 hk he a large
  change (∑ v ∈ R, (bigBonus (faceVector r v) : ℚ))/60 + ∑ v ∈ Rᶜ, curvature r v = 1 at balance
  have all : 0 ≤ ∑ v, C v := by
    change 0 ≤ ∑ v, ∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), OMA.Ghidelli.Collar.cost r e
    rw [Finset.sum_fiberwise]
    exact OMA.Ghidelli.Collar.total_cost r
  rw [← Finset.sum_add_sum_compl R C] at all
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul] at rim
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at rest
  have size := largeFace_boundary_card r hf hp.2.1 hk a (by omega)
  change R.card = faceSize r a at size
  rw [size] at rim
  have hc := Finset.card_add_card_compl R
  rw [size,Fintype.card_fin] at hc
  have hc' : ((Rᶜ.card : ℕ) : ℚ) + faceSize r a = n := by exact_mod_cast (by omega : Rᶜ.card + faceSize r a = n)
  linarith only [hc',all,rest,rim,balance]

theorem face_le_98_of_209_le (hp : IsPCC G) (hn : 209 ≤ n)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (a : G.Dart) :
    faceSize r a ≤ 98 := by
  by_contra! h
  have bound := collar_size_inequality r hp hr he hf hk a (by omega)
  have nh : (209 : ℚ) ≤ n := by exact_mod_cast hn
  have mh : (99 : ℚ) ≤ faceSize r a := by exact_mod_cast h
  linarith only [bound,nh,mh]

end OMA.Ghidelli.HeartSeed

-- FaceTransfers
namespace OMA.Ghidelli.FaceTransfers
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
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

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def charge (e : G.Dart) := share (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))

end OMA.Ghidelli.FaceTransfers

-- MediumBudget
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
def baseSpend (l : List ℕ) (K : ℚ) (prev x next : ℕ) : ℚ :=
  if x = 3 then
    (if Medium next then endpoint prev K else 0) +
    (if Medium prev then endpoint next K else 0) +
    (if Bad prev ∧ Bad next then max 0 (special l K) else 0)
  else FaceTransfers.share prev x next

def extra (l : List ℕ) (prev x next : ℕ) : ℚ :=
  if x ≠ 3 then 0
  else if l = [3,6,7] then 1/15
  else if l = [3,3,7] ∨ (prev = 3 ∧ next = 3 ∧ l.all (· ≤ 5)) then 1/85
  else 0

theorem extra_nonneg (l : List ℕ) (prev x next : ℕ) : 0 ≤ extra l prev x next := by
  unfold extra; split_ifs <;> norm_num

def cornerSpend (l : List ℕ) (K : ℚ) (prev x next : ℕ) : ℚ :=
  baseSpend l K prev x next + extra l prev x next

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def spend (d : G.Dart) := cornerSpend (faceVector r d.fst) (curvature r d.fst)
  (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))

end OMA.Ghidelli.MediumFace

-- TenFaces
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

end OMA.Ghidelli

-- CurvatureFloor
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

-- LowCurvatureBelt
namespace OMA.Ghidelli.LowBelt
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
def OnBig (v : Fin n) : Prop := ∃ e : G.Dart, e.fst = v ∧ 42 ≤ faceSize r e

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
private theorem checked : faceRows.all lowCheck = true := by decide +kernel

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
  have c := List.all_eq_true.mp checked t ht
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

private theorem across (d : G.Dart) : faceSize r d.symm = faceSize r (r d) := by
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
      ← across r] using hh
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
  have back := across r d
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
      ((across r e).symm ▸ (eq ▸ hh))
    change OnBig r (p (p (p d.symm))).fst at tip
    rwa [show p (p (p d.symm)) = d.symm from tri_period r _ h'] at tip
  have squares (h : faceSize r d = 4) (h' : faceSize r (r d) = 4) : OnBig r w := by
    have hd' := back.trans h'
    have inc := (Nonagon.corner r hr hd d.symm).2
    have hs := List.mem_of_mem_erase inc
    have eq := (across r d.symm).symm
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

-- CounterexampleTypes
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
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
private theorem checked : faceRows.all deficitCheck = true := by decide +kernel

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
  have cert := List.all_eq_true.mp checked t ht
  unfold deficitCheck at cert
  have ck := List.all_eq_true.mp cert m (List.mem_range.mpr (by omega))
  obtain ⟨row, hrow, hpfx, start, stop⟩ :=
    (of_decide_eq_true ck) ord hm (hK ▸ hk v) (hK ▸ hv)
  exact ⟨row, hrow, m, start, stop, by simpa only [hpfx] using hvec⟩

end OMA.Ghidelli

-- PCCCurvatureFloor
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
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

-- MediumFaceBound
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

private theorem across (e : G.Dart) : side r e = faceSize r (r e) := by
  have h := faceSize_eq_of_sameCycle r (a := e.symm) Equiv.Perm.SameCycle.rfl.apply_right
  simpa only [side,show faceSuccessor r e.symm = r e from congrArg r e.symm_symm] using h

private theorem spent_le (e : G.Dart) : enter r e + leave r e + tip r e + FaceTransfers.charge r e ≤
    baseSpend (faceVector r e.fst) (curvature r e.fst) (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e)) := by
  unfold enter leave tip baseSpend FaceTransfers.charge
  rw [across]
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

noncomputable def unusedSpecial (d : G.Dart) : ℚ :=
  if faceSize r d = 3 ∧ 40 ≤ side r ((faceSuccessor r) d) ∧
      Bad (faceSize r (r.symm d)) ∧ Bad (side r d) then
    max 0 (special (faceVector r d.fst) (curvature r d.fst)) else 0

noncomputable def unusedTip (d : G.Dart) : ℚ :=
  unusedSpecial r d + extra (faceVector r d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))

theorem unusedTip_nonneg (d : G.Dart) : 0 ≤ unusedTip r d := by
  apply add_nonneg _ (extra_nonneg ..)
  unfold unusedSpecial; split <;> simp

private theorem with_unused (d : G.Dart) :
    enter r d + leave r d + tip r d + FaceTransfers.charge r d + unusedTip r d ≤ spend r d := by
  rw [unusedTip,spend,cornerSpend,←add_assoc]
  apply add_le_add_left
  unfold unusedSpecial
  split_ifs with h
  · obtain ⟨tri,big,prev,next⟩ := h
    have no : ¬Medium (side r ((faceSuccessor r) d)) := by unfold Medium; omega
    rw [across r d] at next
    rw [across] at no
    simp only [enter,leave,tip,FaceTransfers.charge,baseSpend,tri,FaceTransfers.share_triangle,
      across,no,false_and,if_false,true_and,prev,next,if_true,add_zero]
    split_ifs <;> simp
  · simpa using spent_le r d

end OMA.Ghidelli.MediumFace

-- CrowdedHeptagons
namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private def sevenCheck (t : FaceRow) : Bool := ([40,41] : List ℕ).all fun m =>
  let l := t.initial ++ [m]
  decide (0 < prefixBase t.initial + (m : ℚ)⁻¹ →
    ∀ a ∈ l.erase m, ∀ b ∈ (l.erase m).erase a,
      (if l = [3,7,m] then 1 else 0) = (if a = 7 then 1 else 0) + (if b = 7 then 1 else 0))

private theorem seven_checked : faceRows.all sevenCheck = true := by decide +kernel

open Classical in
theorem twice_heptagon_edges (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hN : faceSize r a = 40 ∨ faceSize r a = 41) :
    ((boundaryDarts r a).filter fun d => faceVector r d.fst = [3,7,faceSize r a]).card =
    2 * ((boundaryDarts r a).filter fun d => faceSize r d.symm = 7).card := by
  classical
  let p := faceSuccessor r
  let S := boundaryDarts r a
  let N := faceSize r a
  let seven (e : G.Dart) : ℕ := if faceSize r e.symm = 7 then 1 else 0
  have sz (e : G.Dart) (em : e ∈ S) : faceSize r e = N :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm
  have point (e : G.Dart) (em : e ∈ S) :
      (if faceVector r e.fst = [3,7,N] then 1 else 0) = seven (p.symm e) + seven e := by
    obtain ⟨t,ht,m,_,vec,K⟩ := vertex_row r hf e.fst (hp.2.1 _) (hk _)
    have inc := (mem_faceVector_iff r e.fst N).mpr ⟨e,rfl,sz e em⟩
    rw [vec,List.mem_append,List.mem_singleton] at inc
    have short : ∀ u ∈ faceRows, ∀ j ∈ u.initial, j < 40 := by decide
    obtain rfl : N = m := inc.resolve_left (fun h => by
      have := short _ ht _ h
      change N = 40 ∨ N = 41 at hN
      omega)
    have c := List.all_eq_true.mp seven_checked t ht
    unfold sevenCheck at c
    have mem : N ∈ ([40,41] : List ℕ) := by simpa [N] using hN
    obtain ⟨h,h'⟩ := Nonagon.corner r hr hp.2.1 e
    rw [vec,sz e em] at h h'
    have pay := of_decide_eq_true (List.all_eq_true.mp c N mem) (K ▸ hk _) _ h _ h'
    have right : faceSize r (r e) = faceSize r e.symm := by
      simpa only [show faceSuccessor r e.symm = r e from congrArg r e.symm_symm] using
        (faceSize_eq_of_sameCycle r (a := e.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
    rw [←vec,right] at pay
    simpa only [seven,show (p.symm e).symm = r.symm e from SimpleGraph.Dart.symm_symm _] using pay
  have shift : ∑ e ∈ S, seven (p.symm e) = ∑ e ∈ S, seven e := by
    apply Finset.sum_equiv p.symm
    · intro e
      simp only [S,mem_boundaryDarts]
      change p.SameCycle a e ↔ p.SameCycle a (p.symm e)
      refine ⟨fun h => h.symm_apply_right, fun h => ?_⟩
      have hh := h.apply_right
      rwa [p.apply_symm_apply] at hh
    · simp
  have eq := Finset.sum_congr rfl point
  rw [Finset.sum_add_distrib,shift] at eq
  simp only [seven,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at eq
  exact eq.trans (two_mul _).symm

end OMA.Ghidelli

-- HeptagonGaps
namespace OMA.Ghidelli.MediumFace
theorem heptagon_gap {N : ℕ} [NeZero N] (hN : N = 40 ∨ N = 41)
    (A : Finset (ZMod N)) (count : 13 ≤ A.card)
    (sep : ∀ x ∈ A, x+1 ∉ A ∧ x+2 ∉ A) :
    ∃ x ∈ A, x+3 ∉ A ∧ (x+4 ∈ A ∨ x+5 ∈ A) := by
  classical
  let shifted (k : ZMod N) := A.image fun x => x+k
  have shiftcard (k : ZMod N) : (shifted k).card = A.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have apart {i j : ZMod N} (h : j = i+1 ∨ j = i+2) :
      Disjoint (shifted i) (shifted j) := by
    apply Finset.disjoint_left.mpr
    intro w hi hj
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,eq'⟩ := Finset.mem_image.mp hj
    rcases h with h|h
    · have eqx : y+1=x := add_right_cancel (b := i) (by linear_combination eq' - eq - h)
      exact (sep y hy).1 (eqx ▸ hx)
    · have eqx : y+2=x := add_right_cancel (b := i) (by linear_combination eq' - eq - h)
      exact (sep y hy).2 (eqx ▸ hx)
  let U := (shifted 0 ∪ shifted 1) ∪ shifted 2
  have first : Disjoint (shifted 0) (shifted 1) := apart (Or.inl (by simp))
  have last : Disjoint (shifted 0 ∪ shifted 1) (shifted 2) :=
    Finset.disjoint_union_left.mpr ⟨apart (Or.inr (by simp)),apart (Or.inl (by norm_num))⟩
  have used : U.card = 3 * A.card := by
    simp only [U,Finset.card_union_of_disjoint last,Finset.card_union_of_disjoint first,shiftcard]
    omega
  have spare : Uᶜ.card ≤ 2 := by
    rw [Finset.card_compl,ZMod.card,used]
    omega
  have escape : ∃ x ∈ A, x+3 ∉ A := by
    by_contra! closed
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have run (i : ℕ) : x + (i : ZMod N)*3 ∈ A := by
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        simpa [Nat.cast_succ,add_mul,add_assoc] using closed _ ih
    obtain ⟨k,hk⟩ : ∃ k : ℕ, (k : ZMod N)*3 = 1 := by
      rcases hN with rfl|rfl
      · exact ⟨27,by decide⟩
      · exact ⟨14,by decide⟩
    exact (sep x hx).1 (hk ▸ run k)
  obtain ⟨x,hx,h3⟩ := escape
  refine ⟨x,hx,h3,?_⟩
  by_contra! none
  have holes (j : ℕ) (hj : j = 3 ∨ j = 4 ∨ j = 5) : x+(j : ZMod N) ∈ Uᶜ := by
    apply Finset.mem_compl.mpr
    intro h
    change _ ∈ (shifted 0 ∪ shifted 1) ∪ shifted 2 at h
    have exclude (u : ZMod N) (hu : u ∈ A) (k : ℕ) (hk : k = 0 ∨ k = 1 ∨ k = 2)
        (eq : u + (k : ZMod N) = x+(j : ZMod N)) : False := by
      have eq' : u = x + ((j-k : ℕ) : ZMod N) := by
        have le : k ≤ j := by omega
        rw [Nat.cast_sub le]
        linear_combination eq
      rw [eq'] at hu
      rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;>
        norm_num at hu
      all_goals first | exact h3 hu | exact none.1 hu | exact none.2 hu | exact (sep x hx).1 hu | exact (sep x hx).2 hu
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
        exact exclude u hu 0 (by decide) (by simpa using eq)
      · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
        exact exclude u hu 1 (by decide) (by simpa using eq)
    · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
      exact exclude u hu 2 (by decide) (by simpa using eq)
  let B : Finset (ZMod N) := {3,4,5}
  have length : B.card = 3 := by rcases hN with rfl|rfl <;> decide
  have sub : B.image (fun j => x+j) ⊆ Uᶜ := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact holes 3 (by decide)
    · exact holes 4 (by decide)
    · exact holes 5 (by decide)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),length] at bound
  omega

end OMA.Ghidelli.MediumFace

-- HeptagonTriangle
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hk : ∀ v, 0 < curvature r v)
include hf hd hk in
private theorem endpoint_row (d : G.Dart) (hN : faceSize r d = 40 ∨ faceSize r d = 41)
    (seven : 7 ∈ faceVector r d.fst) : faceVector r d.fst = [3,7,faceSize r d] := by
  obtain ⟨t,ht,m,_,vec,K⟩ := vertex_row r hf d.fst (hd _) (hk _)
  have occ := (mem_faceVector_iff r d.fst _).mpr ⟨d,rfl,rfl⟩
  rw [vec,List.mem_append,List.mem_singleton] at occ
  have small : ∀ t ∈ faceRows, ∀ j ∈ t.initial, j < 40 := by decide
  obtain rfl : faceSize r d = m := occ.resolve_left (fun h => by have := small _ ht _ h; omega)
  have finiteCheck : ∀ t ∈ faceRows, ∀ q ∈ ([40,41] : List ℕ),
      7 ∈ t.initial ++ [q] → 0 < prefixBase t.initial + (q : ℚ)⁻¹ →
      t.initial = [3,7] := by decide +kernel
  have pre := finiteCheck _ ht _ (by simpa using hN) (vec ▸ seven) (K ▸ hk _)
  rw [vec,pre]
  rfl

include hr hf in
private theorem degree_three (d : G.Dart) {m : ℕ} (row : faceVector r d.fst = [3,7,m]) :
    r (r d) = r.symm d := by
  classical
  let S := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have cy := Nonagon.orbit_cycle r d S (fun e => by simp [S,hr,eq_comm])
  have ret := cy.pow_card_apply (by simp [S] : d ∈ S)
  have len := (faceVector_spec r d.fst hf).2.2.1
  rw [row] at len
  change 3 = Nat.card (G.neighborSet d.fst) at len
  have card : S.card = 3 := by
    simpa only [S,G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,
      ←Nat.card_eq_fintype_card] using len.symm
  rw [card] at ret
  exact r.eq_symm_apply.mpr ret

include hr hf hd hk in
private theorem seven_tip (d : G.Dart) (tri : faceSize r d = 3)
    (left : faceSize r (r.symm d) = 7) (right : faceSize r (r d) = 7) :
    faceVector r d.fst = [3,7,7] ∧ curvature r d.fst = 5/42 := by
  obtain ⟨t,ht,m,_,vec,K⟩ := vertex_row r hf d.fst (hd _) (hk _)
  obtain ⟨l,b⟩ := Nonagon.corner r hr hd d
  rw [vec,tri,left] at l
  rw [vec,tri,left,right] at b
  have short : ∀ t ∈ faceRows, 7 ∉ (t.initial.erase 3).erase 7 := by decide
  have m7 : m = 7 := by
    by_contra h
    by_cases h3 : 3 ∈ t.initial
    · rw [List.erase_append_left _ h3] at l b
      have hit : 7 ∈ t.initial.erase 3 := (List.mem_append.mp l).resolve_right (by simpa [eq_comm] using h)
      rw [List.erase_append_left _ hit] at b
      exact (short _ ht) ((List.mem_append.mp b).resolve_right (by simpa [eq_comm] using h))
    · rw [List.erase_append_right _ h3] at l b
      have one : 7 ∈ t.initial :=
        (List.mem_append.mp l).resolve_right (fun hh => h (by simpa [eq_comm] using List.mem_of_mem_erase hh))
      rw [List.erase_append_left _ one] at b
      have hh := (List.mem_append.mp b).resolve_right (fun hh => h (by simpa [eq_comm] using List.mem_of_mem_erase hh))
      exact short _ ht (by simpa [List.erase_of_not_mem h3] using hh)
  subst m
  have check : ∀ t ∈ faceRows,
      7 ∈ (((t.initial ++ [7]).erase 3).erase 7) →
      3 ∈ t.initial ++ [7] → 0 < prefixBase t.initial + (7:ℚ)⁻¹ →
      t.initial = [3,7] := by decide +kernel
  have inc := (mem_faceVector_iff r d.fst 3).mpr ⟨d,rfl,tri⟩
  have pre := check _ ht b (vec ▸ inc) (K ▸ hk _)
  rw [vec,K,pre]
  norm_num [prefixBase]

include hr hf hd hk in
theorem heptagon_pair_tip (d : G.Dart) (hN : faceSize r d = 40 ∨ faceSize r d = 41)
    (left : faceSize r (r.symm d) = 7)
    (right : faceSize r (r ((faceSuccessor r) d)) = 7) :
    faceSize r d.symm = 3 ∧
    let tip := (faceSuccessor r) ((faceSuccessor r) d.symm)
    faceVector r tip.fst = [3,7,7] ∧ curvature r tip.fst = 5/42 := by
  classical
  let p := faceSuccessor r
  have sz (e : G.Dart) : faceSize r (p e) = faceSize r e :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have across (e : G.Dart) : faceSize r (r e) = faceSize r e.symm := by
    simpa only [show p e.symm = r e from congrArg r e.symm_symm] using sz e.symm
  have rot (e : G.Dart) : (r e).fst = e.fst :=
    ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have row := endpoint_row r hf hd hk d hN ((mem_faceVector_iff r _ _).mpr
    ⟨r.symm d,((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm,left⟩)
  have row' := endpoint_row r hf hd hk (p d) (by rwa [sz]) ((mem_faceVector_iff r _ _).mpr
    ⟨r (p d),rot _,right⟩)
  have corner := (Nonagon.corner r hr hd d).2
  rw [row,left,across] at corner
  have tri : faceSize r d.symm = 3 := by
    rcases hN with h|h <;> rw [h] at corner <;> simpa using corner
  refine ⟨tri,?_⟩
  have close : p (p (p d.symm)) = d.symm := by
    have h := (Nonagon.orbit_cycle p d.symm _ (fun _ => mem_boundaryDarts r)).pow_card_apply
      ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
    rw [card_boundaryDarts,tri] at h
    exact h
  apply seven_tip r hr hf hd hk
  · rw [sz,sz,tri]
  · change faceSize r (r.symm (p (p d.symm))) = 7
    rw [show r.symm (p (p d.symm)) = (p d.symm).symm from r.symm_apply_apply _,
      ←across,show p d.symm = r d from congrArg r d.symm_symm,degree_three r hr hf d row,left]
  · rw [across]
    have eq : (p (p d.symm)).symm = r.symm d.symm := r.eq_symm_apply.mpr close
    rw [eq,←degree_three r hr hf d.symm (by simpa only [show (p d).fst = d.symm.fst from rot _] using row')]
    exact right

private theorem across_size_aux (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
  have eq := (faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
  simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using eq

open Classical in
include hr hf hd hk in
theorem crowded_local_gap_or_tip (hp : IsPCC G) (a : G.Dart)
    (hN : faceSize r a = 40 ∨ faceSize r a = 41)
    (crowd : 26 ≤ ((boundaryDarts r a).filter fun e =>
      faceVector r e.fst = [3,7,faceSize r a]).card) :
    (∃ d ∈ boundaryDarts r a, faceSize r d.symm = 7 ∧
      faceSize r ((faceSuccessor r) ((faceSuccessor r) d)).symm = 7 ∧
      ∃ v, faceVector r v = [3,7,7] ∧ curvature r v = 5/42) ∨
    ∃ d ∈ boundaryDarts r a, ∃ j : ℕ, (j = 4 ∨ j = 5) ∧ faceSize r d.symm = 7 ∧
      faceSize r (((faceSuccessor r)^j) d).symm = 7 ∧
      ∀ i : ℕ, 0 < i → i < j → faceSize r (((faceSuccessor r)^i) d).symm ≠ 7 := by
  classical
  let N := faceSize r a
  let _ : NeZero N := ⟨by change faceSize r a ≠ 0; omega⟩
  let p := faceSuccessor r
  let S := boundaryDarts r a
  let f (x : ZMod N) := (p^x.val) a
  let A := Finset.univ.filter fun x : ZMod N => faceSize r (f x).symm = 7
  have am : a ∈ S := (mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl
  have cy := Nonagon.orbit_cycle p a S (fun _ => mem_boundaryDarts r)
  have modEq (i j : ℕ) : (p^i) a = (p^j) a ↔ i ≡ j [MOD N] := by
    simpa only [S,card_boundaryDarts,N] using cy.pow_apply_eq_pow_apply am (m := i) (n := j)
  have powadd (x : ZMod N) (j : ℕ) : (p^j) (f x) = f (x+j) := by
    change (p^j) ((p^x.val) a) = _
    rw [←Equiv.Perm.mul_apply,←pow_add]
    apply (modEq _ _).mpr
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [add_comm]
  have fm (x : ZMod N) : f x ∈ S := cy.1.mapsTo.iterate x.val am
  have mem (x : ZMod N) : x ∈ A ↔ faceSize r (f x).symm = 7 := by simp [A]
  have imageEq : A.image f = S.filter (fun d => faceSize r d.symm = 7) := by
    ext d
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨fm _,(mem _).mp hx⟩
    · intro h
      obtain ⟨dm,mark⟩ := Finset.mem_filter.mp h
      obtain ⟨j,hj,eq⟩ := cy.exists_pow_eq am dm
      have bound : j < N := by simpa only [S,card_boundaryDarts] using hj
      have hit : f (j : ZMod N) = d := by simpa [f,ZMod.val_natCast,Nat.mod_eq_of_lt bound] using eq
      exact Finset.mem_image.mpr ⟨j,(mem _).mpr (hit ▸ mark),hit⟩
  rw [twice_heptagon_edges r hp hr hf hk a hN] at crowd
  have lower : 13 ≤ A.card := by
    have card := Finset.card_image_le (s := A) (f := f)
    rw [imageEq] at card
    change 26 ≤ 2 * (S.filter _).card at crowd
    omega
  have shape (x : ZMod N) : faceSize r (f x) = 40 ∨ faceSize r (f x) = 41 := by
    rw [←faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp (fm x))]
    exact hN
  have add1 (x : ZMod N) : f (x+1) = p (f x) := by simpa using (powadd x 1).symm
  have apart1 (x : ZMod N) (hx : x ∈ A) : x+1 ∉ A := by
    let e := p (f x)
    have prev : faceSize r (r.symm e) = 7 := by
      simpa only [e,show r.symm (p (f x)) = (f x).symm from r.symm_apply_apply _] using (mem x).mp hx
    have cap := shape (x+1)
    rw [add1] at cap
    have row := endpoint_row r hf hd hk e cap ((mem_faceVector_iff r _ _).mpr
      ⟨r.symm e,((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm,prev⟩)
    have ne := (Nonagon.corner r hr hd e).2
    rw [row,prev] at ne
    intro clash
    have h := (mem _).mp clash
    rw [add1] at h
    have eq : faceSize r (r e) = 7 := by
      exact (across_size_aux r e).trans h
    rw [eq] at ne
    rcases cap with cap|cap <;> rw [cap] at ne <;> simp at ne
  by_cases close : ∃ x ∈ A, x+2 ∈ A
  · obtain ⟨x,hx,hx2⟩ := close
    let d := p (f x)
    have prev : faceSize r (r.symm d) = 7 := by
      change faceSize r (r.symm (r (f x).symm)) = 7
      rw [r.symm_apply_apply]; exact (mem _).mp hx
    have after : faceSize r (r (p d)) = 7 := by
      rw [across_size_aux]
      have eq : f (x+2) = p d := (powadd x 2).symm
      simpa only [eq] using (mem _).mp hx2
    have cap := shape (x+1)
    rw [add1] at cap
    have eq : f (x+2) = p d := (powadd x 2).symm
    exact Or.inl ⟨f x,fm _,(mem _).mp hx,by simpa only [eq] using (mem _).mp hx2,
      _,(heptagon_pair_tip r hr hf hd hk d cap prev after).2⟩
  right
  push Not at close
  obtain ⟨x,hx,h3,h45⟩ := heptagon_gap hN A lower (fun x hx => ⟨apart1 x hx,close x hx⟩)
  have gap : ∃ j : ℕ, (j = 4 ∨ j = 5) ∧ x+(j : ZMod N) ∈ A ∧
      ∀ i : ℕ, 0 < i → i < j → x+(i : ZMod N) ∉ A := by
    rcases h45 with h4|h5
    · refine ⟨4,Or.inl rfl,by simpa using h4,?_⟩
      intro i lo hi
      interval_cases i <;> norm_num at * <;> first | exact apart1 x hx | exact close x hx | exact h3
    · have h4 : x+4 ∉ A := fun h => apart1 (x+4) h (by convert h5 using 1; ring)
      refine ⟨5,Or.inr rfl,by simpa using h5,?_⟩
      intro i lo hi
      interval_cases i <;> norm_num at * <;> first | exact apart1 x hx | exact close x hx | exact h3 | exact h4
  obtain ⟨j,hj,hm,holes⟩ := gap
  exact ⟨_,fm x,j,hj,(mem _).mp hx,by rw [powadd]; exact (mem _).mp hm,
    fun i lo hi => by rw [powadd]; exact (mem _).not.mp (holes _ lo hi)⟩

end OMA.Ghidelli.MediumFace

-- HeptagonCharge
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private theorem count_distance_two {D : Type} [DecidableEq D] (p : Equiv.Perm D)
    (S A : Finset D) (sub : A ⊆ S) (closed : ∀ d ∈ S, p d ∈ S)
    (sep : ∀ d ∈ A, p d ∉ A) :
    3 * A.card ≤ S.card + (A.filter fun d => p (p d) ∈ A).card := by
  let B := A.image p
  let C := B.image p
  let hits := A.filter fun d => p (p d) ∈ A
  have apart : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro d h h'
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h'
    exact sep e he h
  have apart' : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    rintro d h h'
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h'
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    exact Finset.disjoint_left.mp apart (p.injective eq ▸ ha) he
  have meet : (A ∪ B) ∩ C = hits.image (fun d => p (p d)) := by
    ext d
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp h
      have ha := (Finset.mem_union.mp h1).resolve_right (fun hb => Finset.disjoint_left.mp apart' hb h2)
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨hm,ha⟩,rfl⟩
    · intro h
      obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h2,Finset.mem_image.mpr
        ⟨_,Finset.mem_image.mpr ⟨_,h1,rfl⟩,rfl⟩⟩
  have bsub : B ⊆ S := Finset.image_subset_iff.mpr (fun d h => closed _ (sub h))
  have csub : C ⊆ S := Finset.image_subset_iff.mpr (fun d h => closed _ (bsub h))
  have bound := Finset.card_le_card (Finset.union_subset (Finset.union_subset sub bsub) csub)
  have count := Finset.card_union_add_card_inter (A ∪ B) C
  rw [meet,Finset.card_image_of_injective hits (f := fun d => p (p d)) (p.injective.comp p.injective),
    Finset.card_union_of_disjoint apart] at count
  have bc : B.card = A.card := Finset.card_image_of_injective _ p.injective
  have cc : C.card = B.card := Finset.card_image_of_injective _ p.injective
  change 3*A.card ≤ S.card + hits.card
  omega

def gapTip (d : G.Dart) : G.Dart :=
  let p := faceSuccessor r
  p (p (p d).symm)

private theorem tip_injective (d e : G.Dart)
    (hd : faceSize r d = 3) (he : faceSize r e = 3)
    (row : faceVector r d.fst = [3,7,7]) (h : d.fst = e.fst) : d = e := by
  classical
  let S := (Finset.univ.filter fun a : G.Dart => a.fst = d.fst).filter fun a => 3 = faceSize r a
  have c : S.card = 1 := by
    have eq : (faceVector r d.fst).count 3 = S.card := by
      rw [←Multiset.coe_count,faceVector,Multiset.sort_eq,Multiset.count_map]; rfl
    rw [←eq,row]; decide
  exact Finset.card_le_one.mp c.le _ (by simp [S,hd]) _ (by simp [S,he,h])

theorem lower_corner (hf : ∀ d, 3 ≤ faceSize r d)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
    (d : G.Dart) (hN : faceSize r d = 40 ∨ faceSize r d = 41) :
    (faceSize r d : ℚ)⁻¹ - (if faceVector r d.fst = [3,7,faceSize r d] then 1/42 else 0)
      ≤ curvature r d.fst := by
  have table : ∀ t ∈ faceRows, ∀ m ∈ ([40,41] : List ℕ), 0 < prefixBase t.initial + (m:ℚ)⁻¹ →
      -(if t.initial ++ [m] = [3,7,m] then (1:ℚ)/42 else 0) ≤ prefixBase t.initial := by decide +kernel
  obtain ⟨t,ht,m,_,vec,k⟩ := vertex_row r hf d.fst (hd _) (hk _)
  have inc := (mem_faceVector_iff r d.fst _).mpr ⟨d,rfl,rfl⟩
  rw [vec,List.mem_append,List.mem_singleton] at inc
  have small : ∀ t ∈ faceRows, ∀ x ∈ t.initial, x < 40 := by decide
  obtain rfl : faceSize r d = m := inc.resolve_left (fun h => by have := small _ ht _ h; omega)
  have pay := table t ht _ (by simpa using hN) (k ▸ hk _)
  rw [vec,k]
  linarith only [pay]

open Classical in
theorem patch_charge_eq (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hN : faceSize r a = 40 ∨ faceSize r a = 41) :
    let p := faceSuccessor r
    let S := boundaryDarts r a
    let A := S.filter fun e => faceSize r e.symm = 7
    let H := A.filter fun d => p (p d) ∈ A
    let U := S.image (fun e => e.fst) ∪ H.image (fun e => (gapTip r e).fst)
    (∑ v ∈ U, (curvature r v - 2/209)) =
      (∑ d ∈ S, (curvature r d.fst - 2/209)) + H.card * (5/42-2/209 : ℚ) := by
  classical
  intro p S A H U
  let N := faceSize r a
  let root (d : G.Dart) := d.fst
  let apex (d : G.Dart) := (gapTip r d).fst
  let cost (v : Fin n) := curvature r v - 2/209
  have sz (d : G.Dart) (h : d ∈ S) : faceSize r d = N :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp h)).symm
  have move (d : G.Dart) (h : d ∈ S) : p d ∈ S :=
    (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp h).apply_right
  have shape {d : G.Dart} (h : d ∈ S) : faceSize r d = 40 ∨ faceSize r d = 41 := by rw [sz _ h]; exact hN
  have across (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
    simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
      (faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
  have prop (d : G.Dart) (h : d ∈ H) : faceSize r (gapTip r d) = 3 ∧
      faceVector r (apex d) = [3,7,7] ∧ curvature r (apex d) = 5/42 := by
    obtain ⟨hm,hm'⟩ := Finset.mem_filter.mp h
    obtain ⟨dm,d7⟩ := Finset.mem_filter.mp hm
    have prev : faceSize r (r.symm (p d)) = 7 := by rwa [show r.symm (p d) = d.symm from r.symm_apply_apply _]
    have next : faceSize r (r (p (p d))) = 7 := (across _).trans (Finset.mem_filter.mp hm').2
    have hh := heptagon_pair_tip r hr hf hp.2.1 hk (p d) (shape (move _ dm)) prev next
    have eq (e : G.Dart) : faceSize r (p e) = faceSize r e :=
      (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
    exact ⟨(eq _).trans ((eq _).trans hh.1),hh.2⟩
  have rootInj : Set.InjOn root S := fun x hx y hy eq =>
    congrArg Subtype.val (largeDart_injective r hf hp.2.1 hk
      (a₁ := ⟨x,by have := shape hx; omega⟩) (a₂ := ⟨y,by have := shape hy; omega⟩) eq)
  have apexInj : Set.InjOn apex H := by
    intro x hx y hy eq
    have hh := tip_injective r _ _ (prop _ hx).1 (prop _ hy).1 (prop _ hx).2.1 eq
    exact p.injective (SimpleGraph.Dart.symm_involutive.injective (p.injective (p.injective hh)))
  have dis : Disjoint (S.image root) (H.image apex) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨e,em,eq⟩ := Finset.mem_image.mp hv'
    have inc := (mem_faceVector_iff r (apex e) N).mpr ⟨d,eq.symm,sz _ dm⟩
    rw [(prop _ em).2.1] at inc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    change N = 40 ∨ N = 41 at hN
    omega
  have tipSum : (∑ e ∈ H, cost (apex e)) = H.card * (5/42-2/209 : ℚ) := by
    calc
      _ = ∑ _ ∈ H, (5/42-2/209 : ℚ) := Finset.sum_congr rfl (fun e he => by dsimp only [cost]; rw [(prop _ he).2.2])
      _ = _ := by simp [nsmul_eq_mul,mul_sub]
  change (∑ v ∈ S.image root ∪ H.image apex, cost v) = _
  rw [Finset.sum_union dis,Finset.sum_image rootInj,Finset.sum_image apexInj,tipSum]

end OMA.Ghidelli.MediumFace

-- CriticalHeptagons
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def gapCredit (e : G.Dart) : ℚ :=
  if 40 ≤ faceSize r e then unusedTip r (gapTip r e) else 0

end OMA.Ghidelli.MediumFace

-- CriticalCorners
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
def ThinCorner (N : ℕ) (l : List ℕ) := l = [3,6,N] ∨ l = [3,7,N] ∨ l = [3,3,3,N]

end OMA.Ghidelli.MediumFace

-- FanCorners
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
private def test (l : List ℕ) (k back2 back x next next2 : ℕ) : Bool :=
  (decide (
  (((x = 40 ∨ x = 41) ∧ (l = [3,6,x] ∨ l = [3,7,x] ∨ l = [3,3,3,x])) →
    ((k = 3 ∧ ((back = 3 ∧ (next = 6 ∨ next = 7)) ∨ (next = 3 ∧ (back = 6 ∨ back = 7)))) ∨
      (k = 4 ∧ back = 3 ∧ next = 3 ∧ next2 = 3))))) &&
  (decide (x = 3 → back = 3 → next = 3 → extra l back x next < 1/85 → 6 ≤ back2) &&
  (decide (x = 3 → back = 3 → back2 = 7 → 6 ≤ next → 1/85 ≤ extra l back2 back x) &&
  decide (x = 3 → ((back = 6 ∧ next = 7) ∨ (back = 7 ∧ next = 6)) → 1/85 ≤ extra l back x next)))

private def rowTest (t : FaceRow) := (List.range 106).all fun m =>
  let l := t.initial ++ [m]
  if (∀ x ∈ t.initial, x ≤ m) ∧ 3 ≤ m ∧ 0 < prefixBase t.initial + (m:ℚ)⁻¹ then
    l.permutations'.all fun w => test l w.length w[w.length-2]! w[w.length-1]! w[0]! w[1]! w[2]!
  else true

set_option maxHeartbeats 16000000 in
private theorem checked : faceRows.all rowTest = true := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
structure FanRules (d : G.Dart) : Prop where
  ring : (faceSize r d = 40 ∨ faceSize r d = 41) → ThinCorner (faceSize r d) (faceVector r d.fst) →
    ((r (r d) = r.symm d ∧
       ((faceSize r (r.symm d) = 3 ∧ (faceSize r (r d) = 6 ∨ faceSize r (r d) = 7)) ∨
        (faceSize r (r d) = 3 ∧ (faceSize r (r.symm d) = 6 ∨ faceSize r (r.symm d) = 7)))) ∨
     (r (r (r d)) = r.symm d ∧ faceSize r (r.symm d) = 3 ∧
       faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3))
  middle : faceSize r d = 3 → faceSize r (r.symm d) = 3 → faceSize r (r d) = 3 →
    extra (faceVector r d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d)) < 1/85 →
    6 ≤ faceSize r (r.symm (r.symm d))
  neighbor : faceSize r d = 3 → faceSize r (r.symm d) = 3 → faceSize r (r.symm (r.symm d)) = 7 →
    6 ≤ faceSize r (r d) → 1/85 ≤ extra (faceVector r d.fst) (faceSize r (r.symm (r.symm d))) (faceSize r (r.symm d)) (faceSize r d)
  mixed : faceSize r d = 3 →
    ((faceSize r (r.symm d) = 6 ∧ faceSize r (r d) = 7) ∨
     (faceSize r (r.symm d) = 7 ∧ faceSize r (r d) = 6)) →
    1/85 ≤ extra (faceVector r d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))

theorem fan_rules (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (cap : ∀ d, faceSize r d ≤ 105) (d : G.Dart) : FanRules r d := by
  classical
  let s := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have cy := Nonagon.orbit_cycle r d s (fun e => by simp [s,hr,eq_comm])
  have dm : d ∈ s := by simp [s]
  have size : s.card = Nat.card (G.neighborSet d.fst) := by
    simp [s,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have lo : 3 ≤ s.card := size ▸ hd _
  have support : d ∈ r.support := by
    apply Equiv.Perm.mem_support.mpr
    intro fixed
    have dvd := (cy.pow_apply_eq dm (n := 1)).mp (by simpa using fixed)
    have := Nat.le_of_dvd (by decide : 0 < 1) dvd
    omega
  let w := (r.toList d).map (faceSize r)
  have eqs : (r.toList d).toFinset = s := by ext e; simp [s,Equiv.Perm.mem_toList_iff,support,hr,eq_comm]
  have eqm : (↑(r.toList d) : Multiset G.Dart) = s.val := by
    rw [←eqs,List.toFinset_val,List.dedup_eq_self.mpr (r.nodup_toList d)]
  have perm : w.Perm (faceVector r d.fst) := by
    apply Multiset.coe_eq_coe.mp
    change ((r.toList d).map (faceSize r) : Multiset ℕ) =
      (((s.val.map (faceSize r)).sort (· ≤ ·)) : Multiset ℕ)
    rw [Multiset.sort_eq,←Multiset.map_coe,eqm]
  have len := perm.length_eq.trans (faceVector_spec r d.fst hf).2.2.1
  rw [←size] at len
  have ret := cy.pow_card_apply dm
  rw [←len] at ret
  have sel (i : ℕ) (hi : i < w.length) : w[i]! = faceSize r ((r^i) d) := by
    rw [getElem!_pos w i hi]
    simp only [w,List.getElem_map,Equiv.Perm.getElem_toList]
  have prev : (r^(w.length-1)) d = r.symm d := by
    apply r.eq_symm_apply.mpr
    rw [←Equiv.Perm.mul_apply,←pow_succ',Nat.sub_add_cancel (by omega)]
    exact ret
  have prev2 : (r^(w.length-2)) d = r.symm (r.symm d) := by
    apply r.eq_symm_apply.mpr
    rw [←Equiv.Perm.mul_apply,←pow_succ',show w.length-2+1 = w.length-1 by omega,prev]
  obtain ⟨t,ht,m,hm,vec,K⟩ := vertex_row r hf d.fst (hd _) (hk _)
  have sorted := (faceVector_spec r d.fst hf).1
  rw [vec,List.pairwise_append] at sorted
  obtain ⟨e,_,me⟩ := (mem_faceVector_iff r d.fst m).mp (by simp [vec])
  have mcap := cap e
  have c := List.all_eq_true.mp checked _ ht
  unfold rowTest at c
  have bound := List.all_eq_true.mp c m (List.mem_range.mpr (by omega))
  rw [if_pos ⟨fun x h => sorted.2.2 x h m (by simp),hm,K ▸ hk _⟩] at bound
  have checkedW := List.all_eq_true.mp bound w (List.mem_permutations'.mpr (vec ▸ perm))
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at checkedW
  have h := checkedW
  rw [←vec,sel (w.length-2) (by omega),sel (w.length-1) (by omega),sel 0 (by omega),sel 1 (by omega),sel 2 (by omega),
    prev2,prev,pow_zero,pow_one,Equiv.Perm.one_apply] at h
  change (_ → (_ ∨ _)) ∧ _ at h
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩
  intro hn thin
  rcases h.1 ⟨hn,thin⟩ with ⟨k,alt⟩|⟨k,alt⟩
  · rw [k] at ret
    exact Or.inl ⟨r.eq_symm_apply.mpr ret,alt⟩
  · rw [k] at ret
    exact Or.inr ⟨r.eq_symm_apply.mpr ret,alt⟩

end OMA.Ghidelli.MediumFace

-- ElevenFinalLong
namespace OMA.Ghidelli.MediumFace.ElevenFinalLong
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev P := faceSuccessor r

private noncomputable abbrev L (e : G.Dart) := faceSize r e.symm

private abbrev tip (e : G.Dart) := P r (P r e.symm)

private theorem same (e : G.Dart) : faceSize r (P r e) = faceSize r e :=
  (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem across (e : G.Dart) : faceSize r (r e) = L r e := by
  simpa only [show P r e.symm = r e from congrArg r e.symm_symm] using same r e.symm

private theorem lap (e : G.Dart) (h : faceSize r e = 3) : P r (P r (P r e)) = e := by
  classical
  have ret := (Nonagon.orbit_cycle (P r) e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,h] at ret
  exact ret

private def Step (e : G.Dart) : Prop :=
  let v := P r e
  (r (r v) = r.symm v ∧ ((L r e = 3 ∧ (L r v = 6 ∨ L r v = 7)) ∨
    (L r v = 3 ∧ (L r e = 6 ∨ L r e = 7)))) ∨
  (r (r (r v)) = r.symm v ∧ L r e = 3 ∧ L r v = 3 ∧ faceSize r (r (r v)) = 3)

private def Weak (e : G.Dart) : Prop :=
  let t := tip r e
  extra (faceVector r t.fst) (faceSize r (r.symm t)) (faceSize r t) (faceSize r (r t)) < 1/85

private theorem sides (e : G.Dart) (tri : L r e = 3) :
    faceSize r (tip r e) = 3 ∧
    faceSize r (r.symm (tip r e)) = faceSize r (r (r e)) ∧
    faceSize r (r (tip r e)) = faceSize r (r.symm e.symm) := by
  have close := lap r e.symm tri
  have right : (tip r e).symm = r.symm e.symm := r.eq_symm_apply.mpr close
  refine ⟨(same r _).trans ((same r _).trans tri),?_,(across r _).trans (congrArg (faceSize r) right)⟩
  rw [show r.symm (tip r e) = (r e).symm by
    change r.symm (r (P r e.symm).symm) = _
    rw [r.symm_apply_apply,show P r e.symm = r e from congrArg r e.symm_symm]]
  exact (across r _).symm

private theorem forbid_mixed (e : G.Dart) (a : Step r e) (b : Step r (P r e))
    (rules : FanRules r (tip r (P r e))) (weak : Weak r (P r e))
    (mixed : (L r e = 6 ∧ L r (P r (P r e)) = 7) ∨
      (L r e = 7 ∧ L r (P r (P r e)) = 6)) : False := by
  let d := P r e
  let t := tip r d
  have h0 : L r e ≠ 3 := by rcases mixed with h|h <;> omega
  have h2 : L r (P r d) ≠ 3 := by
    change L r (P r (P r e)) ≠ 3; rcases mixed with h|h <;> omega
  rcases a with ⟨deg,angles⟩|⟨_,bad,_⟩
  · rcases b with ⟨deg',_⟩|⟨_,_,bad,_⟩
    · have tri : L r d = 3 := (angles.resolve_left (fun h => h0 h.1)).1
      obtain ⟨sz,l,h⟩ := sides r d tri
      have p2 : r (r (P r d)) = d.symm := deg'.trans (r.symm_apply_apply _)
      have back : r.symm d.symm = r (P r d) := by rw [←p2,r.symm_apply_apply]
      change r (r d) = r.symm d at deg
      rw [deg,show r.symm d = e.symm from r.symm_apply_apply _] at l
      rw [back,across r (P r d)] at h
      apply weak.not_ge (rules.mixed sz ?_)
      change (faceSize r (r.symm (tip r d)) = 6 ∧ faceSize r (r (tip r d)) = 7) ∨
        (faceSize r (r.symm (tip r d)) = 7 ∧ faceSize r (r (tip r d)) = 6)
      rw [l,h]
      exact mixed
    · exact h2 bad
  · exact h0 bad

private theorem forbid_run (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (rules : ∀ d, FanRules r d) (e : G.Dart) (step0 : Step r e)
    (step1 : Step r (P r e)) (step2 : Step r (P r (P r e)))
    (h0 : L r e = 7) (h1 : L r (P r e) = 3) (h2 : L r (P r (P r e)) = 3)
    (h3 : L r (P r (P r (P r e))) = 3)
    (w1 : Weak r (P r e)) (w2 : Weak r (P r (P r e))) : False := by
  let a := P r e
  let b := P r a
  let c := P r b
  let t := tip r b
  let u := r.symm t
  let q := P r (P r u)
  have single : r (r a) = r.symm a := by
    rcases step0 with ⟨h,_⟩|⟨_,h,_⟩
    · exact h
    · omega
  have double {x : G.Dart} (s : Step r x) (l : L r x = 3) (h : L r (P r x) = 3) :
      r (r (r (P r x))) = r.symm (P r x) ∧ faceSize r (r (r (P r x))) = 3 := by
    rcases s with ⟨_,(⟨_,z⟩|⟨_,z⟩)⟩|⟨ret,_,_,v⟩
    · rcases z with z|z <;> omega
    · rcases z with z|z <;> omega
    · exact ⟨ret,v⟩
  obtain ⟨pb,sb⟩ := double step1 h1 h2
  obtain ⟨pc,sc⟩ := double step2 h2 h3
  change r (r (r b)) = r.symm b at pb
  change r (r (r c)) = r.symm c at pc
  obtain ⟨triT,backT,frontT⟩ := sides r b h2
  have u3 : faceSize r u = 3 := backT.trans sb
  have right : r.symm b.symm = r (r c) := by
    have eq := pc.trans (r.symm_apply_apply b.symm)
    rw [←eq,r.symm_apply_apply]
  have t3 : faceSize r (r t) = 3 := frontT.trans ((congrArg (faceSize r) right).trans sc)
  have large := (rules t).middle triT u3 t3 w2
  have pu : P r u = r (r b) := by
    have back : u = (P r b.symm).symm := r.symm_apply_apply _
    rw [back,show P r b.symm = r b from congrArg r b.symm_symm]
    exact congrArg r (r b).symm_symm
  have qq : P r (r.symm q) = a.symm := by
    have back : r.symm q = (P r u).symm := r.symm_apply_apply _
    rw [back,pu,show P r (r (r b)).symm = r (r (r b)) from congrArg r (r (r b)).symm_symm,pb]
    exact r.symm_apply_apply _
  have qprev : r.symm q = tip r a := (P r).injective (qq.trans (lap r a.symm h1).symm)
  have qq3 := (same r _).trans ((same r _).trans u3 : faceSize r (P r u) = 3)
  obtain ⟨sa,la,_⟩ := sides r a h1
  have seven : faceSize r (r.symm (r.symm q)) = 7 := by
    rw [qprev,la,single,show r.symm a = e.symm from r.symm_apply_apply _]
    exact h0
  have qs : q.symm = r.symm u := r.eq_symm_apply.mpr (lap r u u3)
  have big : 6 ≤ faceSize r (r q) := by rw [across,L,qs]; exact large
  have pay := (rules q).neighbor qq3 (qprev ▸ sa) seven big
  have root : (r.symm q).fst = q.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm
  change extra (faceVector r (tip r a).fst) _ _ _ < 1/85 at w1
  rw [←qprev,root,r.apply_symm_apply] at w1
  exact w1.not_ge pay

open Classical in
private theorem gap_payout (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (e : G.Dart) (cap : faceSize r ((faceSuccessor r) e) = 40 ∨ faceSize r ((faceSuccessor r) e) = 41)
    (s7 : faceSize r e.symm = 7) (s7' : faceSize r ((faceSuccessor r) ((faceSuccessor r) e)).symm = 7) :
    gapCredit r e = 5/42-2/209 := by
  classical
  let p := faceSuccessor r
  have peq := faceSize_eq_of_sameCycle r (a := e) Equiv.Perm.SameCycle.rfl.apply_right
  change faceSize r (p e) = 40 ∨ faceSize r (p e) = 41 at cap
  have prev : faceSize r (r.symm (p e)) = 7 := by
    change faceSize r (r.symm (r e.symm)) = 7
    rwa [r.symm_apply_apply]
  have across (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
    simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
      (faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
  have pm7 := (across (p (p e))).trans s7'
  obtain ⟨tri,vec,K⟩ := heptagon_pair_tip r hr hf hp.2.1 hk (p e) cap prev pm7
  let t := gapTip r e
  change faceVector r t.fst = [3,7,7] at vec
  change curvature r t.fst = 5/42 at K
  have same (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have tsz : faceSize r t = 3 := (same _).trans ((same _).trans tri)
  have lap := (Nonagon.orbit_cycle p (p e).symm _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,tri] at lap
  have close : p t = (p e).symm := lap
  have opposite : 40 ≤ side r (p t) := by rw [side,close,SimpleGraph.Dart.symm_symm]; omega
  obtain ⟨l,b⟩ := Nonagon.corner r hr hp.2.1 t
  rw [vec,tsz] at l b
  have l7 : faceSize r (r.symm t) = 7 := by simpa using l
  rw [l7] at b
  have r7 : faceSize r (r t) = 7 := by simpa using b
  have b7 : side r t = 7 := (across t).symm.trans r7
  rw [gapCredit,if_pos (by change faceSize r e = faceSize r (p e) at peq; omega : 40 ≤ faceSize r e)]
  change unusedTip r t = _
  rw [unusedTip,unusedSpecial,if_pos ⟨tsz,opposite,by rw [l7]; decide,by rw [b7]; decide⟩,vec,K]
  norm_num [special,extra,tsz,l7,r7]

private theorem gpos (e : G.Dart) : 0 ≤ gapCredit r e := by
  unfold gapCredit; split <;> first | exact unusedTip_nonneg r _ | rfl

end OMA.Ghidelli.MediumFace.ElevenFinalLong

-- HeartSeedLong
namespace OMA.Ghidelli.HeartSeed.Long
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
open Classical in
private theorem nonpositive_patch_shape (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hN : faceSize r a = 40 ∨ faceSize r a = 41) :
    let p := faceSuccessor r
    let S := boundaryDarts r a
    let A := S.filter fun e => faceSize r e.symm = 7
    let H := A.filter fun d => p (p d) ∈ A
    let U := S.image (fun e => e.fst) ∪ H.image (fun e => (gapTip r e).fst)
    (∑ v ∈ U, (curvature r v - 2/209)) ≤ 0 → A.card = 13 ∧ H = ∅ := by
  classical
  intro p S A H U neg
  let N := faceSize r a
  have sz (d : G.Dart) (h : d ∈ S) : faceSize r d = N :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp h)).symm
  have move (d : G.Dart) (h : d ∈ S) : p d ∈ S :=
    (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp h).apply_right
  have shape {d : G.Dart} (h : d ∈ S) : faceSize r d = 40 ∨ faceSize r d = 41 := by rw [sz _ h]; exact hN
  have across (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
    simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
      (faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
  have sep (d : G.Dart) (h : d ∈ A) : p d ∉ A := by
    obtain ⟨dm,d7⟩ := Finset.mem_filter.mp h
    obtain ⟨l,b⟩ := Nonagon.corner r hr hp.2.1 (p d)
    rw [show r.symm (p d) = d.symm from r.symm_apply_apply _,d7,across] at b
    intro hit
    rw [(Finset.mem_filter.mp hit).2] at b
    obtain ⟨t,ht,m,_,vec,K⟩ := vertex_row r hf (p d).fst (hp.2.1 _) (hk _)
    have inc := (mem_faceVector_iff r (p d).fst _).mpr ⟨p d,rfl,rfl⟩
    rw [vec,List.mem_append,List.mem_singleton] at inc
    have small : ∀ t ∈ faceRows, ∀ x ∈ t.initial, x < 40 := by decide
    have cap := shape (move d dm)
    obtain rfl : faceSize r (p d) = m := inc.resolve_left (fun h => by have := small _ ht _ h; omega)
    rw [vec] at b
    have cert : ∀ t ∈ faceRows, ∀ m ∈ ([40,41] : List ℕ), 7 ∉ (((t.initial ++ [m]).erase m).erase 7) := by decide
    exact cert t ht _ (by simpa using cap) b
  have cnt := OMA.Ghidelli.MediumFace.count_distance_two p S A (Finset.filter_subset ..) move sep
  have eq := patch_charge_eq r hp hr hf hk a hN
  change (∑ v ∈ U, (curvature r v - 2/209)) = _ at eq
  rw [eq] at neg
  let poor (d : G.Dart) := faceVector r d.fst = [3,7,N]
  have ub : (∑ d ∈ S, ((N : ℚ)⁻¹ - (if poor d then 1/42 else 0))) ≤ ∑ d ∈ S, curvature r d.fst := by
    apply Finset.sum_le_sum
    intro d h
    simpa only [sz _ h,poor] using lower_corner r hf hp.2.1 hk d (shape h)
  have count := twice_heptagon_edges r hp hr hf hk a hN
  change (S.filter poor).card = 2 * A.card at count
  have charge : (∑ e ∈ S, if poor e then (1/42:ℚ) else 0) = (2 * A.card : ℕ) * (1/42:ℚ) := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count]
  have card : S.card = N := card_boundaryDarts r a
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,charge,card] at ub
  rw [mul_inv_cancel₀ (by exact_mod_cast (by change faceSize r a ≠ 0; omega : N ≠ 0))] at ub
  change (∑ d ∈ S, (curvature r d.fst - 2/209)) + _ ≤ 0 at neg
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card] at neg
  change 3*A.card ≤ S.card + H.card at cnt
  rw [card] at cnt
  have Ncap : N ≤ 41 := by change faceSize r a ≤ 41; omega
  push_cast at ub
  have lim : (N:ℚ) ≤ 41 := by exact_mod_cast Ncap
  have holes : (3:ℚ)*A.card ≤ N + H.card := by exact_mod_cast cnt
  have alo : 13 ≤ A.card := by
    by_contra! h
    have hq : (A.card : ℚ) ≤ 12 := by exact_mod_cast (by omega : A.card ≤ 12)
    linarith [show (0:ℚ) ≤ H.card by positivity]
  have ahi : A.card ≤ 13 := by
    by_contra! h
    have hq : (14:ℚ) ≤ A.card := by exact_mod_cast (by omega : 14 ≤ A.card)
    linarith
  have aeq : A.card = 13 := by omega
  refine ⟨aeq,Finset.card_eq_zero.mp ?_⟩
  by_contra! h
  have pos : (1:ℚ) ≤ H.card := by exact_mod_cast (by omega : 1 ≤ H.card)
  rw [aeq] at ub
  norm_num at ub
  linarith

open Classical in
private theorem nonpositive_corners (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hN : faceSize r a = 40 ∨ faceSize r a = 41)
    (marks : ((boundaryDarts r a).filter fun e => faceSize r e.symm = 7).card = 13)
    (neg : ∑ e ∈ boundaryDarts r a, (curvature r e.fst - 2/209 + gapCredit r e) ≤ 0) :
    ∀ e ∈ boundaryDarts r a, ThinCorner (faceSize r a) (faceVector r e.fst) ∧
      let t := (faceSuccessor r) ((faceSuccessor r) e.symm)
      extra (faceVector r t.fst) (faceSize r (r.symm t)) (faceSize r t) (faceSize r (r t)) < 1/85 := by
  classical
  let S := boundaryDarts r a
  let p := faceSuccessor r
  let N := faceSize r a
  let poor (e : G.Dart) := faceVector r e.fst = [3,7,N]
  let base (e : G.Dart) := (N:ℚ)⁻¹ - (if poor e then 1/42 else 0)
  let resid (e : G.Dart) := curvature r e.fst - base e + gapCredit r e
  have sz (e : G.Dart) (em : e ∈ S) : faceSize r e = N :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm
  have low (e : G.Dart) (em : e ∈ S) : base e ≤ curvature r e.fst := by
    have shape : faceSize r e = 40 ∨ faceSize r e = 41 := by rw [sz _ em]; exact hN
    simpa only [sz _ em,base,poor] using lower_corner r hf hp.2.1 hk e shape
  have count := twice_heptagon_edges r hp hr hf hk a hN
  rw [marks] at count
  have num : (S.filter poor).card = 26 := count
  have card : S.card = N := card_boundaryDarts r a
  have totalBase : ∑ e ∈ S, base e = 1 - (13:ℚ)/21 := by
    have cnt : (∑ e ∈ S, if poor e then (1/42:ℚ) else 0) = (26:ℚ) * (1/42) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,num]; norm_num
    simp only [base,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card,cnt]
    rw [mul_inv_cancel₀ (by exact_mod_cast (by change faceSize r a ≠ 0; omega : N ≠ 0))]
    norm_num
  have left (e : G.Dart) (em : e ∈ S) : resid e < 1/85 := by
    have pt := Finset.single_le_sum (s := S) (f := resid)
      (fun d h => add_nonneg (sub_nonneg.mpr (low d h)) (OMA.Ghidelli.MediumFace.ElevenFinalLong.gpos r d)) em
    change ∑ e ∈ S, (curvature r e.fst - 2/209 + gapCredit r e) ≤ 0 at neg
    simp only [resid,Finset.sum_add_distrib,Finset.sum_sub_distrib,totalBase] at pt
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card] at neg
    have cap : (N:ℚ) ≤ 41 := by exact_mod_cast (by change faceSize r a ≤ 41; omega : N ≤ 41)
    linarith only [pt,neg,cap]
  have rows (e : G.Dart) (em : e ∈ S) : ThinCorner N (faceVector r e.fst) ∨ faceVector r e.fst = [4,4,N] := by
    obtain ⟨t,ht,m,_,vec,K⟩ := vertex_row r hf e.fst (hp.2.1 _) (hk _)
    have inc := (mem_faceVector_iff r _ N).mpr ⟨e,rfl,sz _ em⟩
    rw [vec,List.mem_append,List.mem_singleton] at inc
    have small : ∀ t ∈ faceRows, ∀ x ∈ t.initial, x < 40 := by decide
    obtain rfl : N = m := inc.resolve_left (fun h => by have := small _ ht _ h; change N = 40 ∨ N = 41 at hN; omega)
    have lim : prefixBase t.initial + (if t.initial ++ [N] = [3,7,N] then (1:ℚ)/42 else 0) < 1/85 := by
      have l := left _ em
      simp only [resid,base,poor,K,vec] at l
      linarith [OMA.Ghidelli.MediumFace.ElevenFinalLong.gpos r e]
    have table : ∀ t ∈ faceRows, ∀ m ∈ ([40,41] : List ℕ), 0 < prefixBase t.initial + (m:ℚ)⁻¹ →
        prefixBase t.initial + (if t.initial ++ [m] = [3,7,m] then (1:ℚ)/42 else 0) < 1/85 →
        t.initial = [3,6] ∨ t.initial = [3,7] ∨ t.initial = [3,3,3] ∨ t.initial = [4,4] := by decide +kernel
    have zz := table _ ht N (by simpa [N] using hN) (K ▸ hk _) lim
    rw [vec]
    rcases zz with h|h|h|h <;> rw [h] <;> simp [ThinCorner]
  have nxt (e : G.Dart) (em : e ∈ S) : p e ∈ S := (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp em).apply_right
  have ac (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
    simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
      (faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
  have forward (e : G.Dart) (em : e ∈ S) (sq : faceSize r e.symm = 4) : faceSize r (p e).symm = 4 := by
    obtain ⟨l,b⟩ := Nonagon.corner r hr hp.2.1 (p e)
    rw [sz _ (nxt _ em),show r.symm (p e) = e.symm from r.symm_apply_apply _,sq] at l b
    rw [ac] at b
    rcases rows _ (nxt _ em) with (h|h|h)|h
    all_goals rw [h] at l b
    all_goals first | rcases hN with hh|hh <;> simp [N,hh] at l b <;> assumption
  have noSquare (e : G.Dart) (em : e ∈ S) : faceSize r e.symm ≠ 4 := by
    intro square
    let A := S.filter fun x => faceSize r x.symm = 7
    obtain ⟨f,hm⟩ := Finset.card_pos.mp (show 0 < A.card by have hh : A.card = 13 := marks; omega)
    obtain ⟨fm,f7⟩ := Finset.mem_filter.mp hm
    have cy := Nonagon.orbit_cycle p a S (fun _ => mem_boundaryDarts r)
    obtain ⟨j,_,eq⟩ := cy.exists_pow_eq em fm
    have trail (i : ℕ) : faceSize r ((p^i) e).symm = 4 := by
      induction i with
      | zero => simpa using square
      | succ i ih => simpa only [pow_succ',Equiv.Perm.mul_apply] using forward ((p^i) e) (cy.1.mapsTo.iterate i em) ih
    rw [←eq,trail] at f7
    contradiction
  intro e em
  refine ⟨(rows _ em).resolve_right (fun sq => ?_),?_⟩
  · have b := (Nonagon.corner r hr hp.2.1 e).2
    rw [ac,sz _ em,sq] at b
    have h := List.mem_of_mem_erase b
    apply noSquare e em
    rcases hN with hN|hN <;> simpa [N,hN] using h
  · let d := p.symm e
    have dm : d ∈ S := (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp em).symm_apply_right
    have lim := left d dm
    have spend : gapCredit r d < 1/85 := by change curvature r d.fst - base d + gapCredit r d < 1/85 at lim; linarith [low d dm]
    have long : 40 ≤ faceSize r d := by rw [sz _ dm]; change 40 ≤ faceSize r a; omega
    rw [gapCredit,if_pos long,unusedTip] at spend
    have ge : 0 ≤ unusedSpecial r (gapTip r d) := by unfold unusedSpecial; split <;> simp
    have eq : gapTip r d = p (p e.symm) := by simp [gapTip,d,p]
    rw [eq] at spend ge
    dsimp only
    change extra (faceVector r (p (p e.symm)).fst) _ _ _ < _
    linarith only [spend,ge]

open Classical in
set_option maxHeartbeats 1200000 in
theorem forty_positive (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (shape : faceSize r a = 40 ∨ faceSize r a = 41) :
    0 < ∑ e ∈ boundaryDarts r a, (curvature r e.fst - 2/209 + gapCredit r e) := by
  classical
  by_contra! neg
  let p := faceSuccessor r
  let S := boundaryDarts r a
  let A := S.filter fun e => faceSize r e.symm = 7
  let H := A.filter fun e => p (p e) ∈ A
  have sz (e : G.Dart) (em : e ∈ S) : faceSize r e = faceSize r a :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm
  have gpay (e : G.Dart) (em : e ∈ H) : gapCredit r e = 5/42-2/209 := by
    obtain ⟨m,m'⟩ := Finset.mem_filter.mp em
    obtain ⟨sm,s7⟩ := Finset.mem_filter.mp m
    have pm : p e ∈ S := (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp sm).apply_right
    have cap : faceSize r (p e) = 40 ∨ faceSize r (p e) = 41 := by rwa [sz _ pm]
    exact OMA.Ghidelli.MediumFace.ElevenFinalLong.gap_payout r hp hr hf hk e cap s7 (Finset.mem_filter.mp m').2
  have sub : H ⊆ S := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have budget : H.card * (5/42-2/209 : ℚ) ≤ ∑ e ∈ S, gapCredit r e := by
    calc
      _ = ∑ _ ∈ H, (5/42-2/209 : ℚ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ = ∑ e ∈ H, gapCredit r e := Finset.sum_congr rfl fun e h => (gpay e h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => OMA.Ghidelli.MediumFace.ElevenFinalLong.gpos r e)
  have base := neg
  rw [Finset.sum_add_distrib] at base
  have patch := patch_charge_eq r hp hr hf hk a shape
  have nz : (∑ d ∈ S, (curvature r d.fst - 2/209)) + H.card * (5/42-2/209 : ℚ) ≤ 0 :=
    le_trans (add_le_add_right budget _) base
  have small := nonpositive_patch_shape r hp hr hf hk a shape (le_of_eq_of_le patch nz)
  have marks := small.1
  have apart : ∀ e ∈ A, p (p e) ∉ A := by
    intro e m m'
    have bad : e ∈ H := Finset.mem_filter.mpr ⟨m,m'⟩
    have emp : H = ∅ := small.2
    rw [emp] at bad
    exact Finset.notMem_empty e bad
  have next {d : G.Dart} (dm : d ∈ S) : OMA.Ghidelli.MediumFace.ElevenFinalLong.P r d ∈ S :=
    (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp dm).apply_right
  have c := nonpositive_corners r hp hr hf hk a shape marks neg
  have rules := fan_rules r hr hf hp.2.1 hk (Collar.no_face_ge_106 r hp hr he hf hk)
  have step (d : G.Dart) (dm : d ∈ S) : OMA.Ghidelli.MediumFace.ElevenFinalLong.Step r d := by
    have sz := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp (next dm))).symm
    have lim : faceSize r (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r d) = 40 ∨ faceSize r (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r d) = 41 := sz ▸ shape
    have row := (c _ (next dm)).1
    rw [←sz] at row
    have fact := (rules (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r d)).ring lim row
    simpa only [OMA.Ghidelli.MediumFace.ElevenFinalLong.Step,show r.symm (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r d) = d.symm from r.symm_apply_apply _,OMA.Ghidelli.MediumFace.ElevenFinalLong.across] using fact
  have weak (d : G.Dart) (dm : d ∈ S) : OMA.Ghidelli.MediumFace.ElevenFinalLong.Weak r d := (c _ dm).2
  have crowd := twice_heptagon_edges r hp hr hf hk a shape
  rw [marks] at crowd
  rcases crowded_local_gap_or_tip r hr hf hp.2.1 hk hp a shape (by omega) with h|h
  · obtain ⟨d,dm,h7,h7',_⟩ := h
    exact apart d (Finset.mem_filter.mpr ⟨dm,h7⟩) (Finset.mem_filter.mpr ⟨next (next dm),h7'⟩)
  obtain ⟨d,dm,j,hj,h0,hj7,holes⟩ := h
  let x (i : ℕ) := ((OMA.Ghidelli.MediumFace.ElevenFinalLong.P r)^i) d
  let z (i : ℕ) := OMA.Ghidelli.MediumFace.ElevenFinalLong.L r (x i)
  have succ (i : ℕ) : x (i+1) = OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (x i) := by simp [x,pow_succ',Equiv.Perm.mul_apply]
  have start : x 0 = d := by simp [x]
  have mem (i : ℕ) : x i ∈ S := by
    induction i with
    | zero => rwa [start]
    | succ i ih => rw [succ]; exact next ih
  have localPair (i : ℕ) :
      (z i = 3 ∧ (z (i+1) = 6 ∨ z (i+1) = 7)) ∨
      (z (i+1) = 3 ∧ (z i = 6 ∨ z i = 7)) ∨ (z i = 3 ∧ z (i+1) = 3) := by
    simp only [z,succ]
    rcases step _ (mem i) with ⟨_,a|a⟩|⟨_,h,t,_⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr ⟨h,t⟩)
  have noMixed (i : ℕ) : ¬((z i = 6 ∧ z (i+2) = 7) ∨ (z i = 7 ∧ z (i+2) = 6)) := by
    intro h
    apply OMA.Ghidelli.MediumFace.ElevenFinalLong.forbid_mixed r (x i) (step _ (mem i)) (step _ (succ i ▸ mem (i+1))) (rules _) (weak _ (succ i ▸ mem (i+1)))
    have eq : x (i+2) = OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (x i)) := (succ (i+1)).trans (congrArg _ (succ i))
    simpa only [z,eq] using h
  have z0 : z 0 = 7 := by simpa only [z,start] using h0
  have zj : z j = 7 := hj7
  have mid (i : ℕ) (lo : 0 < i) (hi : i < j) : z i ≠ 7 := holes i lo hi
  have p0 := localPair 0
  have p1 := localPair 1
  have p2 := localPair 2
  have p3 := localPair 3
  have m0 := noMixed 0
  have m3 := noMixed 3
  norm_num at p0 p1 p2 p3 m0 m3
  have z1 : z 1 = 3 := by omega
  have z2 : z 2 = 3 := by have := mid 2 (by decide) (by omega); omega
  have z3 : z 3 = 3 := by
    have := mid 3 (by decide) (by omega)
    rcases hj with rfl|rfl <;> omega
  have hrun := OMA.Ghidelli.MediumFace.ElevenFinalLong.forbid_run r hr rules (x 0) (step _ (mem 0))
  have eq1 : x 1 = OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (x 0) := succ 0
  have eq2 : x 2 = OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (x 0)) := (succ 1).trans (congrArg _ eq1)
  have eq3 : x 3 = OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (OMA.Ghidelli.MediumFace.ElevenFinalLong.P r (x 0))) := (succ 2).trans (congrArg _ eq2)
  apply hrun (eq1 ▸ step _ (mem 1)) (eq2 ▸ step _ (mem 2)) z0
    (eq1 ▸ z1) (eq2 ▸ z2) (eq3 ▸ z3) (eq1 ▸ weak _ (mem 1)) (eq2 ▸ weak _ (mem 2))

end OMA.Ghidelli.HeartSeed.Long

-- HeartSeedTransfers
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace FaceTransfers Classical
def fiveRebate (a x b : ℕ) : ℚ :=
  if x = 5 ∧ (five.label a ≠ 0 ∨ five.label b ≠ 0) then 1/12600 else 0

private def discountedFive : Rule :=
  { five with toll := fun a b => 10 * five.toll a b - (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) }

private theorem discount_valid : discountedFive.Valid := by
  apply OMA.Ghidelli.FaceTransfers.Rule.certify discountedFive (OMA.Ghidelli.FaceTransfers.Rule.Steps.join OMA.Ghidelli.FaceTransfers.fourSteps OMA.Ghidelli.FaceTransfers.Rule.Steps.one) rfl
  decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def rebate (d : G.Dart) := fiveRebate (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))

private theorem five_total : ∑ d, rebate r d ≤ ∑ d, FaceTransfers.charge r d := by
  classical
  have fiveNN := discountedFive.nonneg r discount_valid (by decide)
  have eq (d : G.Dart) : discountedFive.charge r d = 10 * (five.charge r d - rebate r d) := by
    simp only [Rule.charge,Rule.share,discountedFive,rebate,fiveRebate]
    change (if faceSize r d = 5 then _ else 0) = 10*((if faceSize r d = 5 then _ else 0) - _)
    by_cases sz : faceSize r d = 5 <;>
      by_cases tag : five.label (faceSize r (r.symm d)) ≠ 0 ∨ five.label (faceSize r (r d)) ≠ 0 <;>
      simp only [sz,tag,and_true,and_false,if_true,if_false,Int.cast_sub,
        Int.cast_mul,Int.cast_one,Int.cast_zero,Int.cast_ofNat,show five.rebate = 0 from rfl] <;> ring
  simp only [eq,←Finset.mul_sum,Finset.sum_sub_distrib] at fiveNN
  change _ ≤ ∑ d, ((five.charge r d + nine.charge r d) + eleven.charge r d + thirteen.charge r d + nineteen.charge r d)
  simp only [Finset.sum_add_distrib]
  linarith only [fiveNN,nine.nonneg r OMA.Ghidelli.FaceTransfers.valid.2.1 (by decide),eleven.nonneg r OMA.Ghidelli.FaceTransfers.valid.2.2.1 (by decide),
    thirteen.nonneg r OMA.Ghidelli.FaceTransfers.valid.2.2.2.1 (by decide),nineteen.nonneg r OMA.Ghidelli.FaceTransfers.valid.2.2.2.2 (by decide)]

noncomputable def unspentSeven (d : G.Dart) : ℚ :=
  if faceVector r d.fst = [3,7,7] ∧ faceSize r d = 3 ∧ side r ((faceSuccessor r) d) = 5 ∧
      faceSize r (r.symm d) = 7 ∧ faceSize r (r d) = 7 then 5/42-2/209 else 0

theorem unspentSeven_nonneg (d : G.Dart) : 0 ≤ unspentSeven r d := by unfold unspentSeven; split <;> norm_num

noncomputable def mediumGain (d : G.Dart) : ℚ :=
  if faceSize r d = 3 ∧ Medium (side r d) then 1/5000 else 0

theorem mediumGain_nonneg (d : G.Dart) : 0 ≤ mediumGain r d := by unfold mediumGain; split <;> norm_num

private theorem across (d : G.Dart) : side r d = faceSize r (r d) := by
  simpa only [side,show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
    faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right

private theorem corner_paid (hf : ∀ d, 3 ≤ faceSize r d) (d : G.Dart) :
    OMA.Ghidelli.MediumFace.enter r d + OMA.Ghidelli.MediumFace.leave r d + OMA.Ghidelli.MediumFace.tip r d + FaceTransfers.charge r d + unusedTip r d + unspentSeven r d ≤ spend r d := by
  unfold unspentSeven
  split_ifs with h
  · obtain ⟨vec,tri,opp,a,b⟩ := h
    have K := (faceVector_spec r d.fst hf).2.2.2
    rw [vec] at K
    norm_num at K
    simp only [OMA.Ghidelli.MediumFace.enter,OMA.Ghidelli.MediumFace.leave,OMA.Ghidelli.MediumFace.tip,unusedTip,unusedSpecial,FaceTransfers.charge,spend,cornerSpend,baseSpend,
      vec,K,tri,opp,across r d,a,b,FaceTransfers.share_triangle]
    norm_num [Medium,Bad,extra,special]
  · simpa only [add_zero] using OMA.Ghidelli.MediumFace.with_unused r d

theorem payments_before_rebate (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) :
    ∑ d, FaceTransfers.charge r d + ∑ d, unusedTip r d + ∑ d, unspentSeven r d + ∑ d, mediumGain r d ≤ ∑ d, spend r d := by
  classical
  let p := faceSuccessor r
  have paid (d : G.Dart) : mediumGain r d ≤ OMA.Ghidelli.MediumFace.enter r d + OMA.Ghidelli.MediumFace.leave r (p d) + OMA.Ghidelli.MediumFace.tip r (p (p d)) := by
    unfold mediumGain
    split_ifs with h
    · obtain ⟨tri,hm⟩ := h
      have next (e : G.Dart) : faceSize r (p e) = faceSize r e :=
        (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
      have pre (e : G.Dart) : faceSize r (r.symm (p e)) = side r e := congrArg _ (r.symm_apply_apply _)
      have lap := (Nonagon.orbit_cycle p d _ (fun _ => mem_boundaryDarts r)).pow_card_apply
        ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
      rw [card_boundaryDarts,tri] at lap
      have close : p (p (p d)) = d := lap
      have back := pre (p (p d))
      rw [close] at back
      have g := (edgeCharge_gt r hr hf hd hk d tri hm).le
      simpa only [OMA.Ghidelli.MediumFace.enter,OMA.Ghidelli.MediumFace.leave,OMA.Ghidelli.MediumFace.tip,next,tri,true_and,pre,show faceSuccessor r (p (p d)) = d from close,
        hm,if_true,back,edgeCharge,p,and_comm] using g
    · exact OMA.Ghidelli.MediumFace.nonnegative r hr hf hd hk d
  have z := Finset.sum_le_sum (s := Finset.univ) (fun e _ => paid e)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp] at z
  rw [show (∑ e, OMA.Ghidelli.MediumFace.tip r (p (p e))) = ∑ e, OMA.Ghidelli.MediumFace.tip r e from Equiv.sum_comp (p*p) _] at z
  have c := Finset.sum_le_sum (s := Finset.univ) (fun d _ => corner_paid r hf d)
  simp only [Finset.sum_add_distrib] at c
  linarith only [c,z]

theorem tip_budget (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) :
    ∑ d, rebate r d + ∑ d, unusedTip r d + ∑ d, unspentSeven r d + ∑ d, mediumGain r d ≤ ∑ d, spend r d := by
  linarith only [payments_before_rebate r hr hf hd hk,five_total r]

theorem transfer_budget (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) :
    ∑ d, rebate r d + ∑ d, gapCredit r d + ∑ d, unspentSeven r d + ∑ d, mediumGain r d ≤ ∑ d, spend r d := by
  classical
  let p := faceSuccessor r
  have g := Finset.sum_le_sum (s := Finset.univ) (f := gapCredit r) (g := fun d => unusedTip r (gapTip r d))
    (fun d _ => by unfold gapCredit; split <;> first | rfl | exact unusedTip_nonneg r _)
  let rev : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm,SimpleGraph.Dart.symm,SimpleGraph.Dart.symm_involutive,SimpleGraph.Dart.symm_involutive⟩
  rw [show (∑ d, unusedTip r (gapTip r d)) = ∑ d, unusedTip r d from Equiv.sum_comp (((p.trans rev).trans p).trans p) _] at g
  linarith only [g,tip_budget r hr hf hd hk]

end OMA.Ghidelli.HeartSeed

-- HeartTriangles
namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private theorem next_size (d : G.Dart) :
    faceSize r ((faceSuccessor r) d) = faceSize r d :=
  (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem right_size (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
  simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
    next_size r d.symm

private theorem period (d : G.Dart) :
    (faceSuccessor r ^ faceSize r d) d = d := by
  classical
  have h := (Nonagon.orbit_cycle (faceSuccessor r) d _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rwa [card_boundaryDarts] at h

theorem pentagon_seed
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (a : G.Dart) (pent : faceSize r a = 5)
    (diamonds : ∀ d ∈ boundaryDarts r a, Diamond (faceVector r d.fst)) :
    ∃ d ∈ boundaryDarts r a, faceVector r d.fst = [3,3,5,7] ∧
      faceSize r (r.symm d) = 3 ∧ faceSize r (r d) = 3 := by
  classical
  by_contra! noSeed
  let p := faceSuccessor r
  let x (i : ℕ) := (p^i) a
  have mem (i : ℕ) : x i ∈ boundaryDarts r a :=
    (mem_boundaryDarts r).mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have step (i : ℕ) : x (i+1) = p (x i) := by simp [x,pow_succ',Equiv.Perm.mul_apply]
  let side (i : ℕ) := faceSize r (r.symm (x i))
  have right (i : ℕ) : faceSize r (r (x i)) = side (i+1) := by
    rw [right_size]; simp only [side,step,p,faceSuccessor,Equiv.trans_apply,r.symm_apply_apply]; rfl
  have flip (i : ℕ) : side i = 7 ↔ side (i+1) ≠ 7 := by
    have h5 := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp (mem i))).symm.trans pent
    obtain ⟨h,h'⟩ := Nonagon.corner r hr hd (x i)
    rw [h5] at h h'
    change side i ∈ (faceVector r (x i).fst).erase 5 at h
    rw [right i] at h'
    change side (i+1) ∈ ((faceVector r (x i).fst).erase 5).erase (side i) at h'
    rcases diamonds _ (mem i) with vec|vec
    · rw [vec] at h h'
      change side i ∈ [6,7] at h
      change side (i+1) ∈ ([6,7] : List ℕ).erase (side i) at h'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h <;> rw [h] at h' ⊢ <;> simp_all
    · have nope := noSeed _ (mem i) vec
      rw [right i] at nope
      change side i = 3 → side (i+1) ≠ 3 at nope
      rw [vec] at h h'
      change side i ∈ [3,3,7] at h
      change side (i+1) ∈ ([3,3,7] : List ℕ).erase (side i) at h'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h <;> rw [h] at h' ⊢ <;> simp_all
  have ret := period r a
  rw [pent] at ret
  have same : side 5 = side 0 := by simp [side,x,p,ret]
  have h0 := flip 0
  have h1 := flip 1
  have h2 := flip 2
  have h3 := flip 3
  have h4 := flip 4
  norm_num at h0 h1 h2 h3 h4
  rw [same] at h4
  tauto

theorem triangle_sides
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (a : G.Dart) (tri : faceSize r a = 3)
    (diamonds : ∀ d ∈ boundaryDarts r a, Diamond (faceVector r d.fst)) :
    let p := faceSuccessor r
    [faceSize r a.symm, faceSize r (p a).symm, faceSize r (p (p a)).symm].Perm [3,5,7] := by
  let p := faceSuccessor r
  let side (d : G.Dart) := faceSize r d.symm
  have pair (d : G.Dart) (mem : p.SameCycle a d) :
      side d ∈ [3,5,7] ∧ side (p d) ∈ [3,5,7] ∧ side d ≠ side (p d) := by
    have hd' := (faceSize_eq_of_sameCycle r mem.apply_right).symm.trans tri
    have inc := (mem_faceVector_iff r (p d).fst 3).mpr ⟨p d,rfl,hd'⟩
    rcases diamonds (p d) ((mem_boundaryDarts r).mpr mem.apply_right) with vec|vec
    · simp [vec] at inc
    obtain ⟨u,v⟩ := Nonagon.corner r hr hd (p d)
    rw [hd',vec,show r.symm (p d) = d.symm from r.symm_apply_apply _] at u v
    rw [right_size] at v
    change side d ∈ [3,5,7] at u
    change side (p d) ∈ ([3,5,7] : List ℕ).erase (side d) at v
    have distinct : ∀ x ∈ ([3,5,7] : List ℕ), ∀ y ∈ ([3,5,7] : List ℕ).erase x, x ≠ y := by decide
    exact ⟨u,List.mem_of_mem_erase v,distinct _ u _ v⟩
  have h₀ := pair a Equiv.Perm.SameCycle.rfl
  have h₁ := pair (p a) Equiv.Perm.SameCycle.rfl.apply_right
  have h₂ := pair (p (p a)) Equiv.Perm.SameCycle.rfl.apply_right.apply_right
  have ret := period r a
  rw [tri] at ret
  have close : p (p (p a)) = a := by
    simpa only [p,pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using ret
  rw [close] at h₂
  change [side a,side (p a),side (p (p a))].Perm [3,5,7]
  have certificate : ∀ x ∈ ([3,5,7] : List ℕ), ∀ y ∈ ([3,5,7] : List ℕ),
      ∀ z ∈ ([3,5,7] : List ℕ), x ≠ y → y ≠ z → z ≠ x → [x,y,z].Perm [3,5,7] := by decide
  exact certificate _ h₀.1 _ h₁.1 _ h₂.1 h₀.2.2 h₁.2.2 h₂.2.2

end OMA.Ghidelli.Heart

-- HeartChainPeriod
namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
def Marked (d : G.Dart) : Prop :=
  faceSize r d = 3 ∧ faceSize r d.symm = 3 ∧
    ∀ e ∈ boundaryDarts r d, Diamond (faceVector r e.fst)

def throughVertex (d : G.Dart) : G.Dart :=
  let p := faceSuccessor r
  p (r (r (p (p d))))

theorem sides_order (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h : Marked r d) :
    let p := faceSuccessor r
    let x := faceSize r (p d).symm
    let y := faceSize r (p (p d)).symm
    (x = 5 ∧ y = 7) ∨ (x = 7 ∧ y = 5) := by
  have perm := triangle_sides r hr hd d h.1 h.2.2
  rw [h.2.1] at perm
  have l := List.Perm.cons_inv perm
  rw [List.perm_pair] at l
  simpa using l

end OMA.Ghidelli.Heart

-- HeartSurgeryMap
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
noncomputable section
namespace OMA.Ghidelli.Surgery
open scoped Matrix
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
abbrev Face := Quot (faceSuccessor r).SameCycle

def face (x : G.Dart) : Face r := Quot.mk _ x

end OMA.Ghidelli.Surgery
end

-- HeartSurgeryChain
namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Surgery
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
def ChainMove (a b : G.Dart) : Prop := b = a.symm ∨ b = throughVertex r a

open Classical in
def chainMarks (x : G.Dart) : Finset G.Dart :=
  Finset.univ.filter (Relation.ReflTransGen (ChainMove r) x)

theorem face_cases (x y : G.Dart) (h : faceSize r x = 3)
    (eq : face r x = face r y) :
    y = x ∨ y = faceSuccessor r x ∨ y = faceSuccessor r (faceSuccessor r x) := by
  classical
  let p := faceSuccessor r
  have same : p.SameCycle x y := Quotient.exact (s := Equiv.Perm.SameCycle.setoid p) eq
  let cyc := Nonagon.orbit_cycle p x _ (fun _ => mem_boundaryDarts r)
  obtain ⟨i,hi,ret⟩ := cyc.exists_pow_eq ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl)
    ((mem_boundaryDarts r).2 same)
  rw [card_boundaryDarts,h] at hi
  interval_cases i <;> simp_all [p,pow_two]

end
end OMA.Ghidelli.Heart

-- HeartSurgeryPropagation
namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Surgery
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
def PentagonPure : Prop := ∀ a : G.Dart, faceSize r a = 5 → Diamond (faceVector r a.fst) →
  ∀ d ∈ boundaryDarts r a, Diamond (faceVector r d.fst)

def exceptionalCorners : List (List ℕ) := [[3,7,7],[3,3,7],[3,3,3,7],[3,3,4,7]]

def TriangleExclusions : Prop := ∀ x : G.Dart, faceSize r x = 3 → Diamond (faceVector r x.fst) →
  (let p := faceSuccessor r
   (faceSize r x.symm = 5 ∧ faceSize r (p (p x)).symm = 7) ∨
   (faceSize r x.symm = 7 ∧ faceSize r (p (p x)).symm = 5)) →
  ∀ e ∈ boundaryDarts r x, faceVector r e.fst ∉ exceptionalCorners

private def Crowded (l : List ℕ) : Prop :=
  (2 ≤ l.count 3 ∧ 1 ≤ l.count 7) ∨ (1 ≤ l.count 3 ∧ 2 ≤ l.count 7)

private instance (l : List ℕ) : Decidable (Crowded l) := inferInstanceAs (Decidable (_ ∨ _))

private theorem crowded_row (v : Fin n) (hf : ∀ d, 3 ≤ faceSize r d)
    (hd : 3 ≤ Nat.card (G.neighborSet v)) (hk : 0 < curvature r v)
    (h : Crowded (faceVector r v)) :
    faceVector r v ∈ exceptionalCorners ∨ faceVector r v = [3,3,5,7] := by
  obtain ⟨t,ht,m,hm,eq,hk'⟩ := vertex_row r hf v hd hk
  have ord := (faceVector_spec r v hf).1
  rw [eq] at h ord ⊢
  have bound := ((endpoints t ht m (by omega)).1).mp (hk' ▸ hk)
  have ck : ∀ t ∈ faceRows, ∀ i ∈ [3,7], i ≤ t.largestAllowed.getD i → (t.initial ++ [i]).Pairwise (· ≤ ·) →
      Crowded (t.initial ++ [i]) → (t.initial ++ [i]) ∈ exceptionalCorners ∨
      t.initial ++ [i] = [3,3,5,7] := by decide
  by_cases small : m ∈ [3,7]
  · apply ck t ht m small _ ord h
    cases e : t.largestAllowed <;> simp_all [Option.elim]
  have a : m ≠ 3 := fun eq => small (by simp [eq])
  have b : m ≠ 7 := fun eq => small (by simp [eq])
  have h' : Crowded t.initial := by simpa [Crowded,List.count_append,a,b,eq_comm] using h
  have no : ∀ t ∈ faceRows, ¬ Crowded t.initial := by decide
  exact (no t ht h').elim

private theorem nxt (x : G.Dart) : faceSize r (faceSuccessor r x) = faceSize r x :=
  (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem across (x : G.Dart) : faceSize r (r x) = faceSize r x.symm := by
  simpa only [show faceSuccessor r x.symm = r x from congrArg r x.symm_symm] using nxt r x.symm

private theorem next_vertex (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (x : G.Dart) :
    (faceSuccessor r x).fst = x.snd := ((hr x.symm (r x.symm)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem lap (x : G.Dart) (h : faceSize r x = 3) :
    let p := faceSuccessor r
    p (p (p x)) = x := by
  classical
  have c := (Nonagon.orbit_cycle (faceSuccessor r) x _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,h] at c
  exact c

private theorem pentagonal_edge (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (hp : PentagonPure r)
    (x : G.Dart) (h : faceSize r x.symm = 5) :
    Diamond (faceVector r x.fst) ↔ Diamond (faceVector r x.snd) := by
  let y := faceSuccessor r x.symm
  have b : y.fst = x.fst := next_vertex r hr x.symm
  have c : (faceSuccessor r x.symm).fst = x.fst := b
  have sz : faceSize r y = 5 := (nxt r _).trans h
  constructor
  · intro v
    exact hp y sz (b ▸ v) x.symm (mem_boundaryDarts r |>.2 Equiv.Perm.SameCycle.rfl.apply_left)
  · intro v
    exact c ▸ hp x.symm h v _ ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl.apply_right)

private theorem row_on_triangle (x : G.Dart) (h : faceSize r x = 3)
    (v : Diamond (faceVector r x.fst)) : faceVector r x.fst = [3,3,5,7] := by
  have inc := (mem_faceVector_iff r x.fst 3).2 ⟨x,rfl,h⟩
  exact v.resolve_left (fun eq => by simp [eq] at inc)

private theorem triangle_corner (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (x : G.Dart) (h : faceSize r x = 3) :
    let p := faceSuccessor r
    let l := (faceVector r (p x).fst).erase 3
    faceSize r x.symm ∈ l ∧ faceSize r (p x).symm ∈ l.erase (faceSize r x.symm) := by
  have c := Nonagon.corner r hr hd (faceSuccessor r x)
  simpa only [show r.symm (faceSuccessor r x) = x.symm from r.symm_apply_apply _,across,
    nxt,h] using c

private theorem many (l : List ℕ) (u v : ℕ)
    (h0 : 3 ∈ l) (h1 : u ∈ l.erase 3) (h2 : v ∈ (l.erase 3).erase u)
    (sizes : (u = 7 ∧ (v = 3 ∨ v = 7)) ∨ (v = 7 ∧ (u = 3 ∨ u = 7))) : Crowded l := by
  have h := List.count_pos_iff.mpr h2
  have k := List.count_pos_iff.mpr h1
  have m := List.count_pos_iff.mpr h0
  rcases sizes with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    simp only [List.count_erase,beq_iff_eq,show ¬(3 : ℕ) = 7 by decide,show ¬(7 : ℕ) = 3 by decide,if_false,if_true] at h k <;> unfold Crowded <;> omega

theorem mark_opposite (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (hp : PentagonPure r)
    (exclude : TriangleExclusions r)
    (x : G.Dart) (tri : faceSize r x = 3) (diamond : Diamond (faceVector r x.fst))
    (sides : let p := faceSuccessor r
             (faceSize r x.symm = 5 ∧ faceSize r (p (p x)).symm = 7) ∨
             (faceSize r x.symm = 7 ∧ faceSize r (p (p x)).symm = 5)) :
    Marked r (faceSuccessor r x) := by
  let p := faceSuccessor r
  let y := p x
  let z := p y
  have ret : p z = x := lap r x tri
  have yt : faceSize r y = 3 := (nxt r x).trans tri
  have zt : faceSize r z = 3 := (nxt r y).trans yt
  have cy := triangle_corner r hr hd x tri
  have cz := triangle_corner r hr hd y yt
  change faceSize r x.symm ∈ (faceVector r y.fst).erase 3 ∧ faceSize r y.symm ∈ ((faceVector r y.fst).erase 3).erase (faceSize r x.symm) at cy
  change _ ∈ (faceVector r z.fst).erase 3 ∧ _ ∈ ((faceVector r z.fst).erase 3).erase _ at cz
  have absent := exclude x tri diamond sides
  have classify (a : G.Dart) (onFace : a ∈ boundaryDarts r x) (ha : faceSize r a = 3) {u v : ℕ}
      (h1 : u ∈ (faceVector r a.fst).erase 3)
      (h2 : v ∈ ((faceVector r a.fst).erase 3).erase u)
      (sz : (u = 7 ∧ (v = 3 ∨ v = 7)) ∨ (v = 7 ∧ (u = 3 ∨ u = 7))) :
      faceVector r a.fst = [3,3,5,7] := by
    have one := (mem_faceVector_iff r a.fst 3).2 ⟨a,rfl,ha⟩
    exact (crowded_row r _ hf (hd _) (hk _) (many _ _ _ one h1 h2 sz)).resolve_left (absent _ onFace)
  have triple : faceVector r y.fst = [3,3,5,7] ∧ faceVector r z.fst = [3,3,5,7] ∧ faceSize r y.symm = 3 := by
    rcases sides with ⟨s,t⟩|⟨s,t⟩
    · have dy : Diamond (faceVector r y.fst) := (next_vertex r hr x) ▸ (pentagonal_edge r hr hp x s).1 diamond
      have vy := row_on_triangle r y yt dy
      rw [vy,s] at cy
      have opt : faceSize r y.symm = 3 ∨ faceSize r y.symm = 7 := by simpa using cy.2
      have vz := classify z ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl.apply_right.apply_right) zt cz.1 cz.2 (Or.inr ⟨t,opt⟩)
      rw [vz,t] at cz
      exact ⟨vy,vz,opt.resolve_right (fun h => by simp [h] at cz)⟩
    · have dz : Diamond (faceVector r z.fst) := (pentagonal_edge r hr hp z t).2 (by
        have eq : z.snd = x.fst := (next_vertex r hr z).symm.trans (congrArg (fun d : G.Dart => d.fst) ret)
        rw [eq]; exact diamond)
      have vz := row_on_triangle r z zt dz
      rw [vz,t] at cz
      have opt : faceSize r y.symm = 3 ∨ faceSize r y.symm = 7 := by
        have h := cz.1
        simp at h
        rcases h with h|h|h <;> simp_all
      have vy := classify y ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl.apply_right) yt cy.1 cy.2 (Or.inl ⟨s,opt⟩)
      rw [vy,s] at cy
      exact ⟨vy,vz,opt.resolve_right (fun h => by simp [h] at cy)⟩
  refine ⟨yt,triple.2.2,?_⟩
  intro d h
  have eq : face r y = face r d := Quot.sound ((mem_boundaryDarts r).1 h)
  rcases face_cases r y d yt eq with u|u|u
  · exact u ▸ Or.inr triple.1
  · exact u ▸ Or.inr triple.2.1
  · exact u ▸ ret.symm ▸ diamond

private def paired (a b : ℕ) : Prop := (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5)

private instance (a b : ℕ) : Decidable (paired a b) := inferInstanceAs (Decidable (_ ∨ _))

private theorem four_angles (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (d : G.Dart) (vd : faceVector r d.fst = [3,3,5,7]) :
    let s := faceSize r
    r (r (r d)) = r.symm d ∧
      (s d = 3 → s (r d) = 3 → paired (s (r.symm d)) (s (r (r d)))) ∧
      (s d = 3 → paired (s (r.symm d)) (s (r d)) → s (r (r d)) = 3) ∧
      (s d = 5 → s (r d) = 3 → s (r.symm d) = 3 → s (r (r d)) = 7) := by
  classical
  intro s
  let F := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have mem (e : G.Dart) : e ∈ F ↔ r.SameCycle d e := by simp [F,hr,eq_comm]
  have cy := Nonagon.orbit_cycle r d F mem
  have dm := (mem d).2 Equiv.Perm.SameCycle.rfl
  have len := (faceVector_spec r d.fst hf).2.2.1
  rw [vd] at len
  change 4 = Nat.card (G.neighborSet d.fst) at len
  have card : F.card = 4 := by
    simpa only [F,G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,
      ←Nat.card_eq_fintype_card] using len.symm
  have lap := cy.pow_card_apply dm
  rw [card] at lap
  have back : r (r (r d)) = r.symm d := r.eq_symm_apply.mpr lap
  have sup : d ∈ r.support := by
    apply Equiv.Perm.mem_support.mpr
    intro fixed
    have dvd := (cy.pow_apply_eq dm (n := 1)).mp (by simpa using fixed)
    rw [card] at dvd; omega
  have eqset : (r.toList d).toFinset = F := by
    ext e; simp [F,Equiv.Perm.mem_toList_iff,sup,hr,eq_comm]
  have eqm : (↑(r.toList d) : Multiset G.Dart) = F.val := by
    rw [←eqset,List.toFinset_val,List.dedup_eq_self.mpr (r.nodup_toList d)]
  have perm : ((r.toList d).map s).Perm [3,3,5,7] := by
    rw [←vd]
    apply Multiset.coe_eq_coe.mp
    change (↑((r.toList d).map s) : Multiset ℕ) = ↑((F.val.map s).sort (· ≤ ·))
    rw [Multiset.sort_eq,←Multiset.map_coe,eqm]
  have length : (r.toList d).length = 4 := by simpa using perm.length_eq
  have row : r.toList d = [d,r d,r (r d),r.symm d] := by
    apply List.ext_getElem (by simpa using length)
    intro i hi _
    rw [r.getElem_toList d]
    rw [length] at hi
    interval_cases i <;> simp [pow_succ',back]
  rw [row] at perm
  change [s d,s (r d),s (r (r d)),s (r.symm d)].Perm _ at perm
  have ck : ∀ l ∈ ([3,3,5,7] : List ℕ).permutations',
      (l[0]! = 3 → l[1]! = 3 → paired l[3]! l[2]!) ∧
      (l[0]! = 3 → paired l[3]! l[1]! → l[2]! = 3) ∧
      (l[0]! = 5 → l[1]! = 3 → l[3]! = 3 → l[2]! = 7) := by decide
  exact ⟨back,ck _ (List.mem_permutations'.2 perm)⟩

private theorem side_before (d : G.Dart) (tri : faceSize r d = 3) :
    let p := faceSuccessor r
    (p (p d)).symm = r.symm d := r.eq_symm_apply.mpr (lap r d tri)

private theorem mark_corner (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (hp : PentagonPure r) (exclude : TriangleExclusions r)
    (d : G.Dart) (tri : faceSize r d = 3) (diamond : Diamond (faceVector r d.fst))
    (wings : paired (faceSize r (r d)) (faceSize r (r.symm d))) : Marked r (faceSuccessor r d) := by
  apply mark_opposite r hr hf hd hk hp exclude d tri diamond
  simpa only [paired,side_before r d tri,across] using wings

private theorem mark_through (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (hp : PentagonPure r) (exclude : TriangleExclusions r)
    (d : G.Dart) (h : Marked r d) : Marked r (throughVertex r d) := by
  let p := faceSuccessor r
  let tip := p (p d)
  let opposite := r (r tip)
  have rot (x : G.Dart) : (r x).fst = x.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have tri : faceSize r tip = 3 := (nxt r _).trans ((nxt r _).trans h.1)
  have diam : Diamond (faceVector r tip.fst) := h.2.2 tip
    (mem_boundaryDarts r |>.2 Equiv.Perm.SameCycle.rfl.apply_right.apply_right)
  have prev : r.symm tip = (p d).symm := r.symm_apply_apply _
  have wings : paired (faceSize r (r.symm tip)) (faceSize r (r tip)) := by
    rw [prev,across]; exact sides_order r hr hd d h
  have ang := four_angles r hr hf tip (row_on_triangle r tip tri diam)
  have tri' : faceSize r opposite = 3 := ang.2.2.1 tri wings
  apply mark_corner r hr hf hd hk hp exclude opposite tri'
  · simpa only [opposite,rot] using diam
  · change paired (faceSize r (r (r (r tip)))) (faceSize r (r.symm (r (r tip))))
    rw [ang.1,r.symm_apply_apply]; exact wings

private theorem mark_across (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hp : PentagonPure r) (x : G.Dart) (h : Marked r x) : Marked r x.symm := by
  let p := faceSuccessor r
  let a := x.symm
  let b := p a
  let c := p b
  have rot (d : G.Dart) : (r d).fst = d.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have ta : faceSize r a = 3 := h.2.1
  have da : Diamond (faceVector r a.fst) := by
    change Diamond (faceVector r x.snd)
    rw [←next_vertex r hr x]
    exact h.2.2 (p x) ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl.apply_right)
  have dx : Diamond (faceVector r x.fst) := h.2.2 x ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl)
  have bx : b = r x := congrArg r x.symm_symm
  have db : Diamond (faceVector r b.fst) := by rw [bx,rot]; exact dx
  have loop : p c = a := lap r a ta
  have s₀ := (four_angles r hr hf x (row_on_triangle r x h.1 dx)).2.1 h.1
    ((across r _).trans h.2.1)
  have s₁ := (four_angles r hr hf a (row_on_triangle r a ta da)).2.1 ta
    ((across r _).trans (by simpa only [a,SimpleGraph.Dart.symm_symm] using h.1))
  have f0 : paired (faceSize r (p (p x)).symm) (faceSize r b.symm) := by
    rw [side_before r x h.1,bx,←across r (r x)]; exact s₀
  have f1 : paired (faceSize r c.symm) (faceSize r (p x).symm) := by
    rw [show c.symm = r.symm a from side_before r a ta,←across r (p x)]; exact s₁
  have ord := sides_order r hr hd x h
  change paired (faceSize r (p x).symm) (faceSize r (p (p x)).symm) at ord
  have five : faceSize r b.symm = 5 ∨ faceSize r c.symm = 5 := by
    unfold paired at f0 f1 ord; omega
  have dc : Diamond (faceVector r c.fst) := by
    rcases five with e|e
    · exact (next_vertex r hr b) ▸ (pentagonal_edge r hr hp b e).1 db
    · apply (pentagonal_edge r hr hp c e).2
      rw [show c.snd = a.fst from (next_vertex r hr c).symm.trans (congrArg (fun d : G.Dart => d.fst) loop)]
      exact da
  refine ⟨ta,by simpa only [SimpleGraph.Dart.symm_symm] using h.1,?_⟩
  intro z hz
  have eq : face r a = face r z := Quot.sound ((mem_boundaryDarts r).1 hz)
  rcases face_cases r a z ta eq with u|u|u
  · exact u ▸ da
  · exact u ▸ db
  · exact u ▸ dc

theorem chain_of_local_rules (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (hp : PentagonPure r) (exclude : TriangleExclusions r)
    (seed : ∃ v, Diamond (faceVector r v)) :
    ∃ x : G.Dart, ∀ d ∈ chainMarks r x, Marked r d := by
  classical
  obtain ⟨v,hv⟩ := seed
  have inc : 5 ∈ faceVector r v := by rcases hv with s|s <;> simp [s]
  obtain ⟨a,eq,sz⟩ := (mem_faceVector_iff r v 5).1 inc
  obtain ⟨b,hb,vec,lo,hi⟩ := pentagon_seed r hr hd a sz (hp a sz (eq ▸ hv))
  have pent : faceSize r b = 5 := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).1 hb)).symm.trans sz
  have other := (four_angles r hr hf b vec).2.2.2 pent hi lo
  have rot : (r b).fst = b.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have diamond : Diamond (faceVector r (r b).fst) := by rw [rot]; exact Or.inr vec
  have m := mark_corner r hr hf hd hk hp exclude (r b) hi diamond
    (Or.inr ⟨other,by rw [r.symm_apply_apply]; exact pent⟩)
  refine ⟨faceSuccessor r (r b),?_⟩
  intro d h
  have path := (Finset.mem_filter.mp h).2
  clear h
  induction path with
  | refl => exact m
  | tail _ move ih =>
    rcases move with u|u
    · exact u ▸ mark_across r hr hf hd hp _ ih
    · exact u ▸ mark_through r hr hf hd hk hp exclude _ ih

end OMA.Ghidelli.Heart

-- HeartSeedDischarging
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace Classical
def target (l : List ℕ) : ℚ := if l = [3,3,5,7] ∨ l = [5,6,7] then 1/105 else 2/209

def longPart (K : ℚ) (x : ℕ) : ℚ := if x = 40 ∨ x = 41 then K - 2/209 else 0

def cornerGain (a x b : ℕ) : ℚ :=
  (if x = 3 ∧ Medium a then 1/20000 else 0) + (if x = 3 ∧ Medium b then 1/20000 else 0)

def netCorner (l : List ℕ) (K : ℚ) (a x b : ℕ) : ℚ :=
  cornerSpend l K a x b + longPart K x - fiveRebate a x b - cornerGain a x b

private def checkRow (t : FaceRow) := (List.range 99).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  if l.Pairwise (· ≤ ·) ∧ 3 ≤ m ∧ 0 < K ∧ l ≠ [3,3,4,11] then
    l.permutations'.all fun w =>
      let c := OMA.Ghidelli.Collar.ringSum (netCorner l K) w
      decide (c ≤ K - target l ∧ (K < 1/105 → m ≠ 40 → m ≠ 41 → c < K - target l))
  else true

set_option maxHeartbeats 30000000 in
private theorem rows_checked_1 : checkRow ⟨[3, 3], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_2 : checkRow ⟨[3, 4], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_3 : checkRow ⟨[3, 5], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_4 : checkRow ⟨[3, 6], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_5 : checkRow ⟨[3, 7], some 41, some 30⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_6 : checkRow ⟨[3, 8], some 23, some 20⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_7 : checkRow ⟨[3, 9], some 17, some 16⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_8 : checkRow ⟨[3, 10], some 14, some 14⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_9 : checkRow ⟨[3, 11], some 13, some 12⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_10 : checkRow ⟨[4, 4], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_11 : checkRow ⟨[4, 5], some 19, some 17⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_12 : checkRow ⟨[4, 6], some 11, some 11⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_13 : checkRow ⟨[4, 7], some 9, some 9⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_14 : checkRow ⟨[5, 5], some 9, some 10⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_15 : checkRow ⟨[5, 6], some 7, some 7⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_16 : checkRow ⟨[3, 3, 3], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_17 : checkRow ⟨[3, 3, 4], some 11, some 11⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_18 : checkRow ⟨[3, 3, 5], some 7, some 7⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_19 : checkRow ⟨[3, 4, 4], some 5, some 6⟩ = true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem rows_checked_20 : checkRow ⟨[3, 3, 3, 3], some 5, some 6⟩ = true := by decide +kernel

private theorem rows_checked : faceRows.all checkRow = true := by
  simp only [faceRows,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows_checked_1, rows_checked_2, rows_checked_3, rows_checked_4, rows_checked_5, rows_checked_6, rows_checked_7, rows_checked_8, rows_checked_9, rows_checked_10, rows_checked_11, rows_checked_12, rows_checked_13, rows_checked_14, rows_checked_15, rows_checked_16, rows_checked_17, rows_checked_18, rows_checked_19, rows_checked_20⟩

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def bill (e : G.Dart) := netCorner (faceVector r e.fst) (curvature r e.fst)
  (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))

noncomputable def retained (v : Fin n) := curvature r v - target (faceVector r v) -
  ∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), bill r e

theorem local_ledger (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (cap : ∀ d, faceSize r d ≤ 98)
    (v : Fin n) (ne : faceVector r v ≠ [3,3,4,11]) :
    0 ≤ retained r v ∧ (curvature r v < 1/105 →
      (∃ d : G.Dart, faceSize r d = 40 ∨ faceSize r d = 41) ∨ 0 < retained r v) := by
  obtain ⟨t,ht,m,hm,vec,K⟩ := vertex_row r hf v (hd v) (hk v)
  obtain ⟨d,dv,sz⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  have bound := cap d
  have ord := (faceVector_spec r v hf).1
  obtain ⟨w,perm,cost⟩ := OMA.Ghidelli.Collar.cyclic_sum r hr hd v (netCorner (faceVector r v) (curvature r v)) id
  simp only [List.map_id] at perm
  simp only [id_eq] at cost
  have cv : (∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), bill r e) =
      OMA.Ghidelli.Collar.ringSum (netCorner (faceVector r v) (curvature r v)) w := by
    rw [←cost]
    apply Finset.sum_congr rfl
    intro e h
    simp only [bill,(Finset.mem_filter.mp h).2]
  have ck := List.all_eq_true.mp rows_checked t ht
  unfold checkRow at ck
  have a := List.all_eq_true.mp ck m (List.mem_range.mpr (by omega))
  rw [←vec,←K,if_pos ⟨ord,hm,hk v,ne⟩] at a
  have b := of_decide_eq_true (List.all_eq_true.mp a w (List.mem_permutations'.mpr perm))
  rw [retained,cv]
  refine ⟨by linarith only [b.1],?_⟩
  intro low
  by_cases hit : m = 40 ∨ m = 41
  · exact Or.inl ⟨d,sz ▸ hit⟩
  · right
    exact sub_pos.mpr (b.2 low (fun h => hit (.inl h)) (fun h => hit (.inr h)))

theorem corner_gain_sum :
    ∑ d : G.Dart, cornerGain (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d)) ≤
      ∑ d, mediumGain r d := by
  classical
  let p := faceSuccessor r
  let f (d : G.Dart) : ℚ := if faceSize r d = 3 ∧ Medium (side r d) then 1/20000 else 0
  have pre (d : G.Dart) : faceSize r (r.symm (p d)) = side r d := congrArg _ (r.symm_apply_apply _)
  have sz (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have sideEq (d : G.Dart) : faceSize r (r d) = side r d := by
    simpa only [side,show p d.symm = r d from congrArg r d.symm_symm] using sz d.symm
  let g (d : G.Dart) : ℚ := if faceSize r d = 3 ∧ Medium (faceSize r (r.symm d)) then 1/20000 else 0
  have idg (d : G.Dart) : g (p d) = f d := by simp only [g,f,pre,sz]
  have sums : (∑ d, g d) = ∑ d, f d := by rw [←Equiv.sum_comp p g]; simp only [idg]
  have ee (d : G.Dart) : cornerGain (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d)) = g d + f d := by
    simp only [cornerGain,g,f,sideEq]
  rw [Finset.sum_congr rfl (fun d _ => ee d),Finset.sum_add_distrib,sums,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun d _ => by unfold f mediumGain; split_ifs <;> norm_num)

noncomputable def longCharge (d : G.Dart) : ℚ :=
  if faceSize r d = 40 ∨ faceSize r d = 41 then curvature r d.fst - 2/209 + gapCredit r d else 0

theorem long_sum (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
    0 ≤ ∑ d, longCharge r d ∧
      ((∃ d : G.Dart, faceSize r d = 40 ∨ faceSize r d = 41) → 0 < ∑ d, longCharge r d) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid (faceSuccessor r))
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let c (i : Q) := ∑ e ∈ Finset.univ.filter (fun d => q d = i), longCharge r e
  have sum : ∑ i, c i = ∑ d, longCharge r d := Finset.sum_fiberwise ..
  have forFace (a : G.Dart) : 0 ≤ c (q a) ∧ ((faceSize r a = 40 ∨ faceSize r a = 41) → 0 < c (q a)) := by
    have eq : Finset.univ.filter (fun d => q d = q a) = boundaryDarts r a := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_boundaryDarts]
      exact ⟨fun h => Quotient.exact h.symm,fun h => (Quotient.sound h).symm⟩
    dsimp only [c]
    rw [eq]
    have same (d) (h : d ∈ boundaryDarts r a) := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp h)).symm
    by_cases hit : faceSize r a = 40 ∨ faceSize r a = 41
    · have hh := Long.forty_positive r hp hr he hf hk a hit
      have co := Finset.sum_congr (s₁ := boundaryDarts r a) rfl (fun e em =>
        show longCharge r e = curvature r e.fst - 2/209 + gapCredit r e by simp [longCharge,same _ em,hit])
      rw [co]; exact ⟨hh.le,fun _ => hh⟩
    · have z := Finset.sum_eq_zero (s := boundaryDarts r a) (fun e em =>
        show longCharge r e = 0 by simp [longCharge,same _ em,hit])
      rw [z]; exact ⟨le_rfl,fun h => (hit h).elim⟩
  have nn (i : Q) : 0 ≤ c i := by obtain ⟨a,rfl⟩ := Quotient.mk_surjective i; exact (forFace a).1
  rw [←sum]
  refine ⟨Finset.sum_nonneg (fun i _ => nn i),?_⟩
  rintro ⟨d,hd⟩
  exact ((forFace d).2 hd).trans_le (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ _))

theorem global_ledger (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) :
    ∑ v, retained r v + ∑ d, longCharge r d + ∑ d, unspentSeven r d ≤ ∑ v, (curvature r v - target (faceVector r v)) := by
  classical
  have z := transfer_budget r hr hf hd hk
  have g := corner_gain_sum r
  have le := Finset.sum_le_sum (s := Finset.univ) (fun d _ =>
    show longCharge r d ≤ longPart (curvature r d.fst) (faceSize r d) + gapCredit r d by
      unfold longCharge longPart
      split_ifs <;> first | rfl | simpa only [zero_add] using (show 0 ≤ gapCredit r d by
        unfold gapCredit; split <;> first | exact unusedTip_nonneg r _ | rfl))
  simp only [retained,Finset.sum_sub_distrib,Finset.sum_fiberwise,bill,netCorner,Finset.sum_add_distrib] at *
  change (∑ v, curvature r v - ∑ v, target (faceVector r v) -
    (∑ d, spend r d + _ - _ - _)) + _ + _ ≤ _
  unfold rebate at z
  linarith only [z,g,le]

end OMA.Ghidelli.HeartSeed

-- HeartSeedRules
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Heart MediumFace Classical
variable {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (noEleven : ∀ v, faceVector r v ≠ [3,3,4,11])
include he in
set_option maxRecDepth 4096 in
theorem budget_cap : ∑ v, (curvature r v - target (faceVector r v)) ≤ 1/105 := by
  have le := Finset.sum_le_sum (s := Finset.univ) (fun (v : Fin 209) _ =>
    sub_le_sub_left (show (1:ℚ)/105 ≤ target (faceVector r v) by unfold target; split <;> norm_num) (curvature r v))
  apply le.trans
  rw [Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem diamond_of_209_without_eleven : ∃ v, Diamond (faceVector r v) := by
  by_contra! nd
  have facts := fun v => local_ledger r hr hf hp.2.1 hk (face_le_98_of_209_le r hp le_rfl hr he hf hk) v (noEleven v)
  have z := global_ledger r hr hf hp.2.1 hk
  have base (v : Fin 209) : target (faceVector r v) = 2/209 := by
    unfold target
    exact if_neg (fun h => nd v (h.elim Or.inr Or.inl))
  simp only [base,Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at z
  have ls := long_sum r hp hr he hf hk
  have nn := Finset.sum_nonneg (s := Finset.univ) (fun v _ => (facts v).1)
  have us := Finset.sum_nonneg (s := Finset.univ) (fun d _ => unspentSeven_nonneg r d)
  obtain ⟨v,low,_⟩ := pcc_counterexample_deficit r hp le_rfl hr he hf hk
  rcases (facts v).2 low with hit|pos
  · linarith only [ls.2 hit,z,nn,us]
  · have sg := pos.trans_le (Finset.single_le_sum (fun w _ => (facts w).1) (Finset.mem_univ v))
    linarith only [sg,ls.1,z,us]

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem individual_limits (v : Fin 209) (d : G.Dart) :
    retained r v ≤ 1/105 ∧ unspentSeven r d ≤ 1/105 := by
  have cost := global_ledger r hr hf hp.2.1 hk
  have cap := budget_cap r he
  have faceNN := (long_sum r hp hr he hf hk).1
  have nn (w) := (local_ledger r hr hf hp.2.1 hk (face_le_98_of_209_le r hp le_rfl hr he hf hk) w (noEleven w)).1
  have left := Finset.single_le_sum (fun w _ => nn w) (Finset.mem_univ v)
  have right := Finset.single_le_sum (fun e _ => unspentSeven_nonneg r e) (Finset.mem_univ d)
  constructor <;> linarith only [cost,cap,faceNN,nn v,unspentSeven_nonneg r d,left,right]

set_option maxRecDepth 4096 in
def shortBad : List (List ℕ) := [[3,3,7],[3,3,3,7],[3,3,4,7]]

set_option maxRecDepth 4096 in
private def K (l : List ℕ) : ℚ := 1 - (l.length : ℚ)/2 + (l.map fun x : ℕ => (x : ℚ)⁻¹).sum

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem no_short_bad (v : Fin 209) : faceVector r v ∉ shortBad := by
  intro bad
  obtain ⟨d,dv,tri⟩ := (mem_faceVector_iff r v 3).1
    (show 3 ∈ faceVector r v from (by decide : ∀ l ∈ shortBad, 3 ∈ l) _ bad)
  have limit := (individual_limits r hp hr he hf hk noEleven v d).1
  let l := faceVector r v
  have Kv : curvature r v = K l := (faceVector_spec r v hf).2.2.2
  obtain ⟨w,perm,cost⟩ := OMA.Ghidelli.Collar.cyclic_sum r hr hp.2.1 v (netCorner l (K l)) id
  simp only [List.map_id] at perm
  simp only [id_eq] at cost
  have tab : ∀ l ∈ shortBad, ∀ w ∈ l.permutations', 1/105 < K l - target l - OMA.Ghidelli.Collar.ringSum (netCorner l (K l)) w := by decide +kernel
  have hh := tab l bad w (List.mem_permutations'.mpr perm)
  rw [←cost] at hh
  have eq : (∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), bill r e) =
      ∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        netCorner l (K l) (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e)) := by
    apply Finset.sum_congr rfl
    intro e h
    simp only [bill,(Finset.mem_filter.mp h).2,Kv,l]
  unfold retained at limit
  rw [eq,Kv] at limit
  exact hh.not_ge limit

include hp hr in
set_option maxRecDepth 4096 in
theorem triangle_rules_of_limits (bad₀ : ∀ v, faceVector r v ∉ shortBad)
    (lim₀ : ∀ d, unspentSeven r d ≤ 1/105) : TriangleExclusions r := by
  intro x tri diam wings e em
  let p := faceSuccessor r
  have same (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have pre (d : G.Dart) : faceSize r (r.symm (p d)) = side r d := congrArg _ (r.symm_apply_apply _)
  have ac (d : G.Dart) : faceSize r (r d) = side r d := by
    simpa only [side,show p d.symm = r d from congrArg r d.symm_symm] using same d.symm
  have lap := (Nonagon.orbit_cycle p x _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,tri] at lap
  have close : p (p (p x)) = x := lap
  have shape : e = x ∨ e = p x ∨ e = p (p x) := face_cases r x e tri (Quot.sound ((mem_boundaryDarts r).mp em))
  have et := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm.trans tri
  intro bad
  rcases (List.mem_cons.mp bad) with row|row
  · obtain ⟨a,b⟩ := Nonagon.corner r hr hp.2.1 e
    rw [row,et] at a b
    change faceSize r (r.symm e) ∈ [7,7] at a
    have back : faceSize r (r.symm e) = 7 := by simpa using a
    rw [back] at b
    have front : faceSize r (r e) = 7 := by simpa using b
    have opp : side r (p e) = 5 := by
      change (side r x = 5 ∧ side r (p (p x)) = 7) ∨ (side r x = 7 ∧ side r (p (p x)) = 5) at wings
      rcases shape with rfl|rfl|rfl
      · rcases diam with h|h <;> rw [h] at row <;> contradiction
      · rw [pre] at back
        exact (wings.resolve_left (by rintro ⟨h,_⟩; omega)).2
      · rw [ac] at front
        rw [close]
        exact (wings.resolve_right (by rintro ⟨_,h⟩; omega)).1
    have lim := lim₀ e
    rw [unspentSeven,if_pos ⟨row,et,opp,back,front⟩] at lim
    norm_num at lim
  · exact bad₀ e.fst row

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem triangle_exclusions_of_209_without_eleven : TriangleExclusions r := by
  exact triangle_rules_of_limits r hp hr (no_short_bad r hp hr he hf hk noEleven)
    (fun e => (individual_limits r hp hr he hf hk noEleven e.fst e).2)

end OMA.Ghidelli.HeartSeed

-- HeartSeedLongCorners
namespace OMA.Ghidelli.HeartSeed.Long
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
open Classical in
private theorem small_patch_shape (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hN : faceSize r a = 40 ∨ faceSize r a = 41) :
    let p := faceSuccessor r
    let S := boundaryDarts r a
    let A := S.filter fun e => faceSize r e.symm = 7
    let H := A.filter fun d => p (p d) ∈ A
    let U := S.image (fun e => e.fst) ∪ H.image (fun e => (gapTip r e).fst)
    (∑ v ∈ U, (curvature r v - 2/209)) ≤ 1/105 → A.card = 13 ∧ H = ∅ := by
  classical
  intro p S A H U neg
  let N := faceSize r a
  have sz (d : G.Dart) (h : d ∈ S) : faceSize r d = N :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp h)).symm
  have move (d : G.Dart) (h : d ∈ S) : p d ∈ S :=
    (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp h).apply_right
  have shape {d : G.Dart} (h : d ∈ S) : faceSize r d = 40 ∨ faceSize r d = 41 := by rw [sz _ h]; exact hN
  have across (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
    simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using
      (faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
  have sep (d : G.Dart) (h : d ∈ A) : p d ∉ A := by
    obtain ⟨dm,d7⟩ := Finset.mem_filter.mp h
    obtain ⟨l,b⟩ := Nonagon.corner r hr hp.2.1 (p d)
    rw [show r.symm (p d) = d.symm from r.symm_apply_apply _,d7,across] at b
    intro hit
    rw [(Finset.mem_filter.mp hit).2] at b
    obtain ⟨t,ht,m,_,vec,K⟩ := vertex_row r hf (p d).fst (hp.2.1 _) (hk _)
    have inc := (mem_faceVector_iff r (p d).fst _).mpr ⟨p d,rfl,rfl⟩
    rw [vec,List.mem_append,List.mem_singleton] at inc
    have small : ∀ t ∈ faceRows, ∀ x ∈ t.initial, x < 40 := by decide
    have cap := shape (move d dm)
    obtain rfl : faceSize r (p d) = m := inc.resolve_left (fun h => by have := small _ ht _ h; omega)
    rw [vec] at b
    have cert : ∀ t ∈ faceRows, ∀ m ∈ ([40,41] : List ℕ), 7 ∉ (((t.initial ++ [m]).erase m).erase 7) := by decide
    exact cert t ht _ (by simpa using cap) b
  have cnt := OMA.Ghidelli.MediumFace.count_distance_two p S A (Finset.filter_subset ..) move sep
  have eq := patch_charge_eq r hp hr hf hk a hN
  change (∑ v ∈ U, (curvature r v - 2/209)) = _ at eq
  rw [eq] at neg
  let poor (d : G.Dart) := faceVector r d.fst = [3,7,N]
  have ub : (∑ d ∈ S, ((N : ℚ)⁻¹ - (if poor d then 1/42 else 0))) ≤ ∑ d ∈ S, curvature r d.fst := by
    apply Finset.sum_le_sum
    intro d h
    simpa only [sz _ h,poor] using lower_corner r hf hp.2.1 hk d (shape h)
  have count := twice_heptagon_edges r hp hr hf hk a hN
  change (S.filter poor).card = 2 * A.card at count
  have charge : (∑ e ∈ S, if poor e then (1/42:ℚ) else 0) = (2 * A.card : ℕ) * (1/42:ℚ) := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count]
  have card : S.card = N := card_boundaryDarts r a
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,charge,card] at ub
  rw [mul_inv_cancel₀ (by exact_mod_cast (by change faceSize r a ≠ 0; omega : N ≠ 0))] at ub
  change (∑ d ∈ S, (curvature r d.fst - 2/209)) + _ ≤ 1/105 at neg
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card] at neg
  change 3*A.card ≤ S.card + H.card at cnt
  rw [card] at cnt
  have Ncap : N ≤ 41 := by change faceSize r a ≤ 41; omega
  push_cast at ub
  have lim : (N:ℚ) ≤ 41 := by exact_mod_cast Ncap
  have holes : (3:ℚ)*A.card ≤ N + H.card := by exact_mod_cast cnt
  have alo : 13 ≤ A.card := by
    by_contra! h
    have hq : (A.card : ℚ) ≤ 12 := by exact_mod_cast (by omega : A.card ≤ 12)
    linarith [show (0:ℚ) ≤ H.card by positivity]
  have ahi : A.card ≤ 13 := by
    by_contra! h
    have hq : (14:ℚ) ≤ A.card := by exact_mod_cast (by omega : 14 ≤ A.card)
    linarith
  have aeq : A.card = 13 := by omega
  refine ⟨aeq,Finset.card_eq_zero.mp ?_⟩
  by_contra! h
  have pos : (1:ℚ) ≤ H.card := by exact_mod_cast (by omega : 1 ≤ H.card)
  rw [aeq] at ub
  norm_num at ub
  linarith

theorem face_le_total (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (hit : faceSize r a = 40 ∨ faceSize r a = 41) :
    ∑ d ∈ boundaryDarts r a, (curvature r d.fst - 2/209 + gapCredit r d) ≤ ∑ d, longCharge r d := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid (faceSuccessor r))
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let c (i : Q) := ∑ e ∈ Finset.univ.filter (fun d => q d = i), longCharge r e
  have sum : ∑ i, c i = ∑ d, longCharge r d := Finset.sum_fiberwise ..
  have forFace (a : G.Dart) : 0 ≤ c (q a) ∧ ((faceSize r a = 40 ∨ faceSize r a = 41) → 0 < c (q a)) := by
    have eq : Finset.univ.filter (fun d => q d = q a) = boundaryDarts r a := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_boundaryDarts]
      exact ⟨fun h => Quotient.exact h.symm,fun h => (Quotient.sound h).symm⟩
    dsimp only [c]
    rw [eq]
    have same (d) (h : d ∈ boundaryDarts r a) := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp h)).symm
    by_cases hit : faceSize r a = 40 ∨ faceSize r a = 41
    · have hh := Long.forty_positive r hp hr he hf hk a hit
      have co := Finset.sum_congr (s₁ := boundaryDarts r a) rfl (fun e em =>
        show longCharge r e = curvature r e.fst - 2/209 + gapCredit r e by simp [longCharge,same _ em,hit])
      rw [co]; exact ⟨hh.le,fun _ => hh⟩
    · have z := Finset.sum_eq_zero (s := boundaryDarts r a) (fun e em =>
        show longCharge r e = 0 by simp [longCharge,same _ em,hit])
      rw [z]; exact ⟨le_rfl,fun h => (hit h).elim⟩
  have nn (i : Q) : 0 ≤ c i := by obtain ⟨a,rfl⟩ := Quotient.mk_surjective i; exact (forFace a).1
  have sm := Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ (q a))
  rw [sum] at sm
  change (∑ d ∈ Finset.univ.filter (fun d => q d = q a), longCharge r d) ≤ _ at sm
  have eq : Finset.univ.filter (fun d => q d = q a) = boundaryDarts r a := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_boundaryDarts]
    exact ⟨fun h => Quotient.exact h.symm,fun h => (Quotient.sound h).symm⟩
  rw [eq] at sm
  exact le_trans (Finset.sum_le_sum (fun e em => by
    have same := (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm
    simp [longCharge,same,hit])) sm

theorem thin_at_small_charge (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (shape : faceSize r a = 40 ∨ faceSize r a = 41) (cap :
    ∑ e ∈ boundaryDarts r a, (curvature r e.fst - 2/209 + gapCredit r e) ≤ 1/105) :
    faceVector r a.fst ≠ [3,3,faceSize r a] ∧ faceVector r a.fst ≠ [3,5,faceSize r a] := by
  classical

  let p := faceSuccessor r
  let S := boundaryDarts r a
  let A := S.filter fun e => faceSize r e.symm = 7
  let H := A.filter fun e => p (p e) ∈ A
  have sz (e : G.Dart) (em : e ∈ S) : faceSize r e = faceSize r a :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm
  have gpay (e : G.Dart) (em : e ∈ H) : gapCredit r e = 5/42-2/209 := by
    obtain ⟨m,m'⟩ := Finset.mem_filter.mp em
    obtain ⟨sm,s7⟩ := Finset.mem_filter.mp m
    have pm : p e ∈ S := (mem_boundaryDarts r).mpr ((mem_boundaryDarts r).mp sm).apply_right
    have cap : faceSize r (p e) = 40 ∨ faceSize r (p e) = 41 := by rwa [sz _ pm]
    exact OMA.Ghidelli.MediumFace.ElevenFinalLong.gap_payout r hp hr hf hk e cap s7 (Finset.mem_filter.mp m').2
  have sub : H ⊆ S := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have budget : H.card * (5/42-2/209 : ℚ) ≤ ∑ e ∈ S, gapCredit r e := by
    calc
      _ = ∑ _ ∈ H, (5/42-2/209 : ℚ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ = ∑ e ∈ H, gapCredit r e := Finset.sum_congr rfl fun e h => (gpay e h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => OMA.Ghidelli.MediumFace.ElevenFinalLong.gpos r e)
  have base := cap
  rw [Finset.sum_add_distrib] at base
  have patch := patch_charge_eq r hp hr hf hk a shape
  have nz : (∑ d ∈ S, (curvature r d.fst - 2/209)) + H.card * (5/42-2/209 : ℚ) ≤ 1/105 :=
    le_trans (add_le_add_right budget _) base
  have small := small_patch_shape r hp hr hf hk a shape (le_of_eq_of_le patch nz)
  have marks := small.1
  let N := faceSize r a
  let poor (e : G.Dart) := faceVector r e.fst = [3,7,N]
  let base (e : G.Dart) := (N:ℚ)⁻¹ - (if poor e then 1/42 else 0)
  let resid (e : G.Dart) := curvature r e.fst - base e + gapCredit r e
  have sz (e : G.Dart) (em : e ∈ S) : faceSize r e = N :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm
  have low (e : G.Dart) (em : e ∈ S) : base e ≤ curvature r e.fst := by
    have shape : faceSize r e = 40 ∨ faceSize r e = 41 := by rw [sz _ em]; exact shape
    simpa only [sz _ em,base,poor] using lower_corner r hf hp.2.1 hk e shape
  have count := twice_heptagon_edges r hp hr hf hk a shape
  rw [marks] at count
  have num : (S.filter poor).card = 26 := count
  have card : S.card = N := card_boundaryDarts r a
  have totalBase : ∑ e ∈ S, base e = 1 - (13:ℚ)/21 := by
    have cnt : (∑ e ∈ S, if poor e then (1/42:ℚ) else 0) = (26:ℚ) * (1/42) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,num]; norm_num
    simp only [base,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card,cnt]
    rw [mul_inv_cancel₀ (by exact_mod_cast (by change faceSize r a ≠ 0; omega : N ≠ 0))]
    norm_num
  have left (e : G.Dart) (em : e ∈ S) : resid e < 1/40 := by
    have pt := Finset.single_le_sum (s := S) (f := resid)
      (fun d h => add_nonneg (sub_nonneg.mpr (low d h)) (OMA.Ghidelli.MediumFace.ElevenFinalLong.gpos r d)) em
    change ∑ e ∈ S, (curvature r e.fst - 2/209 + gapCredit r e) ≤ 1/105 at cap
    simp only [resid,Finset.sum_add_distrib,Finset.sum_sub_distrib,totalBase] at pt
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card] at cap
    have lim : (N:ℚ) ≤ 41 := by exact_mod_cast (by change faceSize r a ≤ 41; omega : N ≤ 41)
    linarith only [pt,cap,lim]
  have pt := left a ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  have val := (faceVector_spec r a.fst hf).2.2.2
  dsimp only [resid,base,poor,N] at pt
  obtain s|s := shape
  all_goals
    simp only [s] at pt ⊢
    constructor <;> intro bad <;> simp only [bad] at val pt <;> norm_num at pt val <;> linarith [OMA.Ghidelli.MediumFace.ElevenFinalLong.gpos r a]

end OMA.Ghidelli.HeartSeed.Long

-- HeartSeedRefund
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace Classical
variable {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (noEleven : ∀ v, faceVector r v ≠ [3,3,4,11])
set_option maxRecDepth 4096 in
def forty (N : ℕ) : Prop := N = 40 ∨ N = 41

set_option maxRecDepth 4096 in
instance (N : ℕ) : Decidable (forty N) := inferInstanceAs (Decidable (_ ∨ _))

set_option maxRecDepth 4096 in
noncomputable def refund (e : G.Dart) : ℚ :=
  if forty (faceSize r e) then 0 else unusedTip r (gapTip r e)

set_option maxRecDepth 4096 in
private theorem refund_nn (e : G.Dart) : 0 ≤ refund r e := by
  unfold refund; split <;> first | rfl | exact unusedTip_nonneg r _

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem long_and_refund_cap : ∑ d, longCharge r d + ∑ d, refund r d ≤ 1/105 := by
  classical
  let p := faceSuccessor r
  let rev : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm,SimpleGraph.Dart.symm,SimpleGraph.Dart.symm_involutive,SimpleGraph.Dart.symm_involutive⟩
  have perm : (∑ d, unusedTip r (gapTip r d)) = ∑ d, unusedTip r d :=
    Equiv.sum_comp (((p.trans rev).trans p).trans p) _
  have both (d : G.Dart) : longCharge r d + refund r d =
      longPart (curvature r d.fst) (faceSize r d) + unusedTip r (gapTip r d) := by
    unfold longCharge refund longPart forty
    split_ifs with h
    · rw [gapCredit,if_pos (by omega)]
      simp [h]
    · simp [h]
  have le := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => both d)
  simp only [Finset.sum_add_distrib,perm] at le
  have nn := Finset.sum_nonneg (s := Finset.univ) (fun v _ =>
    (local_ledger r hr hf hp.2.1 hk (face_le_98_of_209_le r hp le_rfl hr he hf hk) v (noEleven v)).1)
  have cap := budget_cap r he
  have z := tip_budget r hr hf hp.2.1 hk
  have g := corner_gain_sum r
  have us := Finset.sum_nonneg (s := Finset.univ) (fun d _ => unspentSeven_nonneg r d)
  simp only [retained,Finset.sum_sub_distrib,Finset.sum_fiberwise,bill,netCorner,Finset.sum_add_distrib] at nn cap
  change 0 ≤ ∑ v, curvature r v - ∑ v, target (faceVector r v) -
    (∑ d, spend r d + _ - _ - _) at nn
  unfold rebate at z
  linarith only [le,nn,cap,z,g,us]

include hp hr he hf hk in
set_option maxRecDepth 4096 in
theorem no_fat_of_cap (lim₀ : ∑ d, longCharge r d + ∑ d, refund r d ≤ 1/105) (a : G.Dart) (h : forty (faceSize r a)) :
    faceVector r a.fst ≠ [3,3,faceSize r a] ∧ faceVector r a.fst ≠ [3,5,faceSize r a] := by
  apply Long.thin_at_small_charge r hp hr hf hk a h
  have localBound := Long.face_le_total r hp hr he hf hk a h
  linarith only [localBound,lim₀,Finset.sum_nonneg (s := Finset.univ) (fun d _ => refund_nn r d)]

include hp hr he hf hk in
set_option maxRecDepth 4096 in
private theorem charged_opposite (lim₀ : ∑ d, longCharge r d + ∑ d, refund r d ≤ 1/105) (e : G.Dart) (tri : faceSize r e = 3)
    (big : 1/85 ≤ unusedTip r e) : forty (side r (faceSuccessor r e)) := by
  let p := faceSuccessor r
  let b := p.symm (p e).symm
  have sz : faceSize r b = side r (p e) :=
    (faceSize_eq_of_sameCycle r (a := (p e).symm) Equiv.Perm.SameCycle.rfl.symm_apply_right).symm
  have lap := (Nonagon.orbit_cycle p e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,tri] at lap
  have close : p (p (p e)) = e := lap
  have gb : gapTip r b = e := by
    change p (p (p (p.symm (p e).symm)).symm) = e
    rwa [p.apply_symm_apply,SimpleGraph.Dart.symm_symm]
  by_contra h
  change ¬ forty (side r (p e)) at h
  have eq : refund r b = unusedTip r e := by simp only [refund,sz,h,if_false,gb]
  have nn := Finset.single_le_sum (fun d _ => refund_nn r d) (Finset.mem_univ b)
  rw [eq] at nn
  linarith only [lim₀,nn,big,(long_sum r hp hr he hf hk).1]

set_option maxRecDepth 4096 in
private theorem two_middle (v : Fin 209) (row : faceVector r v = [3,3,3,3,5])
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (hf : ∀ d, 3 ≤ faceSize r d) :
    ∃ e : G.Dart, e.fst = v ∧ faceSize r (r.symm e) = 3 ∧ faceSize r e = 3 ∧
      faceSize r (r e) = 3 ∧ faceSize r (r (r e)) = 3 := by
  obtain ⟨d,dv,five⟩ := (mem_faceVector_iff r v 5).mp (by simp [row])
  let V := Finset.univ.filter (fun e : G.Dart => e.fst = v)
  have dm : d ∈ V := by simp [V,dv]
  have orbit := Nonagon.orbit_cycle r d V (fun e => by simp [V,hr,dv,eq_comm])
  have len := (faceVector_spec r v hf).2.2.1
  rw [row] at len
  have card : V.card = 5 := by simpa [V,G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,
    ←Nat.card_eq_fintype_card] using len.symm
  have entries (i : ℕ) (hi : i ∈ [1,2,3,4]) : faceSize r ((r^i) d) = 3 := by
    have ei := orbit.1.mapsTo.iterate i dm
    have ev : ((r^i) d).fst = v := (Finset.mem_filter.mp ei).2
    have diff : ((r^i) d) ≠ d := by
      intro h
      have h' := (orbit.pow_apply_eq dm).mp h
      rw [card] at h'
      simp at hi; omega
    have count : ((faceVector r v).count 5) = (V.filter fun e => 5 = faceSize r e).card := by
      change (((V.val.map (faceSize r)).sort (· ≤ ·)).count 5) = _
      rw [←Multiset.coe_count,Multiset.sort_eq,Multiset.count_map]
      rfl
    have no : faceSize r ((r^i) d) ≠ 5 := by
      intro bad
      have pair : ({(r^i) d,d} : Finset G.Dart) ⊆ V.filter (fun e => 5 = faceSize r e) := by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨ei,bad.symm⟩
        · exact Finset.mem_filter.mpr ⟨dm,five.symm⟩
      have le := Finset.card_le_card pair
      rw [←count,row] at le
      simp [diff] at le
    have mem := (mem_faceVector_iff r v _).mpr ⟨(r^i) d,ev,rfl⟩
    rw [row] at mem
    simpa [no] using mem
  have ev : ((r^2) d).fst = v := (Finset.mem_filter.mp (orbit.1.mapsTo.iterate 2 dm)).2
  refine ⟨(r^2) d,ev,?_,entries 2 (by decide),?_,?_⟩
  · simpa [pow_two,Equiv.Perm.mul_apply] using entries 1 (by decide)
  · exact entries 3 (by decide)
  · exact entries 4 (by decide)

include hp hr he hf hk in
set_option maxRecDepth 4096 in
theorem no_four_of_cap (lim₀ : ∑ d, longCharge r d + ∑ d, refund r d ≤ 1/105) (v : Fin 209) : faceVector r v ≠ [3,3,3,3,5] := by
  intro row
  obtain ⟨e,ev,pre,tri,tri',end3⟩ := two_middle r v row hr hf
  let p := faceSuccessor r
  have rot (d : G.Dart) : (r d).fst = d.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have force (d : G.Dart) (dv : d.fst = v) (a : faceSize r (r.symm d) = 3)
      (b : faceSize r d = 3) (c : faceSize r (r d) = 3) : forty (side r (p d)) := by
    apply charged_opposite r hp hr he hf hk lim₀ d b
    unfold unusedTip
    have nn : 0 ≤ unusedSpecial r d := by unfold unusedSpecial; split <;> simp
    have eq : extra (faceVector r d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d)) = 1/85 := by
      simp [dv,row,a,b,c,extra]
    linarith only [eq,nn]
  have h₁ := force e ev pre tri tri'
  have h₂ := force (r e) ((rot e).trans ev) (by rwa [r.symm_apply_apply]) tri' end3
  let u := e.symm
  let a := r (p e)
  let b := (p (r e)).symm
  have same (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have f : p u = r e := congrArg r e.symm_symm
  have us : faceSize r u = 3 := by rw [←same,f,tri']
  have lap := (Nonagon.orbit_cycle p u _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,us] at lap
  have rb : r b = u := by change p (p (r e)) = u; rw [←f]; exact lap
  have asize : faceSize r a = side r (p e) := by
    simpa only [side,show p (p e).symm = a from congrArg r (p e).symm_symm] using same (p e).symm
  have ha : forty (faceSize r a) := asize ▸ h₁
  have hb : forty (faceSize r b) := h₂
  have base : a.fst = b.fst := by
    calc
      a.fst = (p e).fst := rot _
      _ = u.fst := rot _
      _ = b.fst := rb ▸ rot b
  have eq : a = b := congrArg Subtype.val (largeDart_injective r hf hp.2.1 hk
    (a₁ := ⟨a,by unfold forty at ha; omega⟩) (a₂ := ⟨b,by unfold forty at hb; omega⟩) base)
  have close : (r^3) u = u := by change r a = u; rwa [eq]
  let V := Finset.univ.filter (fun d : G.Dart => d.fst = u.fst)
  have orb := Nonagon.orbit_cycle r u V (fun d => by simp [V,hr,eq_comm])
  have dvd := (orb.pow_apply_eq (by simp [V] : u ∈ V)).mp close
  have card : V.card = Nat.card (G.neighborSet u.fst) := by
    simp [V,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have al : a.fst = u.fst := base.trans ((rot b).symm.trans (congrArg (fun d : G.Dart => d.fst) rb))
  have len := (faceVector_spec r a.fst hf).2.2.1
  rw [al,←card] at len
  have bound := Nat.le_of_dvd (by decide : 0 < 3) dvd
  have dg := hp.2.1 u.fst
  rw [←card] at dg
  have length3 : (faceVector r a.fst).length = 3 := by rw [al]; omega
  have prev : faceSize r (r.symm a) = 3 := by change faceSize r (r.symm (r (p e))) = 3; rw [r.symm_apply_apply,same,tri]
  have next : faceSize r (r a) = 3 := by rw [eq,rb,us]
  obtain ⟨back,front⟩ := Nonagon.corner r hr hp.2.1 a
  rw [prev] at back front
  rw [next] at front
  obtain ⟨t,mem,m,_,vec,_⟩ := vertex_row r hf a.fst (hp.2.1 _) (hk _)
  have inc := (mem_faceVector_iff r _ _).mpr ⟨a,rfl,rfl⟩
  rw [vec,List.mem_append,List.mem_singleton] at inc
  have sm : ∀ t ∈ faceRows, ∀ i ∈ t.initial, i < 40 := by decide
  have am : faceSize r a = m := inc.resolve_left (fun h => by have := sm _ mem _ h; unfold forty at ha; omega)
  have table : ∀ t ∈ faceRows, ∀ m ∈ [40,41], (t.initial ++ [m]).length = 3 →
      3 ∈ ((t.initial ++ [m]).erase m).erase 3 → t.initial = [3,3] := by decide
  rw [vec,am] at front
  have tm := table t mem m (by simpa [forty,am] using ha) (vec ▸ length3) front
  exact (no_fat_of_cap r hp hr he hf hk lim₀ a ha).1 (by rw [vec,tm,am]; rfl)

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem no_fat_corner (a : G.Dart) (h : forty (faceSize r a)) :
    faceVector r a.fst ≠ [3,3,faceSize r a] ∧ faceVector r a.fst ≠ [3,5,faceSize r a] :=
  no_fat_of_cap r hp hr he hf hk (long_and_refund_cap r hp hr he hf hk noEleven) a h

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem no_four_triangles_five (v : Fin 209) : faceVector r v ≠ [3,3,3,3,5] :=
  no_four_of_cap r hp hr he hf hk (long_and_refund_cap r hp hr he hf hk noEleven) v

end OMA.Ghidelli.HeartSeed

-- HeartSeedPentagon
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace FaceTransfers Classical
set_option maxRecDepth 4096 in
private def pentRate : Rule := { five with toll :=
    ![![0,7097,10723,1853],![7097,23760,-5940,2930],![10723,-5940,23760,14890],![1853,2930,14890,6020]] }

set_option maxRecDepth 4096 in
private def largeRate : Rule where
  size := 19
  label | 3 => 1 | 4 => 2 | 5 => 3 | _ => 0
  toll := ![![0,0,7984,8982],![0,0,8982,7984],![7984,8982,17964,-998],![8982,7984,-998,17964]]
  rebate := 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem rate_valid : pentRate.Valid ∧ largeRate.Valid := by
  constructor
  · apply OMA.Ghidelli.FaceTransfers.Rule.certify pentRate (OMA.Ghidelli.FaceTransfers.Rule.Steps.join OMA.Ghidelli.FaceTransfers.fourSteps OMA.Ghidelli.FaceTransfers.Rule.Steps.one) rfl; decide +kernel
  · apply OMA.Ghidelli.FaceTransfers.Rule.certify largeRate (OMA.Ghidelli.FaceTransfers.Rule.Steps.join (OMA.Ghidelli.FaceTransfers.Rule.Steps.join OMA.Ghidelli.FaceTransfers.eightSteps OMA.Ghidelli.FaceTransfers.eightSteps) (OMA.Ghidelli.FaceTransfers.Rule.Steps.join OMA.Ghidelli.FaceTransfers.twoSteps OMA.Ghidelli.FaceTransfers.Rule.Steps.one)) rfl
    decide +kernel

set_option maxRecDepth 4096 in
private def revisedRates (a x b : ℕ) : ℚ :=
  (pentRate.share a x b + largeRate.share a x b) * (1260/1000000) -
    (five.share a x b + nineteen.share a x b)

set_option maxRecDepth 4096 in
def crosses (l : List ℕ) (a x b : ℕ) : Prop :=
  x = 5 ∧ (a ∈ [3,6,7] ∨ b ∈ [3,6,7]) ∧ l ≠ [5,6,7] ∧ l ≠ [3,3,5,7]

set_option maxRecDepth 4096 in
private instance (l : List ℕ) (a x b : ℕ) : Decidable (crosses l a x b) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 4096 in
private def price (l : List ℕ) (a x b : ℕ) : ℚ := if crosses l a x b then 1/105+1/1000000 else 0

set_option maxRecDepth 4096 in
private def debit (l : List ℕ) (K : ℚ) (a x b : ℕ) :=
  cornerSpend l K a x b + longPart K x + revisedRates a x b + price l a x b

set_option maxRecDepth 4096 in
private def test (t : FaceRow) := (List.range 99).all fun m =>
  let l := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  if l.Pairwise (· ≤ ·) ∧ 3 ≤ m ∧ 0 < K ∧ l ≠ [3,3,4,11] ∧ l ≠ [3,3,3,3,5] ∧
      (forty m → l ≠ [3,5,m]) then
    l.permutations'.all fun w => decide (OMA.Ghidelli.Collar.ringSum (debit l K) w ≤ K - 1/105)
  else true

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_1 : test ⟨[3, 3], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_2 : test ⟨[3, 4], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_3 : test ⟨[3, 5], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_4 : test ⟨[3, 6], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_5 : test ⟨[3, 7], some 41, some 30⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_6 : test ⟨[3, 8], some 23, some 20⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_7 : test ⟨[3, 9], some 17, some 16⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_8 : test ⟨[3, 10], some 14, some 14⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_9 : test ⟨[3, 11], some 13, some 12⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_10 : test ⟨[4, 4], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_11 : test ⟨[4, 5], some 19, some 17⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_12 : test ⟨[4, 6], some 11, some 11⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_13 : test ⟨[4, 7], some 9, some 9⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_14 : test ⟨[5, 5], some 9, some 10⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_15 : test ⟨[5, 6], some 7, some 7⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_16 : test ⟨[3, 3, 3], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_17 : test ⟨[3, 3, 4], some 11, some 11⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_18 : test ⟨[3, 3, 5], some 7, some 7⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_19 : test ⟨[3, 4, 4], some 5, some 6⟩ = true := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem debit_checked_20 : test ⟨[3, 3, 3, 3], some 5, some 6⟩ = true := by decide +kernel

private theorem debit_checked : faceRows.all test = true := by
  simp only [faceRows,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨debit_checked_1, debit_checked_2, debit_checked_3, debit_checked_4, debit_checked_5, debit_checked_6, debit_checked_7, debit_checked_8, debit_checked_9, debit_checked_10, debit_checked_11, debit_checked_12, debit_checked_13, debit_checked_14, debit_checked_15, debit_checked_16, debit_checked_17, debit_checked_18, debit_checked_19, debit_checked_20⟩

variable {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (noEleven : ∀ v, faceVector r v ≠ [3,3,4,11])
set_option maxRecDepth 4096 in
private noncomputable def revised (e : G.Dart) := revisedRates (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))

set_option maxRecDepth 4096 in
private noncomputable def crossingPrice (e : G.Dart) := price (faceVector r e.fst) (faceSize r (r.symm e)) (faceSize r e) (faceSize r (r e))

set_option maxRecDepth 4096 in
private theorem revised_nonneg : 0 ≤ ∑ d, FaceTransfers.charge r d + ∑ d, revised r d := by
  have valid₉ := nine.nonneg r OMA.Ghidelli.FaceTransfers.valid.2.1 (by decide)
  have valid₁₁ := eleven.nonneg r OMA.Ghidelli.FaceTransfers.valid.2.2.1 (by decide)
  have valid₁₃ := thirteen.nonneg r OMA.Ghidelli.FaceTransfers.valid.2.2.2.1 (by decide)
  have p := pentRate.nonneg r rate_valid.1 (by decide)
  have q := largeRate.nonneg r rate_valid.2 (by decide)
  change 0 ≤ ∑ d, ((five.charge r d + nine.charge r d) + eleven.charge r d + thirteen.charge r d + nineteen.charge r d) +
    ∑ d, ((pentRate.charge r d + largeRate.charge r d) * (1260/1000000) - (five.charge r d + nineteen.charge r d))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul]
  linarith only [valid₉,valid₁₁,valid₁₃,p,q]

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
private theorem local_debit (v : Fin 209) :
    ∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (spend r e +
      longPart (curvature r e.fst) (faceSize r e) + revised r e + crossingPrice r e) ≤ curvature r v - 1/105 := by
  obtain ⟨t,ht,m,hm,vec,K⟩ := vertex_row r hf v (hp.2.1 v) (hk v)
  obtain ⟨d,dv,sz⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  have bound := face_le_98_of_209_le r hp le_rfl hr he hf hk d
  have ord := (faceVector_spec r v hf).1
  have noFat (h : forty m) : faceVector r v ≠ [3,5,m] := by
    simpa only [dv,sz] using (no_fat_corner r hp hr he hf hk noEleven d (sz ▸ h)).2
  obtain ⟨w,perm,cost⟩ := OMA.Ghidelli.Collar.cyclic_sum r hr hp.2.1 v (debit (faceVector r v) (curvature r v)) id
  simp only [List.map_id] at perm
  simp only [id_eq] at cost
  have ck := List.all_eq_true.mp debit_checked t ht
  unfold test at ck
  have a := List.all_eq_true.mp ck m (List.mem_range.mpr (by omega))
  rw [←vec,←K,if_pos ⟨ord,hm,hk v,noEleven v,no_four_triangles_five r hp hr he hf hk noEleven v,noFat⟩] at a
  have b := of_decide_eq_true (List.all_eq_true.mp a w (List.mem_permutations'.mpr perm))
  rw [←cost] at b
  apply le_trans (Finset.sum_le_sum (fun e em => ?_)) b
  simp only [spend,debit,crossingPrice,revised,(Finset.mem_filter.mp em).2,le_rfl]

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
private theorem no_crossing (d : G.Dart) : ¬ crosses (faceVector r d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d)) := by
  intro bad
  have localBills := Finset.sum_le_sum (s := Finset.univ) (fun v _ => local_debit r hp hr he hf hk noEleven v)
  rw [Finset.sum_fiberwise,Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at localBills
  simp only [Finset.sum_add_distrib] at localBills
  have total := payments_before_rebate r hr hf hp.2.1 hk
  have nn := revised_nonneg r
  have ls := (long_sum r hp hr he hf hk).1
  have high := Finset.single_le_sum (s := Finset.univ) (f := crossingPrice r)
    (fun d _ => by unfold crossingPrice price; split <;> norm_num) (Finset.mem_univ d)
  rw [crossingPrice,price,if_pos bad] at high
  let p := faceSuccessor r
  let rev : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm,SimpleGraph.Dart.symm,SimpleGraph.Dart.symm_involutive,SimpleGraph.Dart.symm_involutive⟩
  have perm : (∑ e, unusedTip r (gapTip r e)) = ∑ e, unusedTip r e := Equiv.sum_comp (((p.trans rev).trans p).trans p) _
  have le := Finset.sum_le_sum (s := Finset.univ) (fun e _ => show
      longCharge r e ≤ longPart (curvature r e.fst) (faceSize r e) + unusedTip r (gapTip r e) by
    unfold longCharge longPart
    split_ifs with h
    · rw [gapCredit,if_pos (by omega)]
    · simpa using unusedTip_nonneg r (gapTip r e))
  rw [Finset.sum_add_distrib,perm] at le
  have us := Finset.sum_nonneg (s := Finset.univ) (fun d _ => unspentSeven_nonneg r d)
  have ms := Finset.sum_nonneg (s := Finset.univ) (fun d _ => mediumGain_nonneg r d)
  linarith only [high,total,localBills,nn,ls,le,us,ms]

include hp hr in
set_option maxRecDepth 4096 in
theorem pentagon_pure_of_no_crossing
    (noCross : ∀ d : G.Dart, ¬ crosses (faceVector r d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))) :
    Heart.PentagonPure r := by
  intro a sz first d dm
  let p := faceSuccessor r
  have rot (x : G.Dart) : (r x).fst = x.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have same (x : G.Dart) : faceSize r (p x) = faceSize r x :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have step (x : G.Dart) (h5 : faceSize r x = 5) (diamond : Diamond (faceVector r x.fst)) :
      Diamond (faceVector r (p x).fst) := by
    have pair := (Nonagon.corner r hr hp.2.1 x).2
    rw [h5] at pair
    have mem := List.mem_of_mem_erase pair
    have s : faceSize r (r x) ∈ [3,6,7] := by
      rcases diamond with h|h <;> rw [h] at mem <;> simp at mem ⊢ <;> omega
    have opp : faceSize r (r x) = side r x := by
      simpa only [side,show p x.symm = r x from congrArg r x.symm_symm] using same x.symm
    have prev : r.symm (p x) = x.symm := r.symm_apply_apply _
    by_contra nd
    apply noCross (p x)
    exact ⟨(same _).trans h5,Or.inl (by simpa only [prev,opp,side] using s),
      fun h => nd (Or.inl h),fun h => nd (Or.inr h)⟩
  have orbit := Nonagon.orbit_cycle p a (boundaryDarts r a) (fun _ => mem_boundaryDarts r)
  obtain ⟨k,hk₀,eq⟩ := orbit.exists_pow_eq ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl) dm
  rw [←eq]
  clear eq hk₀
  induction k with
  | zero => simpa using first
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    apply step _ _ ih
    exact (faceSize_eq_of_sameCycle r (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)).symm.trans sz

include hp hr he hf hk noEleven in
set_option maxRecDepth 4096 in
theorem pentagon_pure_of_209_without_eleven : Heart.PentagonPure r := by
  exact pentagon_pure_of_no_crossing r hp hr (no_crossing r hp hr he hf hk noEleven)

end OMA.Ghidelli.HeartSeed

-- HeartSeedMain
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Heart
variable {G : SimpleGraph (Fin 209)} (hp : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
include hp hr he hf hk in
theorem closed_chain_of_209_without_eleven (noEleven : ∀ v, faceVector r v ≠ [3,3,4,11]) :
    ∃ x : G.Dart, ∀ d ∈ chainMarks r x, Marked r d :=
  chain_of_local_rules r hr hf hp.2.1 hk
    (pentagon_pure_of_209_without_eleven r hp hr he hf hk noEleven)
    (triangle_exclusions_of_209_without_eleven r hp hr he hf hk noEleven)
    (diamond_of_209_without_eleven r hp hr he hf hk noEleven)

end OMA.Ghidelli.HeartSeed

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1.H1 := by
  intro G hp r hr he hf hk vec p move marked hn
  exact OMA.Ghidelli.HeartSeed.closed_chain_of_209_without_eleven hp r hr he hf hk hn
