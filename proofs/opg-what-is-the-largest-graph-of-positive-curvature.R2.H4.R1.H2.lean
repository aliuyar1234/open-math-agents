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

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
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

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
end OMA.Ghidelli.FaceTransfers

-- MediumBudget
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
def extra (l : List ℕ) (prev x next : ℕ) : ℚ :=
  if x ≠ 3 then 0
  else if l = [3,6,7] then 1/15
  else if l = [3,3,7] ∨ (prev = 3 ∧ next = 3 ∧ l.all (· ≤ 5)) then 1/85
  else 0

theorem extra_nonneg (l : List ℕ) (prev x next : ℕ) : 0 ≤ extra l prev x next := by
  unfold extra; split_ifs <;> norm_num

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
end OMA.Ghidelli.MediumFace

-- MediumFaceBound
namespace OMA.Ghidelli.MediumFace
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def unusedSpecial (d : G.Dart) : ℚ :=
  if faceSize r d = 3 ∧ 40 ≤ side r ((faceSuccessor r) d) ∧
      Bad (faceSize r (r.symm d)) ∧ Bad (side r d) then
    max 0 (special (faceVector r d.fst) (curvature r d.fst)) else 0

noncomputable def unusedTip (d : G.Dart) : ℚ :=
  unusedSpecial r d + extra (faceVector r d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))

theorem unusedTip_nonneg (d : G.Dart) : 0 ≤ unusedTip r d := by
  apply add_nonneg _ (extra_nonneg ..)
  unfold unusedSpecial; split <;> simp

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
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def unspentSeven (d : G.Dart) : ℚ :=
  if faceVector r d.fst = [3,7,7] ∧ faceSize r d = 3 ∧ side r ((faceSuccessor r) d) = 5 ∧
      faceSize r (r.symm d) = 7 ∧ faceSize r (r d) = 7 then 5/42-2/209 else 0

theorem unspentSeven_nonneg (d : G.Dart) : 0 ≤ unspentSeven r d := by unfold unspentSeven; split <;> norm_num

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

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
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

set_option maxRecDepth 4096 in
def shortBad : List (List ℕ) := [[3,3,7],[3,3,3,7],[3,3,4,7]]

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

end OMA.Ghidelli.HeartSeed

-- HeartSeedPentagon
namespace OMA.Ghidelli.HeartSeed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace FaceTransfers Classical
set_option maxRecDepth 4096 in
def crosses (l : List ℕ) (a x b : ℕ) : Prop :=
  x = 5 ∧ (a ∈ [3,6,7] ∨ b ∈ [3,6,7]) ∧ l ≠ [5,6,7] ∧ l ≠ [3,3,5,7]

variable {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (noEleven : ∀ v, faceVector r v ≠ [3,3,4,11])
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

end OMA.Ghidelli.HeartSeed

-- ElevenFinalBandData
namespace OMA.Ghidelli.ElevenFinal.Band
abbrev W := List ℕ

def centers : List W := [[11,3,3,4],[11,3,4,3],[11,3,11],[11,3,12],[11,3,13],[11,4,3,3],[11,4,6],[11,6,4],[11,11,3],[11,12,3],[11,13,3]]

def entrance : W → List W
  | [11,3,3,4] => [[4,3,3],[4,3,3,3],[4,3,3,3,3],[4,3,3,4],[4,3,3,5],[4,3,3,6],[4,3,3,7],[4,3,3,8],[4,3,3,9],[4,3,3,10],[4,3,3,11],[4,3,4],[4,3,4,3],[4,3,4,4],[4,3,4,5],[4,3,5],[4,3,5,3],[4,3,5,4],[4,3,6],[4,3,6,3],[4,3,7],[4,3,7,3],[4,3,8],[4,3,8,3],[4,3,9],[4,3,9,3],[4,3,10],[4,3,10,3],[4,3,11],[4,3,11,3],[4,3,12],[4,3,13],[4,3,14]]
  | [11,3,4,3] => [[3,4,3],[3,4,3,3],[3,4,3,3,3],[3,4,3,4],[3,4,3,5],[3,4,3,6],[3,4,3,7],[3,4,3,8],[3,4,3,9],[3,4,3,10],[3,4,3,11],[3,4,4],[3,4,4,3],[3,4,4,4],[3,4,4,5],[3,4,5],[3,4,5,3],[3,4,5,4],[3,4,6],[3,4,6,3],[3,4,7],[3,4,7,3],[3,4,8],[3,4,8,3],[3,4,9],[3,4,9,3],[3,4,10],[3,4,10,3],[3,4,11],[3,4,11,3],[3,4,12],[3,4,13],[3,4,14]]
  | [11,3,11] => [[11,3,3],[11,3,3,3],[11,3,3,4],[11,3,4],[11,3,4,3],[11,3,5],[11,3,6],[11,3,7],[11,3,8],[11,3,9],[11,3,10],[11,3,11],[11,3,12],[11,3,13]]
  | [11,3,12] => [[12,3,3],[12,3,3,3],[12,3,4],[12,3,5],[12,3,6],[12,3,7],[12,3,8],[12,3,9],[12,3,10],[12,3,11]]
  | [11,3,13] => [[13,3,3],[13,3,3,3],[13,3,4],[13,3,5],[13,3,6],[13,3,7],[13,3,8],[13,3,9],[13,3,10],[13,3,11]]
  | [11,4,3,3] => [[3,3,3],[3,3,3,3],[3,3,3,3,3],[3,3,3,3,4],[3,3,3,3,5],[3,3,3,4],[3,3,3,4,3],[3,3,3,5],[3,3,3,5,3],[3,3,3,6],[3,3,3,7],[3,3,3,8],[3,3,3,9],[3,3,3,10],[3,3,3,11],[3,3,3,12],[3,3,3,13],[3,3,3,14],[3,3,4],[3,3,4,3],[3,3,4,3,3],[3,3,4,4],[3,3,4,5],[3,3,4,6],[3,3,4,7],[3,3,4,8],[3,3,4,9],[3,3,4,10],[3,3,4,11],[3,3,5],[3,3,5,3],[3,3,5,3,3],[3,3,5,4],[3,3,5,5],[3,3,5,6],[3,3,5,7],[3,3,6],[3,3,6,3],[3,3,6,4],[3,3,6,5],[3,3,7],[3,3,7,3],[3,3,7,4],[3,3,7,5],[3,3,8],[3,3,8,3],[3,3,8,4],[3,3,9],[3,3,9,3],[3,3,9,4],[3,3,10],[3,3,10,3],[3,3,10,4],[3,3,11],[3,3,11,3],[3,3,11,4],[3,3,12],[3,3,12,3],[3,3,13],[3,3,13,3],[3,3,14],[3,3,14,3]]
  | [11,4,6] => [[6,4,3],[6,4,3,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7],[6,4,8],[6,4,9],[6,4,10],[6,4,11]]
  | [11,6,4] => [[4,6,3],[4,6,3,3],[4,6,4],[4,6,5],[4,6,6],[4,6,7],[4,6,8],[4,6,9],[4,6,10],[4,6,11]]
  | [11,11,3] => [[3,11,3],[3,11,3,3],[3,11,3,4],[3,11,4],[3,11,4,3],[3,11,5],[3,11,6],[3,11,7],[3,11,8],[3,11,9],[3,11,10],[3,11,11],[3,11,12],[3,11,13]]
  | [11,12,3] => [[3,12,3],[3,12,3,3],[3,12,4],[3,12,5],[3,12,6],[3,12,7],[3,12,8],[3,12,9],[3,12,10],[3,12,11]]
  | [11,13,3] => [[3,13,3],[3,13,3,3],[3,13,4],[3,13,5],[3,13,6],[3,13,7],[3,13,8],[3,13,9],[3,13,10],[3,13,11]]
  | _ => []

def entranceId : W → W → ℕ
  | [11,3,3,4], [4,3,3,4] => 30
  | [11,3,3,4], [4,3,3,6] => 47
  | [11,3,3,4], [4,3,3,7] => 47
  | [11,3,3,4], [4,3,3,8] => 23
  | [11,3,3,4], [4,3,3,9] => 43
  | [11,3,3,4], [4,3,3,10] => 43
  | [11,3,3,4], [4,3,3,11] => 43
  | [11,3,3,4], [4,3,4] => 23
  | [11,3,3,4], [4,3,4,3] => 48
  | [11,3,3,4], [4,3,4,4] => 23
  | [11,3,3,4], [4,3,4,5] => 44
  | [11,3,3,4], [4,3,5] => 27
  | [11,3,3,4], [4,3,5,4] => 43
  | [11,3,3,4], [4,3,8] => 47
  | [11,3,3,4], [4,3,8,3] => 17
  | [11,3,3,4], [4,3,9] => 46
  | [11,3,3,4], [4,3,9,3] => 16
  | [11,3,3,4], [4,3,10] => 46
  | [11,3,3,4], [4,3,10,3] => 16
  | [11,3,3,4], [4,3,11] => 46
  | [11,3,3,4], [4,3,11,3] => 16
  | [11,3,3,4], [4,3,12] => 29
  | [11,3,3,4], [4,3,13] => 20
  | [11,3,3,4], [4,3,14] => 20
  | [11,3,3,4], _ => 0
  | [11,3,4,3], [3,4,6,3] => 15
  | [11,3,4,3], [3,4,7,3] => 15
  | [11,3,4,3], [3,4,8,3] => 12
  | [11,3,4,3], [3,4,9,3] => 12
  | [11,3,4,3], [3,4,10,3] => 12
  | [11,3,4,3], [3,4,11,3] => 12
  | [11,3,4,3], [3,4,12] => 45
  | [11,3,4,3], _ => 1
  | [11,3,11], [11,3,13] => 32
  | [11,3,11], _ => 2
  | [11,3,12], _ => 3
  | [11,3,13], [13,3,11] => 34
  | [11,3,13], _ => 4
  | [11,4,3,3], [3,3,3] => 38
  | [11,4,3,3], [3,3,3,3] => 38
  | [11,4,3,3], [3,3,3,3,3] => 38
  | [11,4,3,3], [3,3,3,4,3] => 25
  | [11,4,3,3], [3,3,3,5,3] => 38
  | [11,4,3,3], [3,3,3,11] => 49
  | [11,4,3,3], [3,3,3,12] => 28
  | [11,4,3,3], [3,3,3,13] => 22
  | [11,4,3,3], [3,3,4] => 50
  | [11,4,3,3], [3,3,4,3,3] => 25
  | [11,4,3,3], [3,3,4,4] => 50
  | [11,4,3,3], [3,3,4,11] => 35
  | [11,4,3,3], [3,3,5,3] => 38
  | [11,4,3,3], [3,3,5,3,3] => 38
  | [11,4,3,3], [3,3,6,3] => 37
  | [11,4,3,3], [3,3,6,4] => 13
  | [11,4,3,3], [3,3,7,3] => 37
  | [11,4,3,3], [3,3,7,4] => 13
  | [11,4,3,3], [3,3,8,3] => 18
  | [11,4,3,3], [3,3,8,4] => 26
  | [11,4,3,3], [3,3,9,3] => 19
  | [11,4,3,3], [3,3,9,4] => 14
  | [11,4,3,3], [3,3,10,3] => 19
  | [11,4,3,3], [3,3,10,4] => 14
  | [11,4,3,3], [3,3,11,3] => 19
  | [11,4,3,3], [3,3,11,4] => 14
  | [11,4,3,3], [3,3,12] => 24
  | [11,4,3,3], [3,3,12,3] => 36
  | [11,4,3,3], [3,3,13] => 22
  | [11,4,3,3], [3,3,13,3] => 21
  | [11,4,3,3], [3,3,14,3] => 21
  | [11,4,3,3], _ => 5
  | [11,4,6], [6,4,3] => 6
  | [11,4,6], [6,4,3,3] => 6
  | [11,4,6], [6,4,5] => 6
  | [11,4,6], [6,4,6] => 40
  | [11,4,6], [6,4,7] => 40
  | [11,4,6], [6,4,8] => 40
  | [11,4,6], _ => 42
  | [11,6,4], [4,6,3] => 7
  | [11,6,4], [4,6,3,3] => 7
  | [11,6,4], [4,6,5] => 7
  | [11,6,4], [4,6,6] => 41
  | [11,6,4], [4,6,7] => 41
  | [11,6,4], [4,6,8] => 41
  | [11,6,4], _ => 39
  | [11,11,3], [3,11,3,4] => 31
  | [11,11,3], [3,11,4] => 31
  | [11,11,3], _ => 8
  | [11,12,3], _ => 9
  | [11,13,3], [3,13,3] => 11
  | [11,13,3], [3,13,3,3] => 11
  | [11,13,3], [3,13,11] => 33
  | [11,13,3], _ => 10
  | _, _ => 0

def exit : W → List W
  | [11,3,3,4] => [[3,3,3],[3,3,3,3],[3,3,3,3,3],[3,3,3,3,4],[3,3,3,3,5],[3,3,3,4],[3,3,3,4,3],[3,3,3,5],[3,3,3,5,3],[3,3,3,6],[3,3,3,7],[3,3,3,8],[3,3,3,9],[3,3,3,10],[3,3,3,11],[3,3,3,12],[3,3,3,13],[3,3,3,14],[3,3,4],[3,3,4,3],[3,3,4,3,3],[3,3,4,4],[3,3,4,5],[3,3,4,6],[3,3,4,7],[3,3,4,8],[3,3,4,9],[3,3,4,10],[3,3,4,11],[3,3,5],[3,3,5,3],[3,3,5,3,3],[3,3,5,4],[3,3,5,5],[3,3,5,6],[3,3,5,7],[3,3,6],[3,3,6,3],[3,3,6,4],[3,3,6,5],[3,3,7],[3,3,7,3],[3,3,7,4],[3,3,7,5],[3,3,8],[3,3,8,3],[3,3,8,4],[3,3,9],[3,3,9,3],[3,3,9,4],[3,3,10],[3,3,10,3],[3,3,10,4],[3,3,11],[3,3,11,3],[3,3,11,4],[3,3,12],[3,3,12,3],[3,3,13],[3,3,13,3],[3,3,14],[3,3,14,3]]
  | [11,3,4,3] => [[4,3,3],[4,3,3,3],[4,3,3,3,3],[4,3,3,4],[4,3,3,5],[4,3,3,6],[4,3,3,7],[4,3,3,8],[4,3,3,9],[4,3,3,10],[4,3,3,11],[4,3,4],[4,3,4,3],[4,3,4,4],[4,3,4,5],[4,3,5],[4,3,5,3],[4,3,5,4],[4,3,6],[4,3,6,3],[4,3,7],[4,3,7,3],[4,3,8],[4,3,8,3],[4,3,9],[4,3,9,3],[4,3,10],[4,3,10,3],[4,3,11],[4,3,11,3],[4,3,12],[4,3,13],[4,3,14]]
  | [11,3,11] => [[11,3,3],[11,3,3,3],[11,3,3,4],[11,3,4],[11,3,4,3],[11,3,5],[11,3,6],[11,3,7],[11,3,8],[11,3,9],[11,3,10],[11,3,11],[11,3,12],[11,3,13]]
  | [11,3,12] => [[12,3,3],[12,3,3,3],[12,3,4],[12,3,5],[12,3,6],[12,3,7],[12,3,8],[12,3,9],[12,3,10],[12,3,11]]
  | [11,3,13] => [[13,3,3],[13,3,3,3],[13,3,4],[13,3,5],[13,3,6],[13,3,7],[13,3,8],[13,3,9],[13,3,10],[13,3,11]]
  | [11,4,3,3] => [[3,4,3],[3,4,3,3],[3,4,3,3,3],[3,4,3,4],[3,4,3,5],[3,4,3,6],[3,4,3,7],[3,4,3,8],[3,4,3,9],[3,4,3,10],[3,4,3,11],[3,4,4],[3,4,4,3],[3,4,4,4],[3,4,4,5],[3,4,5],[3,4,5,3],[3,4,5,4],[3,4,6],[3,4,6,3],[3,4,7],[3,4,7,3],[3,4,8],[3,4,8,3],[3,4,9],[3,4,9,3],[3,4,10],[3,4,10,3],[3,4,11],[3,4,11,3],[3,4,12],[3,4,13],[3,4,14]]
  | [11,4,6] => [[6,4,3],[6,4,3,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7],[6,4,8],[6,4,9],[6,4,10],[6,4,11]]
  | [11,6,4] => [[4,6,3],[4,6,3,3],[4,6,4],[4,6,5],[4,6,6],[4,6,7],[4,6,8],[4,6,9],[4,6,10],[4,6,11]]
  | [11,11,3] => [[3,11,3],[3,11,3,3],[3,11,3,4],[3,11,4],[3,11,4,3],[3,11,5],[3,11,6],[3,11,7],[3,11,8],[3,11,9],[3,11,10],[3,11,11],[3,11,12],[3,11,13]]
  | [11,12,3] => [[3,12,3],[3,12,3,3],[3,12,4],[3,12,5],[3,12,6],[3,12,7],[3,12,8],[3,12,9],[3,12,10],[3,12,11]]
  | [11,13,3] => [[3,13,3],[3,13,3,3],[3,13,4],[3,13,5],[3,13,6],[3,13,7],[3,13,8],[3,13,9],[3,13,10],[3,13,11]]
  | _ => []

def exitId : W → W → ℕ
  | [11,3,3,4], [3,3,3,3,4] => 34
  | [11,3,3,4], [3,3,3,4] => 34
  | [11,3,3,4], [3,3,3,6] => 0
  | [11,3,3,4], [3,3,3,7] => 0
  | [11,3,3,4], [3,3,3,8] => 18
  | [11,3,3,4], [3,3,3,9] => 17
  | [11,3,3,4], [3,3,3,10] => 17
  | [11,3,3,4], [3,3,3,11] => 17
  | [11,3,3,4], [3,3,3,12] => 25
  | [11,3,3,4], [3,3,3,13] => 19
  | [11,3,3,4], [3,3,3,14] => 19
  | [11,3,3,4], [3,3,4] => 34
  | [11,3,3,4], [3,3,4,4] => 34
  | [11,3,3,4], [3,3,4,6] => 0
  | [11,3,3,4], [3,3,4,7] => 0
  | [11,3,3,4], [3,3,4,8] => 18
  | [11,3,3,4], [3,3,4,9] => 17
  | [11,3,3,4], [3,3,4,10] => 17
  | [11,3,3,4], [3,3,4,11] => 17
  | [11,3,3,4], [3,3,5,4] => 34
  | [11,3,3,4], [3,3,5,6] => 0
  | [11,3,3,4], [3,3,5,7] => 0
  | [11,3,3,4], [3,3,6] => 0
  | [11,3,3,4], [3,3,6,4] => 34
  | [11,3,3,4], [3,3,7] => 0
  | [11,3,3,4], [3,3,7,4] => 34
  | [11,3,3,4], [3,3,8] => 18
  | [11,3,3,4], [3,3,8,4] => 34
  | [11,3,3,4], [3,3,9] => 17
  | [11,3,3,4], [3,3,9,4] => 34
  | [11,3,3,4], [3,3,10] => 17
  | [11,3,3,4], [3,3,10,4] => 34
  | [11,3,3,4], [3,3,11] => 17
  | [11,3,3,4], [3,3,11,4] => 34
  | [11,3,3,4], [3,3,12] => 25
  | [11,3,3,4], [3,3,13] => 19
  | [11,3,3,4], [3,3,14] => 19
  | [11,3,3,4], _ => 36
  | [11,3,4,3], [4,3,3,6] => 23
  | [11,3,4,3], [4,3,3,7] => 23
  | [11,3,4,3], [4,3,3,8] => 13
  | [11,3,4,3], [4,3,3,9] => 16
  | [11,3,4,3], [4,3,3,10] => 16
  | [11,3,4,3], [4,3,3,11] => 16
  | [11,3,4,3], [4,3,12] => 1
  | [11,3,4,3], [4,3,13] => 1
  | [11,3,4,3], [4,3,14] => 1
  | [11,3,4,3], _ => 12
  | [11,3,11], [11,3,13] => 27
  | [11,3,11], _ => 2
  | [11,3,12], _ => 3
  | [11,3,13], [13,3,11] => 29
  | [11,3,13], _ => 4
  | [11,4,3,3], [3,4,3,4] => 24
  | [11,4,3,3], [3,4,3,6] => 37
  | [11,4,3,3], [3,4,3,7] => 37
  | [11,4,3,3], [3,4,3,8] => 22
  | [11,4,3,3], [3,4,3,9] => 15
  | [11,4,3,3], [3,4,3,10] => 15
  | [11,4,3,3], [3,4,3,11] => 15
  | [11,4,3,3], [3,4,4] => 24
  | [11,4,3,3], [3,4,4,4] => 24
  | [11,4,3,3], [3,4,4,5] => 30
  | [11,4,3,3], [3,4,5,4] => 24
  | [11,4,3,3], [3,4,6] => 37
  | [11,4,3,3], [3,4,7] => 37
  | [11,4,3,3], [3,4,8] => 21
  | [11,4,3,3], [3,4,9] => 14
  | [11,4,3,3], [3,4,9,3] => 30
  | [11,4,3,3], [3,4,10] => 14
  | [11,4,3,3], [3,4,10,3] => 30
  | [11,4,3,3], [3,4,11] => 14
  | [11,4,3,3], [3,4,11,3] => 30
  | [11,4,3,3], [3,4,12] => 5
  | [11,4,3,3], [3,4,13] => 20
  | [11,4,3,3], [3,4,14] => 20
  | [11,4,3,3], _ => 35
  | [11,4,6], [6,4,3] => 6
  | [11,4,6], [6,4,3,3] => 6
  | [11,4,6], [6,4,5] => 6
  | [11,4,6], [6,4,6] => 32
  | [11,4,6], [6,4,7] => 32
  | [11,4,6], [6,4,8] => 32
  | [11,4,6], _ => 33
  | [11,6,4], [4,6,4] => 31
  | [11,6,4], [4,6,9] => 31
  | [11,6,4], [4,6,10] => 31
  | [11,6,4], [4,6,11] => 31
  | [11,6,4], _ => 7
  | [11,11,3], [3,11,3,4] => 26
  | [11,11,3], [3,11,4] => 26
  | [11,11,3], _ => 8
  | [11,12,3], _ => 9
  | [11,13,3], [3,13,3] => 11
  | [11,13,3], [3,13,3,3] => 11
  | [11,13,3], [3,13,11] => 28
  | [11,13,3], _ => 10
  | _, _ => 0

def outerSize (w : W) := w[w.length-1]!

private def insert (a : ℕ) : W → W
  | [] => [a]
  | b::l => if a ≤ b then a::b::l else b::insert a l

def sorted : W → W
  | [] => []
  | a::l => insert a (sorted l)

def triple (a b : ℕ) : Bool :=
  (a == 3 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7 || b == 8 || b == 9 || b == 10 || b == 11 || b == 12 || b == 13 || b == 14)) || (a == 4 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7 || b == 8 || b == 9 || b == 10 || b == 11 || b == 12 || b == 13 || b == 14)) || (a == 5 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7 || b == 8 || b == 9 || b == 10 || b == 11 || b == 12 || b == 13 || b == 14)) || (a == 6 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7 || b == 8 || b == 9 || b == 10 || b == 11)) || (a == 7 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7 || b == 8 || b == 9)) || (a == 8 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7)) || (a == 9 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7)) || (a == 10 && (b == 3 || b == 4 || b == 5 || b == 6)) || (a == 11 && (b == 3 || b == 4 || b == 5 || b == 6)) || (a == 12 && (b == 3 || b == 4 || b == 5)) || (a == 13 && (b == 3 || b == 4 || b == 5)) || (a == 14 && (b == 3 || b == 4 || b == 5))

def inner (c x y : W) : Bool :=
  if c.length = 3 then x == y else if x[1]! = 3 then x[2]! == outerSize y else triple x[2]! (outerSize y)

def across (x y : W) : Bool :=
  x[1]! == y[0]! && (if x[1]! = 3 then x.rotate 1 == y else if x[1]! = 4 then x[2]! == outerSize y else true)

def base (c : W) : ℤ :=
  if sorted c = [3,11,13] then 0 else if sorted c = [3,11,11] then 279 else -200

def feeType : W → ℕ → ℤ
  | [3,3,3,4], 3 => 1200
  | [3,3,3,9], 3 => 300
  | [3,3,3,10], 3 => 300
  | [3,3,3,11], 3 => 300
  | [3,3,3,12], 3 => 200
  | [3,3,4], 3 => 1100
  | [3,3,4,4], 3 => 1100
  | [3,3,4,5], 3 => 1200
  | [3,3,11], 3 => 500
  | [3,4,4], 3 => 700
  | [3,4,4,4], 3 => 700
  | [3,4,12], 3 => 900
  | [3,4,13], 3 => 1100
  | [3,3,4], 4 => 1100
  | [3,3,3,4], 4 => 1100
  | [3,3,4,4], 4 => 900
  | [3,3,4,5], 4 => 1100
  | [3,3,4,6], 4 => 1100
  | [3,3,4,7], 4 => 1100
  | [3,3,4,8], 4 => 200
  | [3,4,6], 4 => 1200
  | [3,4,4], 4 => 200
  | [3,4,4,4], 4 => 200
  | [3,4,5], 4 => 200
  | [4,5,6], 4 => 200
  | [3,4,7], 4 => 1200
  | [3,4,8], 4 => 1100
  | [3,4,9], 4 => 1100
  | [3,4,10], 4 => 1100
  | [3,4,11], 4 => 1100
  | [3,4,12], 4 => 200
  | _, _ => 0

def fee (w : W) (side : ℕ) : ℤ :=
  if sorted w = [3,3,3,3,4] then
    if w[side]! = 4 then 1100 else
    if w[side]! = 3 then
      if w[(side+1)%w.length]! = 4 ∨ w[(side+w.length-1)%w.length]! = 4 then 1125 else 200 else 0
  else feeType (sorted w) w[side]!

def extra (c x c' y : W) : ℤ :=
  if x[1]! = 13 then
    if sorted x = [3,11,13] ∧ sorted y = [3,11,13] then -722 else -242
  else if x[1]! = 3 then fee x 1 +
    (if sorted x = [3,4,4,5] ∧ c = [11,3,4,3] ∧ c' = [11,3,4,3] then 2300 else 0)
  else if x[1]! = 4 then fee x 1 + fee y 0 else 0

/-- Each numeral stores a matrix row. Column zero occupies the low 16 bits.
The stored unsigned entry is the integer weight plus 8192. -/
def A : Array ℕ := #[
  0x2fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f38,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa01f382fa02fa01f381f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa021172fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa0,
  0x1f382fa01f382fa02fa02fa02fa01f382fa02fa02fa02fa02fa01f382fa01f381f381f382fa02fa02fa02fa01f381f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa021172fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x1f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f381f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa01f382fa02fa01f381f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f381f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f381f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa01f382fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa01f382fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa0,
  0x2fa02fa01f382fa02fa02fa02fa01f382fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f381f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa01f382fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa021172fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa021172fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa0,
  0x1f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa01f382fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa01f382fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f382fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0]

def B : Array ℕ := #[
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0244c23842fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa0212c2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0200020002fa02fa021f42fa02fa02fa020002fa0,
  0x2fa02fa02fa02fa02fa023842fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020c82fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0244c2fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa021902fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa027d02fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa021902fa02fa02fa02fa02fa02fa02fa02fa02fa02514244c2fa02fa02fa02fa02fa02fa02fa02fa021902fa02fa02fa02fa02fa02fa02514,
  0x2fa02fa02fa02fa02fa02fa02fa02fa020002fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa0,
  0x244c2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa024652fa02fa02fa022bc2fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa028982fa02fa0244c2fa02fa02fa0244c2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa023842fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020c820002fa02fa02fa02fa02fa02fa02fa02fa0244c2fa02fa02fa02fa02fa02fa0244c,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0212c2fa02fa02fa02fa02fa02fa020002fa02fa02fa021f42fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa028982fa02fa02fa02fa02fa0244c2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa025142fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa0244c2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0219020c82fa02fa02fa02fa02fa02fa02fa02fa025142fa02fa02fa02fa02fa02fa02514,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa027082fa02fa02fa0200020c82fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa0244c2fa02fa020c82fa02fa02fa021902fa02fa02fa02fa02fa0244c23842fa02fa02fa02fa02fa02fa02fa02fa020c82fa02fa02fa02fa02fa02fa0244c,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01d2e2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa0244c2fa02fa020002fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa023842fa02fa02fa02fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa020002fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa0244c2fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa024b0,
  0x2fa02fa02fa02fa0244c2fa02fa020002fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa023842fa02fa02fa02fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa0,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa024b02fa02fa02fa0244c2fa0,
  0x2fa02fa027d025142fa02fa020c823842fa020c82fa023842fa02fa02fa02fa02fa02fa02fa02fa027082fa02fa021902fa02fa02fa021902fa02fa02fa02fa02fa02514244c2fa02fa02fa02fa02fa02fa02fa02fa021902fa02fa02fa02fa02fa02fa02514,
  0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020c82fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa020c8212c2fa02fa02fa02fa02fa02fa024652fa0,
  0x2fa02fa027d028fc2fa02fa02fa02fa02fa024b02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02514244c2fa02fa02fa02fa02fa02fa02fa02fa028982fa02fa02fa02fa02fa02fa02898]

def at2 (m : Array ℕ) (i j : ℕ) : ℤ :=
  ((m[i]! >>> (16 * j)) % 65536 : ℕ) - (8192 : ℤ)

private def inOK (c : W) := (entrance c).all fun x => (exit c).all fun y =>
  decide (inner c x y = true → at2 A (entranceId c x) (exitId c y) ≤ base c)

private def outOK (c : W) := (exit c).all fun y => centers.all fun c' => (entrance c').all fun z =>
  decide (across y z = true → at2 B (exitId c y) (entranceId c' z) ≤ extra c y c' z)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK0 : inOK [11,3,3,4] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK0 : outOK [11,3,3,4] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK1 : inOK [11,3,4,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK1 : outOK [11,3,4,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK2 : inOK [11,3,11] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK2 : outOK [11,3,11] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK3 : inOK [11,3,12] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK3 : outOK [11,3,12] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK4 : inOK [11,3,13] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK4 : outOK [11,3,13] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK5 : inOK [11,4,3,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK5 : outOK [11,4,3,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK6 : inOK [11,4,6] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK6 : outOK [11,4,6] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK7 : inOK [11,6,4] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK7 : outOK [11,6,4] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK8 : inOK [11,11,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK8 : outOK [11,11,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK9 : inOK [11,12,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK9 : outOK [11,12,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem inOK10 : inOK [11,13,3] = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem outOK10 : outOK [11,13,3] = true := by decide +kernel

private theorem inOK_all (c : W) (h : c ∈ centers) : inOK c = true := by
  simp only [centers,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact inOK0
  · exact inOK1
  · exact inOK2
  · exact inOK3
  · exact inOK4
  · exact inOK5
  · exact inOK6
  · exact inOK7
  · exact inOK8
  · exact inOK9
  · exact inOK10

private theorem outOK_all (c : W) (h : c ∈ centers) : outOK c = true := by
  simp only [centers,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact outOK0
  · exact outOK1
  · exact outOK2
  · exact outOK3
  · exact outOK4
  · exact outOK5
  · exact outOK6
  · exact outOK7
  · exact outOK8
  · exact outOK9
  · exact outOK10

theorem in_step {c x y : W} (hc : c ∈ centers) (hx : x ∈ entrance c) (hy : y ∈ exit c) (h : inner c x y = true) :
    at2 A (entranceId c x) (exitId c y) ≤ base c :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (inOK_all c hc) x hx) y hy) h

theorem out_step {c y c' z : W} (hc : c ∈ centers) (hy : y ∈ exit c) (hc' : c' ∈ centers) (hz : z ∈ entrance c') (h : across y z = true) :
    at2 B (exitId c y) (entranceId c' z) ≤ extra c y c' z :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (outOK_all c hc) y hy) c' hc') z hz) h

theorem in_range : ∀ c ∈ centers, ∀ x ∈ entrance c, entranceId c x < 51 := by decide +kernel

theorem out_range : ∀ c ∈ centers, ∀ y ∈ exit c, exitId c y < 38 := by decide +kernel

end OMA.Ghidelli.ElevenFinal.Band

-- ElevenFinalMixed
namespace OMA.Ghidelli.ElevenFinal.Mixed
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
def low : List (List ℕ) := [[3,3,4,11],[4,6,11],[3,11,11],[3,11,12],[3,11,13]]

def good (a : ℕ) : Bool := a == 5 || (7 ≤ a && a ≤ 10)

def blue (s : Fin 11 → ℕ) (i : Fin 11) : Bool := s i == 13 && s (i-2) == 11 && s (i+2) == 11

def weight (v : List ℕ) (blue : Bool) : ℚ :=
  if v = [3,11,13] then (if blue then 3/7 else 1/7)
  else if v = [3,3,3,11] then 1/3
  else if v ∈ [[3,11,11],[3,3,11],[3,4,11],[3,5,11],[4,5,11]] then 1/2
  else 1

private def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private def bonus (v : List ℕ) (a b : ℕ) : ℤ :=
  if good a || good b then 1600 else if v ∈ low then 0 else 2500

private def cost (v : List ℕ) (a b : ℕ) (x y : Bool) : ℤ :=
  -200 + 479*(ind (a=11) + ind (b=11)) - 161*(ind (x=true) + ind (y=true)) + bonus v a b

private def test (t : FaceRow) : Prop :=
  ∀ m ∈ List.range 14,
    let v := t.initial ++ [m]
    let K := prefixBase t.initial + (m : ℚ)⁻¹
    (∀ a ∈ t.initial, a ≤ m) → 0 < K → 11 ∈ v →
    ∀ a ∈ v.erase 11, ∀ b ∈ (v.erase 11).erase a, ∀ x y : Bool,
    (x = true → a = 13) → (y = true → b = 13) →
    (cost v a b x y : ℚ) ≤ 100000 * ((K - 2/209) * weight v (x || y))

private instance (t : FaceRow) : Decidable (test t) := by unfold test; infer_instance

set_option maxHeartbeats 1000000 in
private theorem checked : ∀ t ∈ faceRows, test t := by decide +kernel

private theorem total_bonus (V : Fin 11 → List ℕ) (s : Fin 11 → ℕ)
    (mixed : ∃ i, V i ∉ low) : 2200 < ∑ i, bonus (V i) (s i) (s (i+1)) := by
  let f i := bonus (V i) (s i) (s (i+1))
  have nn (i) : 0 ≤ f i := by dsimp [f,bonus]; split_ifs <;> decide
  by_cases has : ∃ i, good (s i) = true
  · obtain ⟨i,hi⟩ := has
    have ne : i ≠ i-1 := by fin_cases i <;> decide
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ ({i,i-1} : Finset (Fin 11)))
      (fun j _ _ => nn j)
    rw [Finset.sum_pair ne] at le
    have one : f i = 1600 := by simp [f,bonus,hi]
    have two : f (i-1) = 1600 := by simp [f,bonus,hi]
    change 2200 < ∑ i, f i
    omega
  · push Not at has
    obtain ⟨i,hi⟩ := mixed
    have le := Finset.single_le_sum (s := Finset.univ) (fun j _ => nn j) (Finset.mem_univ i)
    have eq : f i = 2500 := by simp [f,bonus,hi,has i,has (i+1)]
    change 2200 < ∑ i, f i
    omega

private theorem total_cost (V : Fin 11 → List ℕ) (s : Fin 11 → ℕ)
    (mixed : ∃ i, V i ∉ low) :
    0 < ∑ i, cost (V i) (s i) (s (i+1)) (blue s i) (blue s (i+1)) := by
  let c i := ind (s i = 11)
  let b i := ind (blue s i = true)
  have shift (f : Fin 11 → ℤ) (j : Fin 11) : (∑ i, f (i+j)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight j) f
  have cmp (i) : b i ≤ c (i+2) := by
    dsimp [b,c,blue,ind]
    simp only [Bool.and_eq_true,beq_iff_eq]
    split_ifs <;> omega
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cmp i)
  rw [shift] at bound
  have cl : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => by dsimp [c,ind]; split <;> decide
  have bb := total_bonus V s mixed
  change 0 < ∑ i, (-200 + 479*(c i+c (i+1))-161*(b i+b (i+1))+bonus (V i) (s i) (s (i+1)))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,shift,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
theorem face_positive (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (a : G.Dart) (ha : faceSize r a = 11) :
    let d (i : Fin 11) := ((faceSuccessor r)^i.val) a
    let s (i : Fin 11) := faceSize r (r.symm (d i))
    let V (i : Fin 11) := faceVector r (d i).fst
    (∃ i, V i ∉ low) →
    0 < ∑ i, (curvature r (d i).fst - 2/209) * weight (V i) (blue s i || blue s (i+1)) := by
  classical
  let p := faceSuccessor r
  let d (i : Fin 11) := (p^i.val) a
  let s (i : Fin 11) := faceSize r (r.symm (d i))
  let V (i : Fin 11) := faceVector r (d i).fst
  let K (i : Fin 11) := curvature r (d i).fst
  change (∃ i, V i ∉ low) → 0 < ∑ i, (K i-2/209)* weight (V i) (blue s i || blue s (i+1))
  intro mixed
  have cy := Nonagon.orbit_cycle p a _ (fun _ => mem_boundaryDarts r)
  have am : a ∈ boundaryDarts r a := (mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl
  have succ (i : Fin 11) : p (d i) = d (i+1) := by
    change p ((p^i.val) a) = (p^(i+1).val) a
    rw [←Equiv.Perm.mul_apply,←pow_succ']
    apply (cy.pow_apply_eq_pow_apply am).mpr
    simp [(card_boundaryDarts r a).trans ha,Fin.val_add,Nat.ModEq]
  have right (i : Fin 11) : s (i+1) = faceSize r (r (d i)) := by
    change faceSize r (r.symm (d (i+1))) = _
    rw [←succ,show r.symm (p (d i)) = (d i).symm from r.symm_apply_apply _]
    have h := faceSize_eq_of_sameCycle r (a := (d i).symm) Equiv.Perm.SameCycle.rfl.apply_right
    rwa [show faceSuccessor r (d i).symm = r (d i) from congrArg r (d i).symm_symm] at h
  have bh (i : Fin 11) : blue s i = true → s i = 13 := fun h =>
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have each (i : Fin 11) : (cost (V i) (s i) (s (i+1)) (blue s i) (blue s (i+1)) : ℚ) ≤
      100000 * ((K i-2/209)* weight (V i) (blue s i || blue s (i+1))) := by
    have fs : faceSize r (d i) = 11 :=
      (faceSize_eq_of_sameCycle r (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)).symm.trans ha
    obtain ⟨t,ht,m,hm,hvec,hK⟩ := vertex_row r hf (d i).fst (hd _) (hk _)
    have hit := (mem_faceVector_iff r _ 11).mpr ⟨d i,rfl,fs⟩
    rw [hvec] at hit
    have cap : m < 14 := by
      rcases List.mem_append.mp hit with hh|hh
      · have q : ∀ t ∈ faceRows, 11 ∈ t.initial → t.largestAllowed = some 13 := by decide
        have z := (endpoints t ht m (by omega)).1.mp (hK ▸ hk _)
        rw [q t ht hh] at z
        exact Nat.lt_succ_of_le z
      · simp only [List.mem_singleton] at hh
        omega
    have hs := (faceVector_spec r (d i).fst hf).1
    rw [hvec,List.pairwise_append] at hs
    have ord (u) (hu : u ∈ t.initial) := hs.2.2 u hu m (by simp)
    obtain ⟨hx,hy⟩ := Nonagon.corner r hr hd (d i)
    rw [fs,hvec] at hx hy
    rw [←right] at hy
    have z := checked t ht m (List.mem_range.mpr cap) ord (hK ▸ hk _) hit _ hx _ hy _ _ (bh i) (bh (i+1))
    simpa only [V,K,hvec,hK,s] using z
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have positive : (0 : ℚ) < ∑ i, (cost (V i) (s i) (s (i+1)) (blue s i) (blue s (i+1)) : ℚ) := by
    exact_mod_cast total_cost V s mixed
  rw [←Finset.mul_sum] at le
  change 0 < ∑ i, (K i-2/209)* weight (V i) (blue s i || blue s (i+1))
  linarith only [le,positive]

end OMA.Ghidelli.ElevenFinal.Mixed

-- ElevenFinalThirteen
namespace OMA.Ghidelli.ElevenFinal.Thirteen
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
private def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private def tag (a : ℕ) := if a ≤ 4 then 0 else if a = 11 then 1 else 2

def blue (s : Fin 13 → ℕ) (i : Fin 13) : Bool :=
  s (i-2) == 1 && s i == 1 && s (i+2) == 1

def weight (s : Fin 13 → ℕ) (i : Fin 13) (v : List ℕ) : ℚ :=
  if s i = 0 ∧ s (i+1) = 0 then (if v = [3,4,13] then 1/2 else 1)
  else if s i = 1 ∨ s (i+1) = 1 then
    (if blue s i || blue s (i+1) then 4/7 else 6/7) else 0

private theorem blue_count (s : Fin 13 → ℕ) (legal : ∀ i, s i = 0 ∨ s (i+1) = 0) :
    0 < ∑ i, (6735 * ind (s i = 0 ∧ s (i+1) = 0) -
        721 * (ind (s i = 1) + ind (s (i+1) = 1)) +
        240 * (ind (blue s i = true) + ind (blue s (i+1) = true))) := by
  let c i := ind (s i = 0 ∧ s (i+1) = 0)
  let l i := ind (s i = 1)
  let o i := ind (s i ≠ 0 ∧ s i ≠ 1)
  let b i := ind (blue s i = true)
  have shift (f : Fin 13 → ℤ) (j : Fin 13) : (∑ i, f (i+j)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight j) f
  have left (f : Fin 13 → ℤ) (j : Fin 13) : (∑ i, f (i-j)) = ∑ i, f i := by
    simpa only [sub_eq_add_neg] using shift f (-j)
  have pos (f : Fin 13 → Prop) [DecidablePred f] : 0 ≤ ∑ i, ind (f i) := by
    apply Finset.sum_nonneg
    intro i _
    unfold ind
    split <;> decide
  have eq (i : Fin 13) : c i + l i + o i + l (i+1) + o (i+1) = 1 := by
    have h := legal i
    dsimp [c,l,o,ind]
    split_ifs <;> omega
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  simp only [Finset.sum_add_distrib,shift,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at count
  have cover (i : Fin 13) : l i ≤ b i + o (i-2) + o (i+2) + c (i-2) + c (i+1) := by
    have h := legal i
    have h' := legal (i-1)
    rw [sub_add_cancel] at h'
    have id₁ : i-2+1 = i-1 := by fin_cases i <;> decide
    have id₂ : i+1+1 = i+2 := by fin_cases i <;> decide
    dsimp only [l,b,c,o,blue,ind]
    simp only [Bool.and_eq_true,beq_iff_eq,id₁,id₂]
    split_ifs <;> omega
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cover i)
  simp only [Finset.sum_add_distrib,shift,left] at tot
  change 0 < ∑ i, (6735*c i - 721*(l i + l (i+1)) + 240*(b i + b (i+1)))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,shift]
  have hc : 0 ≤ ∑ i, c i := pos _
  have hl : 0 ≤ ∑ i, l i := pos _
  have ho : 0 ≤ ∑ i, o i := pos _
  have hb : 0 ≤ ∑ i, b i := pos _
  omega

private theorem corner_le (u v : ℕ) (x y : Bool) (A w : ℚ)
    (h : u = 0 ∨ v = 0) (hr : x = true → u = 1) (hs : y = true → v = 1)
    (lo : u = 0 ∧ v = 0 → 6735 ≤ A*w) (hi : u = 1 ∨ v = 1 →
      -721 ≤ A*(6/7) ∧ -481 ≤ A*(4/7)) :
    ((6735*ind (u=0 ∧ v=0) - 721*(ind (u=1)+ind (v=1)) +
       240*(ind (x=true)+ind (y=true)) : ℤ) : ℚ) ≤
       A * (if u=0 ∧ v=0 then w else if u=1 ∨ v=1 then (if x || y then 4/7 else 6/7) else 0) := by
  rcases h with rfl|rfl
  · rcases v with _|(_|v) <;> cases x <;> cases y <;> norm_num [ind] at * <;> tauto
  · rcases u with _|(_|u) <;> cases x <;> cases y <;> norm_num [ind] at * <;> tauto

private def localTest (t : FaceRow) : Prop :=
  let v := t.initial ++ [13]
  let K := prefixBase t.initial + (13 : ℚ)⁻¹
  0 < K → ∀ x ∈ v.erase 13, ∀ y ∈ (v.erase 13).erase x,
    (tag x = 0 ∨ tag y = 0) ∧
    (tag x = 0 ∧ tag y = 0 → (6735 : ℚ) ≤ 100000*(K - 2/209)*(if v = [3,4,13] then 1/2 else 1)) ∧
    (tag x = 1 ∨ tag y = 1 → -721 ≤ 100000*(K-2/209)*(6/7) ∧ -481 ≤ 100000*(K-2/209)*(4/7))

private instance (t : FaceRow) : Decidable (localTest t) := by unfold localTest; infer_instance

private theorem checked : ∀ t ∈ faceRows, localTest t := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
theorem face_positive (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (a : G.Dart) (ha : faceSize r a = 13) :
    let d (i : Fin 13) := ((faceSuccessor r)^i.val) a
    let s (i : Fin 13) := tag (faceSize r (r.symm (d i)))
    0 < ∑ i, (curvature r (d i).fst - 2/209) * weight s i (faceVector r (d i).fst) := by
  classical
  let p := faceSuccessor r
  let d (i : Fin 13) := (p^i.val) a
  let s (i : Fin 13) := tag (faceSize r (r.symm (d i)))
  have cy := Nonagon.orbit_cycle p a _ (fun _ => mem_boundaryDarts r)
  have am : a ∈ boundaryDarts r a := (mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl
  have sz := (card_boundaryDarts r a).trans ha
  have succ (i : Fin 13) : p (d i) = d (i+1) := by
    change p ((p^i.val) a) = (p^(i+1).val) a
    rw [←Equiv.Perm.mul_apply,←pow_succ']
    apply (cy.pow_apply_eq_pow_apply am).mpr
    simp [sz,Fin.val_add,Nat.ModEq]
  have right (i : Fin 13) : s (i+1) = tag (faceSize r (r (d i))) := by
    change tag (faceSize r (r.symm (d (i+1)))) = _
    rw [←succ,show r.symm (p (d i)) = (d i).symm from r.symm_apply_apply _]
    have h := faceSize_eq_of_sameCycle r (a := (d i).symm) Equiv.Perm.SameCycle.rfl.apply_right
    rw [show faceSuccessor r (d i).symm = r (d i) from congrArg r (d i).symm_symm] at h
    rw [h]
  let K (i : Fin 13) := curvature r (d i).fst
  let V (i : Fin 13) := faceVector r (d i).fst
  have facts (i : Fin 13) : (s i = 0 ∨ s (i+1) = 0) ∧
      (s i = 0 ∧ s (i+1) = 0 → (6735 : ℚ) ≤ 100000*(K i-2/209)*(if V i = [3,4,13] then 1/2 else 1)) ∧
      (s i = 1 ∨ s (i+1) = 1 → -721 ≤ 100000*(K i-2/209)*(6/7) ∧ -481 ≤ 100000*(K i-2/209)*(4/7)) := by
    have fs : faceSize r (d i) = 13 :=
      (faceSize_eq_of_sameCycle r (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)).symm.trans ha
    obtain ⟨t,ht,m,_,hvec,hK⟩ := vertex_row r hf (d i).fst (hd _) (hk _)
    have hit := (mem_faceVector_iff r _ 13).mpr ⟨d i,rfl,fs⟩
    rw [hvec,List.mem_append,List.mem_singleton] at hit
    have low : ∀ row ∈ faceRows, ∀ x ∈ row.initial, x < 13 := by decide
    have eq := hit.resolve_left fun h => (lt_irrefl 13) (low _ ht _ h)
    subst m
    obtain ⟨hx,hy⟩ := Nonagon.corner r hr hd (d i)
    rw [fs,hvec] at hx hy
    rw [right]
    dsimp only [K,V,s]
    simp only [hK,hvec]
    exact checked t ht (hK ▸ hk _) _ hx _ hy
  let cost (i : Fin 13) := 6735 * ind (s i = 0 ∧ s (i+1) = 0) -
        721 * (ind (s i = 1) + ind (s (i+1) = 1)) +
        240 * (ind (blue s i = true) + ind (blue s (i+1) = true))
  have each (i : Fin 13) : (cost i : ℚ) ≤ 100000 * ((K i-2/209) * weight s i (V i)) := by
    have ⟨legal,small,large⟩ := facts i
    have bi : blue s i = true → s i = 1 := fun h =>
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    have bj : blue s (i+1) = true → s (i+1) = 1 := fun h =>
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    unfold cost weight
    rw [←mul_assoc]
    apply corner_le _ _ _ _ _ _ legal bi bj small large
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have pos : (0 : ℤ) < ∑ i, cost i := blue_count s fun i => (facts i).1
  have posQ : (0 : ℚ) < ∑ i, (cost i : ℚ) := by exact_mod_cast pos
  rw [←Finset.mul_sum] at le
  change 0 < ∑ i, (K i-2/209)* weight s i (V i)
  linarith only [le,posQ]

end OMA.Ghidelli.ElevenFinal.Thirteen

-- ElevenFinalBudget
namespace OMA.Ghidelli.ElevenFinal.Budget
open OMA.Ghidelli.MediumFace
def fee (v : List ℕ) (prev x next : ℕ) : ℤ :=
  if v = [3,3,3,3,4] then
    if x = 4 then 1100 else if x = 3 then (if prev = 4 ∨ next = 4 then 1125 else 200) else 0
  else Band.feeType (v.map (min 14)) x

def bigPay (v : List ℕ) (K : ℚ) (β : Bool) (a x b : ℕ) : ℚ :=
  if x = 11 then (K-2/209)*Mixed.weight v β
  else if x = 13 then (K-2/209) *
      (if a ≤ 4 ∧ b ≤ 4 then (if v = [3,4,13] then 1/2 else 1)
       else if a = 11 ∨ b = 11 then (if β then 4/7 else 6/7) else 0)
  else if 40 ≤ x then K - (if K < 1/105 then 2/209 else 1/105) else 0

def medium (a : ℕ) : Bool := 14 ≤ a && a ≤ 39

def bad (a : ℕ) : Bool := 7 ≤ a && a ≤ 10

def fivePay (waive : Bool) (a x b : ℕ) : ℚ :=
  if waive && x == 5 && a == 4 && b == 4 then 0 else FaceTransfers.five.share a x b

def otherPay (v : List ℕ) (K : ℚ) (waive : Bool) (a x b : ℕ) : ℚ :=
  if x = 3 then
    (if medium b then endpoint a K else 0) + (if medium a then endpoint b K else 0) +
    (if bad a && bad b then max 0 (special v K) else 0) + extra v a x b
  else fivePay waive a x b + FaceTransfers.nine.share a x b + FaceTransfers.nineteen.share a x b

end OMA.Ghidelli.ElevenFinal.Budget

-- ElevenFinalCosts
namespace OMA.Ghidelli.ElevenFinal.Costs
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open OMA.Ghidelli.MediumFace
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

noncomputable def left (d : G.Dart) := faceSize r (r.symm d)

noncomputable def right (d : G.Dart) := faceSize r (r d)

private theorem same (e : G.Dart) : faceSize r (p r e) = faceSize r e :=
  (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

theorem left_succ (e : G.Dart) : left r (p r e) = right r e := by
  change faceSize r (r.symm (r e.symm)) = _
  rw [r.symm_apply_apply]
  change faceSize r e.symm = faceSize r (r e)
  exact (by simpa only [show p r e.symm = r e from congrArg r e.symm_symm] using (same r e.symm).symm)

noncomputable def safe5 (d : G.Dart) : Bool :=
  FaceTransfers.five.label (left r ((p r).symm d)) != 2 &&
  FaceTransfers.five.label (right r (p r d)) != 2

end OMA.Ghidelli.ElevenFinal.Costs

-- ElevenFinalRules
namespace OMA.Ghidelli.ElevenFinal.Rules
open FaceTransfers
private inductive Steps | one | join (left right : Steps)

private def Steps.length : Steps → ℕ
  | .one => 1
  | .join a b => a.length + b.length

private def dist (R : Rule) : Steps → Fin 4 → Fin 4 → ℤ
  | .one, s, t => R.toll s t
  | .join a b, s, t =>
    let f := fun i => dist R a s i + dist R b i t
    min (f 0) (min (f 1) (min (f 2) (f 3)))

private theorem path (R : Rule) (steps : Steps) (w : ℕ → Fin 4) :
    dist R steps (w 0) (w steps.length) ≤ ∑ i ∈ Finset.range steps.length, R.toll (w i) (w (i+1)) := by
  induction steps generalizing w with
  | one => simp [dist,Steps.length]
  | join a b ih jh =>
    have atMid (i : Fin 4) : dist R (.join a b) (w 0) (w (a.length + b.length)) ≤
        dist R a (w 0) i + dist R b i (w (a.length + b.length)) := by
      fin_cases i <;> simp [dist]
    rw [Steps.length,Finset.sum_range_add]
    apply (atMid (w a.length)).trans
    have second := jh (fun i => w (a.length+i))
    simpa only [Nat.add_zero,Nat.add_assoc] using add_le_add (ih w) second

private theorem certify (R : Rule) (steps : Steps) (size : steps.length = R.size)
    (test : ∀ i, R.size * R.rebate ≤ (dist R steps i i : ℚ)/1260) : R.Valid := by
  intro w close
  have h := path R steps w
  rw [size,close] at h
  have h' : (dist R steps (w 0) (w 0) : ℚ) ≤
      ∑ i ∈ Finset.range R.size, (R.toll (w i) (w (i+1)) : ℚ) := by exact_mod_cast h
  linarith only [test (w 0),h']

private def two := Steps.join .one .one

private def four := Steps.join two two

private def eight := Steps.join four four

set_option maxHeartbeats 3000000 in
theorem valid : nine.Valid ∧ nineteen.Valid := by
  refine ⟨certify nine (.join eight .one) rfl ?_, certify nineteen (.join (.join eight eight) (.join two .one)) rfl ?_⟩
  all_goals decide +kernel

end OMA.Ghidelli.ElevenFinal.Rules

-- ElevenFinalMedium
namespace OMA.Ghidelli.ElevenFinal.Medium
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace Costs
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

private theorem same (e : G.Dart) : faceSize r (p r e) = faceSize r e :=
  (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem across (e : G.Dart) : MediumFace.side r e = right r e := by
  simpa only [MediumFace.side,show p r e.symm = r e from congrArg r e.symm_symm,right] using (same r e.symm).symm

private theorem prev (e : G.Dart) : left r (p r e) = MediumFace.side r e := congrArg (faceSize r) (r.symm_apply_apply _)

private theorem cap11 (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (v : Fin n) (h : 11 ∈ faceVector r v) :
    ∀ m ∈ faceVector r v, m ≤ 13 := by
  obtain ⟨t,ht,m,hm,vec,K⟩ := vertex_row r hf v (hd v) (hk v)
  rw [vec,List.mem_append,List.mem_singleton] at h
  have cap : m ≤ 13 := by
    rcases h with hh|eq
    · have z : ∀ t ∈ faceRows, 11 ∈ t.initial → t.largestAllowed = some 13 := by decide
      have top := (endpoints t ht m (by omega)).1.mp (K ▸ hk _)
      rw [z _ ht hh] at top
      exact top
    · omega
  have init : ∀ t ∈ faceRows, ∀ x ∈ t.initial, x ≤ 13 := by decide
  intro x hx
  rw [vec,List.mem_append,List.mem_singleton] at hx
  exact hx.elim (init t ht x) (fun e => e ▸ cap)

private theorem short_tip (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (d : G.Dart) (tri : faceSize r d = 3)
    (big : 14 ≤ MediumFace.side r (p r d)) : left r d ≠ 11 ∧ MediumFace.side r d ≠ 11 := by
  classical
  have lap := (Nonagon.orbit_cycle (p r) d _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,tri] at lap
  have loop : p r (p r (p r d)) = d := lap
  have mem (e : G.Dart) : left r e ∈ faceVector r e.fst ∧ MediumFace.side r e ∈ faceVector r e.fst := by
    obtain ⟨a,b⟩ := Nonagon.corner r hr hd e
    exact ⟨List.mem_of_mem_erase a,by rw [across]; exact List.mem_of_mem_erase (List.mem_of_mem_erase b)⟩
  have neq (e : G.Dart) (h : 14 ≤ left r e ∨ 14 ≤ MediumFace.side r e) : left r e ≠ 11 ∧ MediumFace.side r e ≠ 11 := by
    have mm := mem e
    have none : 11 ∉ faceVector r e.fst := fun h₀ => by
      have t := cap11 r hf hd hk _ h₀
      have := t _ mm.1; have := t _ mm.2; omega
    exact ⟨fun eq => none (eq ▸ mm.1),fun eq => none (eq ▸ mm.2)⟩
  have one := (neq (p r d) (Or.inr big)).1
  have two := (neq (p r (p r d)) (Or.inl (by rwa [prev]))).2
  rw [prev] at one
  rw [←prev,loop] at two
  exact ⟨two,one⟩

private noncomputable def enter (d : G.Dart) := if faceSize r d = 3 ∧ Budget.medium (MediumFace.side r d) then
  endpoint (left r d) (curvature r d.fst) else 0

private noncomputable def leave (d : G.Dart) := if faceSize r d = 3 ∧ Budget.medium (left r d) then
  endpoint (MediumFace.side r d) (curvature r d.fst) else 0

private noncomputable def tip (d : G.Dart) := if faceSize r d = 3 ∧ Budget.medium (MediumFace.side r (p r d)) ∧
  Bad (left r d) ∧ Bad (MediumFace.side r d) then special (faceVector r d.fst) (curvature r d.fst) else 0

private theorem positive (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (e : G.Dart) :
    0 ≤ enter r e + leave r (p r e) + tip r (p r (p r e)) := by
  classical
  by_cases tri : faceSize r e = 3
  · have lap := (Nonagon.orbit_cycle (p r) e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
      ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
    rw [card_boundaryDarts,tri] at lap
    have close : p r (p r (p r e)) = e := lap
    by_cases m : Budget.medium (MediumFace.side r e)
    · have hm : MediumFace.Medium (MediumFace.side r e) := by unfold Budget.medium at m; exact Or.inr (by simpa using m)
      have pos := edgeCharge_gt r hr hf hd hk e tri hm
      have back : left r e = MediumFace.side r (p r (p r e)) := by simpa only [close] using prev r (p r (p r e))
      have eq : enter r e + leave r (p r e) + tip r (p r (p r e)) = edgeCharge r e := by
        simp only [enter,leave,tip,same,tri,prev,close,back,m,true_and,if_true]
        simp only [edgeCharge,p,and_comm]
      linarith only [pos,eq]
    · simp [enter,leave,tip,same,tri,prev,close,m]
  · simp [enter,leave,tip,same,tri]

private theorem split_rule (m : ℕ) (old new : Prop) [Decidable old] [Decidable new]
    (h : 14 ≤ m → (old ↔ new)) (paid S X : ℚ) :
    paid + (if Budget.medium m = true ∧ old then S else 0) +
      ((if 40 ≤ m ∧ old then max 0 S else 0) + X) ≤
      paid + (if new then max 0 S else 0) + X := by
  by_cases mid : Budget.medium m
  · have range : 14 ≤ m ∧ m ≤ 39 := by simpa [Budget.medium] using mid
    simp only [mid,true_and,h range.1]
    split_ifs <;> grind
  · simp only [mid,Bool.false_eq_true,false_and,if_false,add_zero]
    by_cases high : 40 ≤ m
    · simp only [high,true_and,h (by omega : 14 ≤ m)]
      split_ifs <;> linarith
    · simp only [high,false_and,if_false,zero_add]
      split_ifs <;> grind

end OMA.Ghidelli.ElevenFinal.Medium

-- ElevenFinalBandWords
namespace OMA.Ghidelli.ElevenFinal.Band
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
private instance (o : Option ℕ) (m : ℕ) : Decidable (o.elim True (m ≤ ·)) := by cases o <;> dsimp <;> infer_instance

def boundedTypes : List W := faceRows.flatMap fun t =>
  ((List.range 15).filter fun m => decide (3 ≤ m ∧ (∀ a ∈ t.initial, a ≤ m) ∧
    t.largestAllowed.elim True (m ≤ ·))).map fun m => t.initial ++ [m]

set_option maxHeartbeats 6000000 in
private theorem classification : ∀ c ∈ centers, ∀ t ∈ boundedTypes, ∀ x ∈ t.permutations',
    (x[0]! = outerSize c → x[1]! = (c)[c.length-2]! → x ∈ entrance c) ∧
    (x[0]! = (c)[2]! → x[1]! = (c)[1]! → x ∈ exit c) := by decide +kernel

def low : List W := [[3,3,4,11],[4,6,11],[3,11,11],[3,11,12],[3,11,13]]

private theorem centered : ∀ t ∈ low, ∀ c ∈ t.permutations', (c)[0]! = 11 → c ∈ centers := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def size (d : G.Dart) := min 14 (faceSize r d)

noncomputable def word (d : G.Dart) : W := by classical exact (r.toList d).map (size r)

noncomputable def vector (v : Fin n) := (faceVector r v).map (min 14)

theorem vector_mem (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (v : Fin n) : vector r v ∈ boundedTypes := by
  obtain ⟨t,ht,m,hm,hvec,hK⟩ := vertex_row r hf v (hd _) (hk _)
  have hs := (faceVector_spec r v hf).1
  rw [hvec,List.pairwise_append] at hs
  have low : ∀ t ∈ faceRows, ∀ a ∈ t.initial, a ≤ 14 := by decide
  have same : t.initial.map (min 14) = t.initial := List.map_congr_left (fun a hh => min_eq_right (low _ ht a hh)) |>.trans (List.map_id _)
  have hi := (endpoints t ht m (by omega)).1.mp (hK ▸ hk _)
  have valid : t.largestAllowed.elim True (min 14 m ≤ ·) := by
    cases e : t.largestAllowed with
    | none => trivial
    | some u =>
      rw [e] at hi
      exact le_trans (min_le_right _ _) hi
  apply List.mem_flatMap.mpr
  refine ⟨t,ht,List.mem_map.mpr ⟨min 14 m,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩⟩
  · exact decide_eq_true ⟨by omega,fun a ha => le_min (low _ ht a ha) (hs.2.2 _ ha m (by simp)),valid⟩
  · simp [vector,hvec,same]

theorem rotation (d : G.Dart) (i : ℕ) : word r ((r^i) d) = (word r d).rotate i := by
  classical
  simpa only [word,List.map_rotate] using congrArg (List.map (size r)) (r.toList_pow_apply_eq_rotate d i)

theorem rotate1 (d : G.Dart) : word r (r d) = (word r d).rotate 1 := by simpa using rotation r d 1

structure WordFacts (d : G.Dart) : Prop where
  perm : (word r d).Perm (vector r d.fst)
  length : (word r d).length = Nat.card (G.neighborSet d.fst)
  zero : (word r d)[0]! = size r d
  one : (word r d)[1]! = size r (r d)
  two : (word r d)[2]! = size r (r (r d))
  last : outerSize (word r d) = size r (r.symm d)
  penult : (word r d)[(word r d).length-2]! = size r (r.symm (r.symm d))
  returns : (r^(word r d).length) d = d

theorem word_facts (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) : WordFacts r d := by
  classical
  let s := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have cy := Nonagon.orbit_cycle r d s (fun e => by simp [s,hr,eq_comm])
  have dm : d ∈ s := by simp [s]
  have sz : s.card = Nat.card (G.neighborSet d.fst) := by
    simp [s,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have big := hd d.fst
  have supp : d ∈ r.support := by
    apply Equiv.Perm.mem_support.mpr
    intro fixed
    have dvd := (cy.pow_apply_eq dm (n := 1)).mp (by simpa using fixed)
    have := Nat.le_of_dvd (by decide : 0 < 1) dvd
    omega
  have eqs : (r.toList d).toFinset = s := by ext e; simp [s,Equiv.Perm.mem_toList_iff,supp,hr,eq_comm]
  have eqm : (↑(r.toList d) : Multiset G.Dart) = s.val := by
    rw [←eqs,List.toFinset_val,List.dedup_eq_self.mpr (r.nodup_toList d)]
  have perm : (word r d).Perm (vector r d.fst) := by
    apply Multiset.coe_eq_coe.mp
    change ((r.toList d).map (size r) : Multiset ℕ) = (((faceVector r d.fst).map (min 14)) : Multiset ℕ)
    rw [←Multiset.map_coe,←Multiset.map_coe,eqm]
    change _ = Multiset.map _ (↑((s.val.map (faceSize r)).sort (· ≤ ·)) : Multiset ℕ)
    rw [Multiset.sort_eq,Multiset.map_map]
    rfl
  let w := word r d
  have len : w.length = s.card := by
    simpa only [w,word,List.length_map,Multiset.coe_card,Finset.card_val] using congrArg Multiset.card eqm
  have sel (i : ℕ) (hi : i < w.length) : w[i]! = size r ((r^i) d) := by
    rw [getElem!_pos w i hi]; simp only [w,word,List.getElem_map,Equiv.Perm.getElem_toList]
  have ret : (r^w.length) d = d := len ▸ cy.pow_card_apply dm
  have prev : (r^(w.length-1)) d = r.symm d := by
    apply r.eq_symm_apply.mpr
    rw [←Equiv.Perm.mul_apply,←pow_succ',Nat.sub_add_cancel (by omega)]
    exact ret
  have prev2 : (r^(w.length-2)) d = r.symm (r.symm d) := by
    apply r.eq_symm_apply.mpr
    rw [←Equiv.Perm.mul_apply,←pow_succ',show w.length-2+1=w.length-1 by omega,prev]
  refine ⟨perm,len.trans sz,?_,?_,?_,?_,?_,ret⟩
  · simpa only [w,pow_zero,Equiv.Perm.one_apply] using sel 0 (by omega)
  · simpa only [pow_one] using sel 1 (by omega)
  · simpa only [pow_two,Equiv.Perm.mul_apply] using sel 2 (by omega)
  · simpa only [outerSize,prev] using sel (w.length-1) (by omega)
  · simpa only [prev2] using sel (w.length-2) (by omega)

def lsp (d : G.Dart) := (r.symm (r.symm d)).symm

def rsp (d : G.Dart) := (r d).symm

theorem cross_size (e : G.Dart) : size r e.symm = size r (r e) := by
  have h := faceSize_eq_of_sameCycle r (a := e.symm) Equiv.Perm.SameCycle.rfl.apply_right
  exact congrArg (min 14) (by simpa only [show faceSuccessor r e.symm = r e from congrArg r e.symm_symm] using h)

theorem words_at (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (d : G.Dart) (h : faceSize r d = 11) (t : faceVector r d.fst ∈ low) :
    word r d ∈ centers ∧ word r (lsp r d) ∈ entrance (word r d) ∧ word r (rsp r d) ∈ exit (word r d) := by
  have F := word_facts r hr hd
  have eqv : vector r d.fst = faceVector r d.fst :=
    (show ∀ t ∈ low, t.map (min 14) = t by decide) _ t
  have hc := centered _ t _ (List.mem_permutations'.mpr (eqv ▸ (F d).perm)) (by simpa [size,h] using (F d).zero)
  have classify (e : G.Dart) := classification _ hc _ (vector_mem r hf hd hk e.fst) _
    (List.mem_permutations'.mpr (F e).perm)
  refine ⟨hc,(classify _).1 ?_ ?_,(classify _).2 ?_ ?_⟩
  · rw [(F _).zero,(F _).last,lsp,cross_size,r.apply_symm_apply]
  · rw [(F _).one,(F _).penult,lsp,←cross_size,SimpleGraph.Dart.symm_symm]
  · rw [(F _).zero,(F _).two,rsp,cross_size]
  · rw [(F _).one,(F _).one,rsp,←cross_size,SimpleGraph.Dart.symm_symm]

end OMA.Ghidelli.ElevenFinal.Band

-- ElevenFinalBandMap
namespace OMA.Ghidelli.ElevenFinal.Band
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
theorem dart_lap {d : G.Dart} {k : ℕ} (h : size r d = k) (bound : k < 14) :
    ((faceSuccessor r)^k) d = d := by
  classical
  have h' : faceSize r d = k := by unfold size at h; omega
  have cy := Nonagon.orbit_cycle (faceSuccessor r) d _ (fun _ => mem_boundaryDarts r)
  have dm : d ∈ boundaryDarts r d := (mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl
  simpa only [card_boundaryDarts,h'] using cy.pow_card_apply dm

private theorem triple_words : ∀ t ∈ boundedTypes, ∀ w ∈ t.permutations',
    w[0]! = 4 → triple (outerSize w) w[1]! = true := by decide +kernel

private theorem between (d : G.Dart) {k : ℕ} (sz : size r d = k)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) :
    let p := faceSuccessor r
    let z := p d
    k = 4 → triple (size r d.symm) (size r (r z)) = true := by
  intro p z h
  have F := word_facts r hr hd z
  have fs := (faceSize_eq_of_sameCycle r (a := d) Equiv.Perm.SameCycle.rfl.apply_right).symm
  have zm : (word r z)[0]! = 4 := F.zero.trans ((congrArg (min 14) fs).trans (sz.trans h))
  have t := triple_words _ (vector_mem r hf hd hk z.fst) _ (List.mem_permutations'.mpr F.perm) zm
  rwa [F.last,F.one,show r.symm z = d.symm from r.symm_apply_apply _] at t

theorem compatible_inner (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (d : G.Dart) (hc : word r d ∈ centers) :
    inner (word r d) (word r (lsp r d)) (word r (rsp r d)) = true := by
  let p := faceSuccessor r
  let x := lsp r d
  let y := rsp r d
  have F := word_facts r hr hd
  change inner (word r d) (word r x) (word r y) = true
  by_cases deg : (word r d).length = 3
  · have loop := (F d).returns
    rw [deg] at loop
    have eq : r.symm (r.symm d) = r d := by
      apply r.injective; apply r.injective
      simpa only [r.apply_symm_apply] using (show r (r (r d)) = d from loop).symm
    simp [inner,deg,x,y,lsp,rsp,eq]
  have cases' : ∀ c ∈ centers, c.length ≠ 3 → c.length = 4 ∧ ((c)[2]! = 3 ∨ (c)[2]! = 4) := by decide
  obtain ⟨deg4,mid⟩ := cases' _ hc deg
  have ret := (F d).returns
  rw [deg4] at ret
  have eq : r (r d) = r.symm (r.symm d) := by
    apply r.injective; apply r.injective
    simpa only [r.apply_symm_apply] using (show r (r (r (r d))) = d from ret)
  have a : p y = r (r d) := congrArg r (r d).symm_symm
  have b : p (p y) = r x := by rw [a,eq]; rfl
  have head : size r y = (word r d)[2]! := (cross_size r (r d)).trans (F d).two.symm
  have sx : (word r x)[1]! = (word r d)[2]! := by
    dsimp only [x]
    rw [(F _).one,←cross_size,lsp,SimpleGraph.Dart.symm_symm,←eq,(F _).two]
  unfold inner
  rw [if_neg deg,sx]
  rcases mid with h|h
  · rw [if_pos h,beq_iff_eq,(F _).two,(F _).last]
    have close : p (p (p y)) = y := dart_lap r (head.trans h) (by decide)
    have edge : p (r x) = y := by rwa [b] at close
    rw [←edge,show r.symm (p (r x)) = (r x).symm from r.symm_apply_apply _,cross_size]
  · have not3 : (word r d)[2]! ≠ 3 := by omega
    rw [if_neg not3,(F _).two,(F _).last]
    have close : p (p (p (p y))) = y := dart_lap r (head.trans h) (by decide)
    rw [b] at close
    have fs : size r (r x) = 4 := by
      have := (F x).one.symm.trans (sx.trans h)
      exact this
    have z := between r (r x) fs hr hf hd hk rfl
    change triple (size r (r x).symm) (size r (r (p (r x)))) = true at z
    rw [cross_size] at z
    have pre : r.symm y = (p (r x)).symm := by rw [←close]; exact r.symm_apply_apply _
    rwa [pre,cross_size]

theorem compatible_across (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) :
    across (word r (rsp r d)) (word r (lsp r (faceSuccessor r d))) = true := by
  let p := faceSuccessor r
  let x := rsp r d
  let y := lsp r (p d)
  have F := word_facts r hr hd
  have a : p y = d.symm := by
    change r (r.symm (r.symm (p d))).symm.symm = d.symm
    rw [SimpleGraph.Dart.symm_symm,r.apply_symm_apply,show r.symm (p d) = d.symm from r.symm_apply_apply _]
  have b : p (p y) = r d := by rw [a]; exact congrArg r d.symm_symm
  have c : p (p (p y)) = r x := by rw [b]; rfl
  have eq : (word r x)[1]! = size r y := by
    dsimp only [x,y]
    rw [(F _).one,←cross_size,rsp,SimpleGraph.Dart.symm_symm,lsp,cross_size,r.apply_symm_apply,
      show r.symm (p d) = d.symm from r.symm_apply_apply _,cross_size]
  change across (word r x) (word r y) = true
  simp only [across,(F y).zero,eq,beq_self_eq_true,Bool.true_and]
  split_ifs with h h'
  · have close : p (p (p y)) = y := dart_lap r h (by decide)
    rw [c] at close
    rw [beq_iff_eq,←close,rotate1]
  · have close : p (p (p (p y))) = y := dart_lap r h' (by decide)
    rw [c] at close
    rw [beq_iff_eq,(F _).two,(F _).last,←close,
      show r.symm (p (r x)) = (r x).symm from r.symm_apply_apply _,cross_size]
  · trivial

noncomputable def charge (d : G.Dart) :=
  base (word r d) + extra (word r d) (word r (rsp r d))
    (word r (faceSuccessor r d)) (word r (lsp r (faceSuccessor r d)))

end OMA.Ghidelli.ElevenFinal.Band

-- ElevenFinalBlue
namespace OMA.Ghidelli.ElevenFinal.Blue
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Band
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

private abbrev P := p r

def Pair (a b : ℕ) : Prop := (a = 11 ∧ b = 13) ∨ (a = 13 ∧ b = 11)

private theorem flip {a b} (h : Pair a b) : Pair b a := h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

def flag (v : Fin n) : Prop := ∃ d : G.Dart, d.fst = v ∧ size r d = 3 ∧ size r (P r d).symm = 11

def edge (e : G.Dart) : Prop := Pair (size r e) (size r e.symm) ∧ flag r e.fst ∧ flag r e.snd

noncomputable def marked (v : Fin n) : Bool := by classical exact decide (∃ e : G.Dart, e.fst = v ∧ edge r e)

theorem reverse (e : G.Dart) : edge r e.symm ↔ edge r e := by
  simp only [edge,SimpleGraph.Dart.symm_symm]
  exact ⟨fun ⟨a,b,c⟩ => ⟨flip a,c,b⟩,fun ⟨a,b,c⟩ => ⟨flip a,c,b⟩⟩

private instance (a b : ℕ) : Decidable (Pair a b) := by unfold Pair; infer_instance

private def finite (w : W) : Bool :=
  decide ((Pair w[0]! w[1]! → w = [w[0]!,w[1]!,3]) ∧
    ((w[0]! = 11 ∨ w[0]! = 13) → w[1]! = 3 → (w[2]! = 11 ↔ outerSize w = 11)) ∧
    ((w[1]! = 11 ∨ w[1]! = 13) → w[0]! = 3 → (w[2]! = 11 ↔ outerSize w = 11)) ∧
    (w[1]! = 13 → w[0]! = 3 → (outerSize w = 11 ↔ sorted w = [3,11,13])))

private theorem finite_checked : ∀ t ∈ boundedTypes, ∀ w ∈ t.permutations', finite w = true := by decide +kernel

variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v)
include hr hf hd hk in
private theorem checked (d : G.Dart) : finite (word r d) = true := finite_checked _ (vector_mem r hf hd hk _)
  _ (List.mem_permutations'.mpr (word_facts r hr hd d).perm)

structure Data (d : G.Dart) : Prop where
  order : (r (r (r d))) = d
  third : size r (r (r d)) = 3
  before : r.symm d = r (r d)
  triangle : ∀ e : G.Dart, e.fst = d.fst → size r e = 3 → e = r (r d)
  marked_iff : marked r d.fst = true ↔ edge r d

include hr hf hd hk in
theorem data (d : G.Dart) (sides : Pair (size r d) (size r d.symm)) : Data r d := by
  classical
  let s := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have cy := Nonagon.orbit_cycle r d s (fun e => by simp [s,hr,eq_comm])
  have dm : d ∈ s := by simp [s]
  have F := word_facts r hr hd d
  have z := of_decide_eq_true (checked r hr hf hd hk d)
  have h := z.1 (by simpa only [F.zero,F.one,←cross_size] using sides)
  have len := congrArg List.length h
  have len' : (word r d).length = 3 := len
  have ret := F.returns
  rw [len'] at ret
  have ret' : r (r (r d)) = d := ret
  have prev : r.symm d = r (r d) := r.injective (by rw [r.apply_symm_apply,ret'])
  have third : size r (r (r d)) = 3 := by
    rw [←F.two]
    exact congrArg (fun w : W => w[2]!) h
  have sz' : s.card = Nat.card (G.neighborSet d.fst) := by
    simp [s,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have sz := sz'.trans (F.length.symm.trans len')
  have three (e : G.Dart) (he : e.fst = d.fst) : e = d ∨ e = r d ∨ e = r (r d) := by
    obtain ⟨i,hi,eq⟩ := cy.exists_pow_eq dm (show e ∈ s by simp [s,he])
    have lim : i < 3 := by omega
    interval_cases i
    · left; simpa only [pow_zero,Equiv.Perm.one_apply] using eq.symm
    · right; left; simpa only [pow_one] using eq.symm
    · right; right; simpa only [pow_two,Equiv.Perm.mul_apply] using eq.symm
  have tri (e : G.Dart) (he : e.fst = d.fst) (v : size r e = 3) : e = r (r d) := by
    have cs := cross_size r d
    rcases three e he with rfl|rfl|eq <;> unfold Pair at sides <;> omega
  refine ⟨ret',third,prev,tri,?_⟩
  simp only [marked,decide_eq_true_eq]
  refine ⟨?_,fun hh => ⟨d,rfl,hh⟩⟩
  rintro ⟨e,he,ee⟩
  have p' := ee.1
  rw [cross_size] at p'
  rcases three e he with rfl|rfl|rfl
  · exact ee
  · unfold Pair at p'; omega
  · unfold Pair at p'; omega

include hr in
private theorem front_root (d : G.Dart) : (r d).fst = d.fst :=
  ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem succ_size (d : G.Dart) : size r (P r d) = size r d :=
  congrArg (min 14) (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

theorem incoming (d : G.Dart) : (P r).symm d = (r.symm d).symm :=
  (P r).injective (by rw [Equiv.apply_symm_apply]; change d = r (r.symm d).symm.symm; simp)

include hr hf hd hk in
theorem flag_source (d : G.Dart) (sides : Pair (size r d) (size r d.symm)) :
    let e := rsp r d
    let q := (P r).symm d
    (flag r d.fst ↔ size r (r.symm e) = 11) ∧
    (flag r d.fst ↔ size r ((P r ((P r) d.symm)).symm) = 11) ∧
    (flag r d.fst ↔ size r (((P r).symm q).symm) = 11) ∧
    (size r d.symm = 13 → (flag r d.fst ↔ sorted (word r e) = [3,11,13])) := by
  let e := rsp r d
  let q := (P r).symm d
  have D := data r hr hf hd hk d sides
  have a : P r e = r (r d) := congrArg r (r d).symm_symm
  have b : P r (P r e) = r q := by rw [a,←D.before]; rw [show q = (r.symm d).symm from incoming r _]; rfl
  have se : size r e = 3 := (cross_size r (r d)).trans D.third
  have close : P r (P r (P r e)) = e := dart_lap r se (by decide)
  rw [b] at close
  have hprev : r.symm e = (r q).symm := by rw [←close]; exact r.symm_apply_apply _
  have qsize : size r q = size r d := by simpa [q] using (succ_size r q).symm
  have tri : flag r d.fst ↔ size r (r.symm e) = 11 := by
    have id : size r (P r (r (r d))).symm = size r (r.symm e) := by rw [←a,b,hprev]
    constructor
    · rintro ⟨u,hu,hs,ho⟩
      rwa [D.triangle u hu hs,id] at ho
    · intro h
      exact ⟨r (r d),(front_root r hr _).trans (front_root r hr _),D.third,id.trans h⟩
  have F := word_facts r hr hd
  have f := of_decide_eq_true (checked r hr hf hd hk e)
  have g := of_decide_eq_true (checked r hr hf hd hk q)
  have firstQ : size r (r q) = 3 := (congrArg (size r) b).symm.trans
    ((succ_size r (P r e)).trans ((succ_size r e).trans se))
  have nextE : size r (r e) = size r d.symm := by
    rw [←cross_size,show e = (r d).symm from rfl,SimpleGraph.Dart.symm_symm,cross_size]
  have sides' := sides
  unfold Pair at sides'
  have U := f.2.2.1 (by rw [(F _).one,nextE]; omega) (by rw [(F _).zero,se])
  have V := g.2.1 (by rw [(F _).zero,qsize]; omega) (by rw [(F _).one,firstQ])
  simp only [(F _).two,(F _).last] at U V
  refine ⟨tri,?_,?_,?_⟩
  · have e1 : P r d.symm = r d := congrArg r d.symm_symm
    rw [e1,show P r (r d) = r e from rfl,cross_size]
    exact tri.trans U.symm
  · rw [incoming r q,SimpleGraph.Dart.symm_symm]
    rw [hprev,cross_size] at tri
    exact tri.trans V
  · intro h
    have cc := f.2.2.2 (by rw [(F _).one,nextE,h]) (by rw [(F _).zero,se])
    rw [(F _).last] at cc
    exact tri.trans cc

end OMA.Ghidelli.ElevenFinal.Blue

-- ElevenFinalMark
namespace OMA.Ghidelli.ElevenFinal.Blue
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Band
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev markStep := faceSuccessor r

variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
private theorem swapped {a b} (h : Pair a b) : Pair b a := h.elim (fun hh => Or.inr hh.symm) (fun hh => Or.inl hh.symm)

private theorem uncapped (e : G.Dart) {k : ℕ} (h : k < 14) : size r e = k ↔ faceSize r e = k := by
  unfold size; omega

include hr hf hd hk in
theorem edge_formula (e : G.Dart) {N M : ℕ} (pair : Pair N M) (fs : faceSize r e = N) :
    edge r e ↔ (faceSize r e.symm = M ∧ faceSize r (((markStep r).symm ((markStep r).symm e)).symm) = 11 ∧
      faceSize r ((markStep r (markStep r e)).symm) = 11) := by
  have ns : N < 14 ∧ M < 14 := by unfold Pair at pair; omega
  have N' := (uncapped r e ns.1).mpr fs
  have basis : Pair (size r e) (size r e.symm) ↔ faceSize r e.symm = M := by
    rw [N',←uncapped r e.symm ns.2]
    unfold Pair at pair ⊢
    omega
  by_cases sh : faceSize r e.symm = M
  · have eq := basis.mpr sh
    have l := (flag_source r hr hf hd hk e eq).2.2.1
    have rev : Pair (size r e.symm) (size r e.symm.symm) := by simpa using swapped eq
    have t := (flag_source r hr hf hd hk e.symm rev).2.1
    simp only [SimpleGraph.Dart.symm_symm] at t
    change flag r e.snd ↔ size r ((markStep r (markStep r e)).symm) = 11 at t
    unfold edge
    simp only [eq,true_and,sh,l,t,uncapped r _ (by decide : 11 < 14)]
  · exact ⟨fun h => (sh (basis.mp h.1)).elim,fun h => (sh h.1).elim⟩

def sideMark {N : ℕ} [NeZero N] (u : Fin N → ℕ) (M : ℕ) (i : Fin N) :=
  u i == M && u (i-2) == 11 && u (i+2) == 11

include hr hf hd hk in
theorem mark_tape {N M : ℕ} [NeZero N] (pair : Pair N M) (d : Fin N → G.Dart)
    (step : ∀ i, d (i+1) = markStep r (d i)) (fs : ∀ i, faceSize r (d i) = N)
    (i : Fin N) (hit : Costs.left r (d i) = M ∨ Costs.right r (d i) = M) :
    marked r (d i).fst = (sideMark (fun j => Costs.left r (d j)) M i ||
      sideMark (fun j => Costs.left r (d j)) M (i+1)) := by
  let u j := Costs.left r (d j)
  let q j := (markStep r).symm (d j)
  have pre j : q j = d (j-1) := by
    change (markStep r).symm (d j) = _
    rw [←sub_add_cancel j 1,step,Equiv.symm_apply_apply,sub_add_cancel]
  have after j : q (j+1) = d j := by simp [q,step]
  have left j : faceSize r (q j).symm = u j := by
    simp only [q,incoming,SimpleGraph.Dart.symm_symm,u,Costs.left]
  have two : (1 : Fin N)+1 = 2 := by
    apply Fin.ext
    change ((1 % N + 1 % N) % N) = 2 % N
    rw [←Nat.add_mod]
  have minus j : (markStep r).symm ((markStep r).symm (q j)) = q (j-2) := by
    rw [pre j,show (markStep r).symm (d (j-1)) = d (j-1-1) from pre _,sub_sub,two]
  have plus j : markStep r (markStep r (q j)) = q (j+2) := by
    rw [show markStep r (q j) = d j from (markStep r).apply_symm_apply _,←step,show j+2=(j+1)+1 by rw [add_assoc,two],after]
  have test j : sideMark u M j = true ↔ edge r (q j) := by
    have fq : faceSize r (q j) = N := pre j ▸ fs _
    rw [edge_formula r hr hf hd hk _ pair fq,minus,plus,left,left,left]
    simp only [sideMark,Bool.and_eq_true,beq_iff_eq,and_assoc]
  have rsource := ((hr _ _).mp (Equiv.Perm.SameCycle.rfl.symm_apply_right (f := r) (x := d i))).symm
  have source : (q i).symm.fst = (d i).fst := by simpa only [q,incoming,SimpleGraph.Dart.symm_symm] using rsource
  have esize := (uncapped r (d i) (by unfold Pair at pair; omega : N < 14)).mpr (fs i)
  have mm : M < 14 := by unfold Pair at pair; omega
  have root (e : G.Dart) (he : e.fst = (d i).fst) (h : edge r e) : marked r (d i).fst = true := by
    classical
    exact decide_eq_true ⟨e,he,h⟩
  apply Bool.eq_iff_iff.mpr
  change marked r (d i).fst = true ↔ (sideMark u M i || sideMark u M (i+1)) = true
  rw [Bool.or_eq_true,test,test,after]
  constructor
  · intro marked'
    rcases hit with L|R
    · have qq : size r (q i).symm = M := (uncapped r _ mm).mpr ((left i).trans L)
      have qs : size r (q i) = N := (uncapped r _ (by unfold Pair at pair; omega)).mpr (pre i ▸ fs _)
      have op : Pair (size r (q i).symm) (size r (q i).symm.symm) := by simpa only [qq,SimpleGraph.Dart.symm_symm,qs] using swapped pair
      apply Or.inl
      exact (reverse r _).mp ((data r hr hf hd hk _ op).marked_iff.mp (source ▸ marked'))
    · have other : size r (d i).symm = M := by rw [cross_size]; exact (uncapped r _ mm).mpr R
      exact Or.inr ((data r hr hf hd hk _ (esize ▸ other ▸ pair)).marked_iff.mp marked')
  · rintro (h|h)
    · exact root _ source ((reverse r _).mpr h)
    · exact root _ rfl h

end OMA.Ghidelli.ElevenFinal.Blue

-- ElevenFinalBoundary
namespace OMA.Ghidelli.ElevenFinal.Boundary
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Costs
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

noncomputable def pay (d : G.Dart) := Budget.bigPay (faceVector r d.fst) (curvature r d.fst)
  (Blue.marked r d.fst) (left r d) (faceSize r d) (right r d)

noncomputable def walk {N : ℕ} (a : G.Dart) (i : Fin N) := ((p r)^i.val) a

theorem next {N : ℕ} [NeZero N] (a : G.Dart) (ha : faceSize r a = N) (i : Fin N) :
    walk r a (i+1) = p r (walk r a i) := by
  classical
  have cy := Nonagon.orbit_cycle (p r) a _ (fun _ => mem_boundaryDarts r)
  have am := (mem_boundaryDarts r (a := a)).mpr Equiv.Perm.SameCycle.rfl
  change ((p r)^(i+1).val) a = p r (((p r)^i.val) a)
  rw [←Equiv.Perm.mul_apply,←pow_succ']
  apply (cy.pow_apply_eq_pow_apply am).mpr
  simp [(card_boundaryDarts r a).trans ha,Fin.val_add,Nat.ModEq]

theorem face {N : ℕ} (a : G.Dart) (ha : faceSize r a = N) (i : Fin N) : faceSize r (walk r a i) = N :=
  (faceSize_eq_of_sameCycle r (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)).symm.trans ha

open Classical in
theorem sum_face {T : Type} [AddCommMonoid T] {N : ℕ} (a : G.Dart) (ha : faceSize r a = N) (f : G.Dart → T) :
    ∑ d ∈ boundaryDarts r a, f d = ∑ i : Fin N, f (walk r a i) := by
  classical
  have cy := Nonagon.orbit_cycle (p r) a _ (fun _ => mem_boundaryDarts r)
  have am := (mem_boundaryDarts r (a := a)).mpr Equiv.Perm.SameCycle.rfl
  have card := (card_boundaryDarts r a).trans ha
  symm
  apply Finset.sum_nbij (fun i : Fin N => walk r a i)
  · intro i _
    exact cy.1.mapsTo.iterate i.val am
  · intro i _ j _ eq
    apply Fin.ext
    simpa only [card,Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using (cy.pow_apply_eq_pow_apply am).mp eq
  · intro e em
    obtain ⟨i,hi,eq⟩ := cy.exists_pow_eq am em
    exact ⟨⟨i,card ▸ hi⟩,Finset.mem_univ _,eq⟩
  · simp

private def tag (a : ℕ) := if a ≤ 4 then 0 else if a = 11 then 1 else 2

private theorem tag_small (k : ℕ) : tag k = 0 ↔ k ≤ 4 := by unfold tag; split_ifs <;> simp_all

private theorem tag_11 (k : ℕ) : tag k = 1 ↔ k = 11 := by
  unfold tag
  split_ifs <;> simp_all
  omega

variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
open Classical in
include hr hf hd hk in
theorem thirteen (a : G.Dart) (ha : faceSize r a = 13) : 0 < ∑ d ∈ boundaryDarts r a, pay r d := by
  let d := walk r (N := 13) a
  let u i := left r (d i)
  let s i := tag (u i)
  have nx := next r a ha
  have fs := face r a ha
  have succ i : u (i+1) = right r (d i) := by simp only [u,d,nx,Costs.left_succ]
  have th := Thirteen.face_positive r hr hf hd hk a ha
  change 0 < ∑ i, (curvature r (d i).fst - 2/209) * Thirteen.weight s i (faceVector r (d i).fst) at th
  rw [sum_face r a ha]
  change 0 < ∑ i, pay r (d i)
  have eq (i : Fin 13) : pay r (d i) = (curvature r (d i).fst - 2/209) * Thirteen.weight s i (faceVector r (d i).fst) := by
    have blue (j : Fin 13) : Thirteen.blue s j = Blue.sideMark u 11 j := by
      apply Bool.eq_iff_iff.mpr
      simp only [Thirteen.blue,Blue.sideMark,Bool.and_eq_true,beq_iff_eq,s,tag_11]; tauto
    change Budget.bigPay _ _ _ (u i) (faceSize r (d i)) (right r (d i)) = _
    rw [Budget.bigPay,fs,Thirteen.weight,←succ,blue,blue]
    simp only [s,tag_small,tag_11]
    by_cases h : u i = 11 ∨ u (i+1) = 11
    · have mark := Blue.mark_tape r hr hf hd hk (N := 13) (M := 11) (Or.inr ⟨rfl,rfl⟩) d nx fs i
        (by simpa only [←succ] using h)
      simp only [mark,u]
      norm_num
    · simp [h]
  simpa only [eq] using th

open Classical in
include hr hf hd hk in
theorem mixed11 (a : G.Dart) (ha : faceSize r a = 11)
    (mixed : ∃ e ∈ boundaryDarts r a, faceVector r e.fst ∉ Mixed.low) : 0 < ∑ d ∈ boundaryDarts r a, pay r d := by
  classical
  let d := walk r (N := 11) a
  let s i := left r (d i)
  have nx := next r a ha
  have fs (i : Fin 11) : faceSize r (d i) = 11 := face r a ha i
  have succ i : s (i+1) = right r (d i) := by simp only [s,d,nx,Costs.left_succ]
  obtain ⟨e,mem,v⟩ := mixed
  have cy := Nonagon.orbit_cycle (p r) a _ (fun _ => mem_boundaryDarts r)
  obtain ⟨i,hi,eq⟩ := cy.exists_pow_eq ((mem_boundaryDarts r (a := a)).mpr Equiv.Perm.SameCycle.rfl) mem
  have lim : i < 11 := (card_boundaryDarts r a).trans ha ▸ hi
  have existsI : ∃ j : Fin 11, faceVector r (d j).fst ∉ Mixed.low :=
    ⟨⟨i,lim⟩,show faceVector r (((p r)^i) a).fst ∉ Mixed.low from eq ▸ v⟩
  have th := Mixed.face_positive r hr hf hd hk a ha existsI
  change 0 < ∑ i, (curvature r (d i).fst - 2/209) * Mixed.weight (faceVector r (d i).fst) (Mixed.blue s i || Mixed.blue s (i+1)) at th
  rw [sum_face r a ha]
  change 0 < ∑ i, pay r (d i)
  have eq (i : Fin 11) : pay r (d i) = (curvature r (d i).fst - 2/209) *
      Mixed.weight (faceVector r (d i).fst) (Mixed.blue s i || Mixed.blue s (i+1)) := by
    change Budget.bigPay _ _ _ _ (faceSize r (d i)) _ = _
    simp only [Budget.bigPay,fs,if_true]
    by_cases special : faceVector r (d i).fst = [3,11,13]
    · have F := Band.word_facts r hr hd (d i)
      have pm : (Band.word r (d i)).Perm [3,11,13] := by simpa [Band.vector,special] using F.perm
      have hd0 : (Band.word r (d i))[0]! = 11 := by rw [F.zero]; simp [Band.size,fs]
      have test : ∀ w ∈ ([3,11,13] : List ℕ).permutations', w[0]! = 11 → Band.outerSize w = 13 ∨ w[1]! = 13 := by decide
      have h := test _ (List.mem_permutations'.mpr pm) hd0
      rw [F.last,F.one] at h
      unfold Band.size at h
      have hit : left r (d i) = 13 ∨ right r (d i) = 13 := by unfold left right; omega
      rw [Blue.mark_tape r hr hf hd hk (N := 11) (M := 13) (Or.inl ⟨rfl,rfl⟩) d nx fs i hit]
      rfl
    · simp only [Mixed.weight,if_neg special]
  simpa only [eq] using th

end OMA.Ghidelli.ElevenFinal.Boundary

-- HeartSeedElevenPay
namespace OMA.Ghidelli.HeartSeed.Full
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open MediumFace ElevenFinal ElevenFinal.Costs Classical
def fiveRate : FaceTransfers.Rule := { FaceTransfers.five with toll :=
    ![![0,7097,10723,1853],![7097,23760,-5940,2930],![10723,-5940,23760,14890],![1853,2930,14890,6020]] }

def nineteenRate : FaceTransfers.Rule where
  size := 19
  label | 3 => 1 | 4 => 2 | 5 => 3 | _ => 0
  toll := ![![0,0,8982,7984],![0,0,7984,8982],![8982,7984,17964,-998],![7984,8982,-998,17964]]
  rebate := 0

set_option maxHeartbeats 3000000 in
private theorem valid19 : nineteenRate.Valid := by
  apply OMA.Ghidelli.FaceTransfers.Rule.certify nineteenRate (OMA.Ghidelli.FaceTransfers.Rule.Steps.join (OMA.Ghidelli.FaceTransfers.Rule.Steps.join OMA.Ghidelli.FaceTransfers.eightSteps OMA.Ghidelli.FaceTransfers.eightSteps) (OMA.Ghidelli.FaceTransfers.Rule.Steps.join OMA.Ghidelli.FaceTransfers.twoSteps OMA.Ghidelli.FaceTransfers.Rule.Steps.one)) rfl
  decide +kernel

def fivePay (waive : Bool) (a x b : ℕ) : ℚ :=
  if waive && x == 5 && a == 4 && b == 4 then 0 else fiveRate.share a x b

def other (v : List ℕ) (K : ℚ) (waive : Bool) (a x b : ℕ) :=
  if x = 3 then Budget.otherPay v K waive a x b
  else (fivePay waive a x b + nineteenRate.share a x b) * (1260/1000000 : ℚ) + FaceTransfers.nine.share a x b

private def fiveInt (u a b v : Fin 4) :=
  if a = 1 ∧ b = 1 ∧ u ≠ 2 ∧ v ≠ 2 then (0 : ℤ) else fiveRate.toll a b

private theorem five_checked : ∀ u a b c v : Fin 4, 0 ≤ fiveInt v u a b + fiveInt u a b c +
    fiveInt a b c v + fiveInt b c v u + fiveInt c v u a := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

noncomputable def pent (d : G.Dart) := fivePay (safe5 r d) (left r d) (faceSize r d) (right r d)

private theorem pent_formula (e : G.Dart) (h : faceSize r e = 5) :
    pent r e = (fiveInt (FaceTransfers.five.label (left r ((p r).symm e))) (FaceTransfers.five.label (left r e))
      (FaceTransfers.five.label (right r e)) (FaceTransfers.five.label (right r (p r e))) : ℚ)/1260 := by
  have tag (a : ℕ) : FaceTransfers.five.label a = 1 ↔ a = 4 := by
    simp only [FaceTransfers.five]; split <;> simp_all
  have safe : safe5 r e = (FaceTransfers.five.label (left r ((p r).symm e)) != 2 && FaceTransfers.five.label (right r (p r e)) != 2) := rfl
  simp only [pent,fivePay,safe,h,beq_self_eq_true,Bool.and_true,Bool.and_eq_true,
    bne_iff_ne,beq_iff_eq,FaceTransfers.Rule.share,show fiveRate.size = 5 from rfl,
    if_true,show fiveRate.rebate = 0 from rfl,sub_zero,fiveInt,show fiveRate.label = FaceTransfers.five.label from rfl,tag]
  split_ifs <;> simp_all

open Classical in
theorem pent_total : 0 ≤ ∑ e, pent r e := by
  classical
  have localSum (e : G.Dart) : 0 ≤ ∑ i ∈ Finset.range 5, pent r (((p r)^i) e) := by
    let d (i : ℕ) := ((p r)^i) e
    have succ (i) : d (i+1) = p r (d i) := by simp [d,pow_succ',Equiv.Perm.mul_apply]
    have fs (i) : faceSize r (d i) = faceSize r e :=
      (faceSize_eq_of_sameCycle r (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)).symm
    by_cases five : faceSize r e = 5
    · have lap := (Nonagon.orbit_cycle (p r) e _ (fun _ => mem_boundaryDarts r)).pow_card_apply
        ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
      rw [card_boundaryDarts,five] at lap
      have close : d 5 = d 0 := by simpa [d] using lap
      let z (i : ℕ) := FaceTransfers.five.label (left r (d i))
      have seq (i) : right r (d i) = left r (d (i+1)) := by rw [succ,left_succ]
      have back (i) : (p r).symm (d (i+1)) = d i := by rw [succ,Equiv.symm_apply_apply]
      have b0 : (p r).symm (d 0) = d 4 := close ▸ back 4
      have close2 : d 6 = d 1 := by rw [show d 6 = p r (d 5) from succ 5,close,←succ]
      have fee (i) := pent_formula r (d i) ((fs i).trans five)
      have base := five_checked (z 0) (z 1) (z 2) (z 3) (z 4)
      have q : (0:ℚ) ≤ (fiveInt (z 4) (z 0) (z 1) (z 2) : ℚ) + fiveInt (z 0) (z 1) (z 2) (z 3) +
          fiveInt (z 1) (z 2) (z 3) (z 4) + fiveInt (z 2) (z 3) (z 4) (z 0) +
          fiveInt (z 3) (z 4) (z 0) (z 1) := by exact_mod_cast base
      change 0 ≤ ∑ i ∈ Finset.range 5, pent r (d i)
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,fee,b0,back,←succ,seq]
      norm_num1
      dsimp only [z] at q
      rw [close,close2]
      linarith only [q]
    · have zero (i) : pent r (d i) = 0 := by
        simp [pent,fivePay,FaceTransfers.Rule.share,fs,five,show fiveRate.size = 5 from rfl]
      change 0 ≤ ∑ i ∈ Finset.range 5, pent r (d i)
      simp [zero]
  have all := Finset.sum_nonneg (s := Finset.univ) (fun e _ => localSum e)
  rw [Finset.sum_comm] at all
  have shift (i : ℕ) : (∑ e, pent r (((p r)^i) e)) = ∑ e, pent r e := Equiv.sum_comp _ _
  simp only [shift,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  exact nonneg_of_mul_nonneg_right all (by norm_num)

noncomputable def otherActual (waive : Fin n → Bool) (d : G.Dart) :=
  other (faceVector r d.fst) (curvature r d.fst) (waive d.fst) (left r d) (faceSize r d) (right r d)

theorem other_budget (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (waive : Fin n → Bool)
    (ok : ∀ d, waive d.fst = true → faceSize r d = 5 → left r d = 4 → right r d = 4 → safe5 r d = true) :
    ∑ e, unusedTip r e + ∑ e, unspentSeven r e ≤ ∑ e, otherActual r waive e := by
  classical
  have pay (e : G.Dart) : OMA.Ghidelli.ElevenFinal.Medium.enter r e + OMA.Ghidelli.ElevenFinal.Medium.leave r e + OMA.Ghidelli.ElevenFinal.Medium.tip r e + unusedTip r e + unspentSeven r e +
      (pent r e + nineteenRate.charge r e)*(1260/1000000) + FaceTransfers.nine.charge r e ≤ otherActual r waive e := by
    let a := left r e
    let b := side r e
    let m := side r (p r e)
    by_cases tri : faceSize r e = 3
    · have h5 : pent r e = 0 := by simp [pent,fivePay,FaceTransfers.Rule.share,tri,fiveRate,FaceTransfers.five]
      have h9 : FaceTransfers.nine.charge r e = 0 := by simp [FaceTransfers.Rule.charge,FaceTransfers.Rule.share,tri,FaceTransfers.nine]
      have h19 : nineteenRate.charge r e = 0 := by simp [FaceTransfers.Rule.charge,FaceTransfers.Rule.share,tri,nineteenRate]
      have good (h : 14 ≤ m) : (Bad a ∧ Bad b) ↔ (Budget.bad a && Budget.bad b) = true := by
        have no := OMA.Ghidelli.ElevenFinal.Medium.short_tip r hr hf hd hk e tri h
        change a ≠ 11 ∧ b ≠ 11 at no
        simp [Bad,Budget.bad]; omega
      rw [h5,h9,h19]
      by_cases seven : faceVector r e.fst = [3,7,7] ∧ faceSize r e = 3 ∧ side r (faceSuccessor r e) = 5 ∧
          faceSize r (r.symm e) = 7 ∧ faceSize r (r e) = 7
      · obtain ⟨ve,_,op,a₇,b₇⟩ := seven
        have K := (faceVector_spec r e.fst hf).2.2.2
        rw [ve] at K; norm_num at K
        have rr : side r e = 7 := (OMA.Ghidelli.ElevenFinal.Medium.across r e).trans b₇
        norm_num [otherActual,other,Budget.otherPay,OMA.Ghidelli.ElevenFinal.Medium.enter,OMA.Ghidelli.ElevenFinal.Medium.leave,OMA.Ghidelli.ElevenFinal.Medium.tip,unusedTip,unusedSpecial,
          unspentSeven,ve,K,tri,op,left,right,a₇,b₇,rr,Bad,Budget.bad,Budget.medium,extra,special,p]
      rw [unspentSeven,if_neg seven]
      simp only [otherActual,other,if_true,Budget.otherPay,zero_mul,add_zero,OMA.Ghidelli.ElevenFinal.Medium.enter,OMA.Ghidelli.ElevenFinal.Medium.leave,OMA.Ghidelli.ElevenFinal.Medium.tip,unusedTip,unusedSpecial,tri,true_and,
        ←OMA.Ghidelli.ElevenFinal.Medium.across]
      rw [show faceSize r (r e) = side r e from (OMA.Ghidelli.ElevenFinal.Medium.across r e).symm]
      exact OMA.Ghidelli.ElevenFinal.Medium.split_rule m (Bad a ∧ Bad b) ((Budget.bad a && Budget.bad b) = true) good
        ((if Budget.medium b then endpoint a (curvature r e.fst) else 0) +
         (if Budget.medium a then endpoint b (curvature r e.fst) else 0))
        (special (faceVector r e.fst) (curvature r e.fst)) (extra (faceVector r e.fst) a 3 b)
    · have a₅ : pent r e ≤ fivePay (waive e.fst) (left r e) (faceSize r e) (right r e) := by
        unfold pent fivePay
        by_cases hh : faceSize r e = 5 ∧ left r e = 4 ∧ right r e = 4
        · obtain ⟨h₁,h₂,h₃⟩ := hh
          simp only [h₁,h₂,h₃,beq_self_eq_true,Bool.and_true]
          have := ok e
          cases w : waive e.fst <;> cases z : safe5 r e  <;> simp_all
          norm_num [FaceTransfers.Rule.share,fiveRate,FaceTransfers.five]
        · have off : ¬(faceSize r e = 5 ∧ left r e = 4 ∧ right r e = 4) := hh
          simp only [Bool.and_eq_true,beq_iff_eq]
          split_ifs <;> tauto
      simp only [OMA.Ghidelli.ElevenFinal.Medium.enter,OMA.Ghidelli.ElevenFinal.Medium.leave,OMA.Ghidelli.ElevenFinal.Medium.tip,unusedTip,unusedSpecial,unspentSeven,otherActual,other,tri,false_and,and_false,if_false,
        extra,if_pos tri,zero_add]
      simp only [Costs.left,Costs.right,FaceTransfers.Rule.charge] at *
      linarith only [a₅]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => pay e)
  have med := Finset.sum_nonneg (s := Finset.univ) (fun e _ => OMA.Ghidelli.ElevenFinal.Medium.positive r hr hf hd hk e)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp] at sum med
  have twice : (∑ e, OMA.Ghidelli.ElevenFinal.Medium.tip r (p r (p r e))) = ∑ e, OMA.Ghidelli.ElevenFinal.Medium.tip r e := Equiv.sum_comp (p r*p r) _
  rw [twice] at med
  have pentNN := pent_total r
  have nn₉ := FaceTransfers.nine.nonneg r ElevenFinal.Rules.valid.1 (by decide)
  have nn₁₉ := nineteenRate.nonneg r valid19 (by decide)
  simp only [←Finset.sum_mul,Finset.sum_add_distrib] at sum
  linarith only [sum,med,pentNN,nn₉,nn₁₉]

end OMA.Ghidelli.HeartSeed.Full

-- ElevenFinalBandLap
namespace OMA.Ghidelli.ElevenFinal.Band
set_option maxHeartbeats 1500000 in
private def rowBound (weight : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, lower, upper =>
    decide (lower % 65536 + 8192 ≤ weight + upper % 65536) &&
      rowBound weight n (lower >>> 16) (upper >>> 16)

private theorem rowBound_sound {weight n lower upper j : ℕ} (h : rowBound weight n lower upper = true)
    (hj : j < n) :
    (lower >>> (16*j)) % 65536 + 8192 ≤ weight + (upper >>> (16*j)) % 65536 := by
  induction n generalizing lower upper j with
  | zero => omega
  | succ n ih =>
    simp only [rowBound,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨head,tail⟩ := h
    cases j with
    | zero => simpa using head
    | succ j =>
      have bound := ih tail (Nat.lt_of_succ_lt_succ hj)
      simpa only [show 16*(j+1) = 16+16*j by omega,Nat.shiftRight_add] using bound

private def minor (m a b : Array ℕ) (i n k : ℕ) :=
  (List.range k).all fun t =>
    rowBound ((a[i]! >>> (16*t)) % 65536) n m[i]! b[t]!

private theorem certify {m a b : Array ℕ} {i n k} (h : minor m a b i n k = true)
    {j t : ℕ} (hj : j < n) (ht : t < k) : at2 m i j ≤ at2 a i t + at2 b t j := by
  have hr := rowBound_sound (List.all_eq_true.mp h t (List.mem_range.mpr ht)) hj
  unfold at2
  omega

private def m1r0 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f381f382ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed81f382ed8200020642ed82ed82ed82eae2ed82ed8239d2ed8

private def m1r1 : ℕ := 0x23842ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed81f382ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f381f382ed82ed8238422bc2ed82ed82ed8239d2eae2ed82ed821f42ed8

private def m1r2 : ℕ := 0x30b7224330b730b730b730b72fa02fa02fa02fa02fa02fa02fa02fa0306821172cce2fa02fa02fa030b730b7306830682fa030682fa030682fa02fa02fa030b72fa030682fa02fa02fa02fa02fa02fa030b72117211730682fa0230b2eae2fa02fa0211730b7

private def m1r3 : ℕ := 0x2ed82ed82ed82ed82ed822bc2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed820002ed82ed82ed81f382ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r4 : ℕ := 0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02cce2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02eae2fa02fa0244c2fa0

private def m1r5 : ℕ := 0x2ed82ed822bc244c23842ed81f381f382ed820002ed81f382ed82ed82ed82ed82cce2ed82ed82ed822bc2ed82ed820002ed82ed82ed820002ed82ed81f382ed82ed820001f382ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82eae2ed82ed82ed82384

private def m1r6 : ℕ := 0x2ed82ed827082ed82ed82ed820002ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed820c82ed82ed82ed82ed82ed82ed82ed82ed82ed8244c23842ed82ed82ed82ed82ed82ed82ed82ed820c82ed82ed82eae2ed82ed82ed8244c

private def m1r7 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed81f382ed81f382ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82eae2ed82ed82ed82ed8

private def m1r8 : ℕ := 0x30b730b730b730b730b730b72fa02fa02fa02fa02fa02fa02fa02fa030682fa02cce2fa021172fa030b730b7306830682fa030682fa030682fa02fa02fa030b72fa030682fa02fa02fa02fa02fa02fa030b72fa02fa030682fa030b72eae2fa021172fa030b7

private def m1r9 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82eae1f382ed82ed82ed8

private def m1r10 : ℕ := 0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa0

private def m1r12 : ℕ := 0x23842ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed81f382ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82ed8239d2eae2ed82ed821f42ed8

private def m1r13 : ℕ := 0x2ed82ed8270828342ed82ed82ed82ed82ed823e82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed8244c23842ed82ed82ed82ed82ed82ed82ed82ed827d02ed82ed82eae2ed82ed82ed827d0

private def m1r14 : ℕ := 0x2ed82ed822bc2ed827d02ed82ed823842ed82ed82ed823842ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed820001f382ed82ed82ed82ed82ed82ed82ed82ed823842ed82ed82eae2ed82ed82ed82384

private def m1r15 : ℕ := 0x23842ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed81f382ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f381f382ed82ed82ed82ed82ed82ed82ed8239d2eae2ed82ed821f42ed8

private def m1r16 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed820642ed82ed82ed82ed82ed82ed81f382ed82ed82ed8212c2ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r17 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r18 : ℕ := 0x2ed82ed8238427d02ed82ed82ed82ed82ed823842ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed8244c2ed82ed82ed82ed82ed820c820002ed82ed82ed82ed82ed82ed82ed82ed8244c2ed82ed82eae2ed82ed82ed8244c

private def m1r20 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r21 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r22 : ℕ := 0x2ed82ed82708244c23842ed820001f382ed820002ed81f382ed82ed82ed82ed82cce2ed82ed82ed822bc2ed82ed820c82ed82ed82ed820002ed82ed81f382ed82ed8244c23842ed82ed82ed82ed82ed82ed82ed82ed820c82ed82ed82eae2ed82ed82ed8244c

private def m1r23 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed820001f382ed82ed823e82eae2ed82ed823842ed8

private def m1r24 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed820c82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r25 : ℕ := 0x2ed82ed82640244c23842ed81f381f382ed820002ed81f382ed82ed82ed82ed82cce2ed82ed82ed822bc2ed82ed820002ed82ed82ed820002ed82ed82ed82ed82ed8238422bc2ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82eae2ed82ed82ed82384

private def m1r27 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed8200020642ed82ed82ed82eae2ed82ed8239d2ed8

private def m1r28 : ℕ := 0x2ed82ed82708244c23842ed820001f382ed820002ed81f382ed82ed82ed82ed82cce2ed82ed82ed822bc2ed82ed820c82ed82ed82ed820002ed82ed82ed82ed82ed8244c23842ed82ed82ed82ed82ed82ed82ed82ed820c82ed82ed82eae2ed82ed82ed8244c

private def m1r29 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed820002ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r32 : ℕ := 0x30b730b730b730b730b730b72fa02fa02fa02fa02fa02fa02fa02fa030682fa02cce21172fa02fa030b730b7306830682fa030682fa030682fa02fa02fa030b72fa030682fa02fa02fa02fa02fa02fa030b72fa02fa030682fa030b72eae2fa02fa02fa030b7

private def m1r33 : ℕ := 0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01d2e2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa01f0e2fa02fa02fa02fa0

private def m1r34 : ℕ := 0x2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02cce2fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa02fa020002fa02fa02fa02eae2fa02fa02fa02fa0

private def m1r35 : ℕ := 0x2ed82ed826402ed82ed82ed81f3820002ed82ed82ed820002ed82ed82ed82ed82cce2ed82ed82ed823842ed82ed820002ed82ed82ed820c82ed82ed82ed82ed82ed8238422bc2ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82eae2ed82ed82ed82384

private def m1r40 : ℕ := 0x2ed82ed82ed823842ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82eae2ed82ed82ed823e8

private def m1r42 : ℕ := 0x2ed82ed82ed82ed823842ed82ed81f382ed82ed82ed81f382ed82ed82ed82ed82cce2ed82ed82ed822bc2ed82ed82ed82ed82ed82ed820002ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82eae2ed82ed82ed82ed8

private def m1r44 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed823e82eae2ed82ed823842ed8

private def m1r45 : ℕ := 0x23842ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82cce2ed82ed81f382ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed8239d2eae2ed82ed821f42ed8

private def m1r47 : ℕ := 0x2ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed82ed81f382ed82ed82ed82cce2ed82ed82ed82ed82ed82ed82ed82ed820002ed82ed82ed82ed82ed82ed81f382ed82ed82ed82ed82ed81f381f382ed8200020642ed82ed82ed82eae2ed82ed8239d2ed8

private def m1 : Array ℕ := #[m1r0,m1r1,m1r2,m1r3,m1r4,m1r5,m1r6,m1r7,m1r8,m1r9,m1r10,m1r10,m1r12,m1r13,m1r14,m1r15,m1r16,m1r17,m1r18,m1r14,m1r20,m1r21,m1r22,m1r23,m1r24,m1r25,m1r18,m1r27,m1r28,m1r29,m1r27,m1r8,m1r32,m1r33,m1r34,m1r35,m1r24,m1r13,m1r28,m1r7,m1r40,m1r7,m1r42,m1r27,m1r44,m1r45,m1r16,m1r47,m1r44,m1r28,m1r35]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_0 : (List.range' 0 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_6 : (List.range' 6 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_12 : (List.range' 12 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_18 : (List.range' 18 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_24 : (List.range' 24 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_30 : (List.range' 30 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_36 : (List.range' 36 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_42 : (List.range' 42 6).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm1_48 : (List.range' 48 3).all (fun i => minor m1 A B i 51 38) = true := by decide +kernel

private theorem checkm1 : (List.range 51).all (fun i => minor m1 A B i 51 38) = true := by
  change ((List.range' 0 6) ++ (List.range' 6 6) ++ (List.range' 12 6) ++ (List.range' 18 6) ++ (List.range' 24 6) ++ (List.range' 30 6) ++ (List.range' 36 6) ++ (List.range' 42 6) ++ (List.range' 48 3)).all (fun i => minor m1 A B i 51 38) = true
  simp only [List.all_append, checkm1_0, checkm1_6, checkm1_12, checkm1_18, checkm1_24, checkm1_30, checkm1_36, checkm1_42, checkm1_48, Bool.and_self]

private theorem boundm1 {i j t : ℕ} (hi : i < 51) (hj : j < 51) (ht : t < 38) : at2 m1 i j ≤ at2 A i t + at2 B t j :=
  certify (List.all_eq_true.mp checkm1 i (List.mem_range.mpr hi)) hj ht

private def m2r0 : ℕ := 0x22bc2e102640238422bc2e101f381e702e101f382e101e702e102e102e102e101e462e10217b1e7021f42e102e1020001e702e102e101f382e102e102e102e102e10238422bc2e101e701e702e102e10272126592cce20002e1022d51e461f38217b212c2384

private def m2r1 : ℕ := 0x25782e1021f4270827082e1022bc22bc2e1022bc2e1022bc2e102e102e102e1022922e10204f212c26592e102e102384212c2e102e1023842e102e1022d52e102e101f381e702e10212c212c2e102e10257824b02cce22bc2e102591229221f4204f23e822bc

private def m2r2 : ℕ := 0x249b2fef25c7268f25c72fef204f21172ed822432ed821172ed82fef2fef2fef2cce2fef222e204f249b2fef2fa02117204f2fa02ed821df2eae2ed822432fef2fa0230b22432fef204f204f2ed82ed8249b23d32cce21172ed824b42eae204f222e230b249b

private def m2r3 : ℕ := 0x26402e102708244c23842e1020001f382e1020002e101f382e102e102e102e102c062e10204f21f422bc20002e1020c82e102e102e1020002e102e102e102e102e10244c23842e102e102e102e102e102e102e102cce20c82e1026592de62e10204f24b0244c

private def m2r4 : ℕ := 0x27d02ed82708244c23842ed820001f382ed820002ed81f382ed82ed82ed82ed82cce2ed82ed8238422bc2ed82ed820c823842ed82ed820002eae2ed81f382ed82ed8244c23842ed8238423842ed82ed827d027082cce20c82ed827e92eae2ed82ed82640244c

private def m2r5 : ℕ := 0x2e102e102e102e102e102e102e102e101e702e101e702e101e7022bc2e102e102c062e102e102e102e102e102e102e102e101f382e102e102e101e702e101f9c1f382e102e1022bc2e102e101e701e702e101f381e702e101e7023202de62e102e1022bc2e10

private def m2r6 : ℕ := 0x2ed82ed82ed82ed82ed82ed82e102e1020002e1020002e10200023842ed82ed82c062ed82ed82e102ed82ed82ed82ed82e1020002e102ed82eae2e102e1023e823842ed82e1023842e102e1022bc20002ed820c81f382ed8200023e82de62e102ed823842ed8

private def m2r7 : ℕ := 0x2e102e10264022bc22bc2e101f381e702e101e702e101e702e102e102e102e102c062e102e102e1021f42e102e1020002e102e102e101f382e102e102e102e102e10238422bc2e102e102e102e102e102e102e102cce20002e102e102de62e102e102e102320

private def m2r8 : ℕ := 0x31ce235a31ce31ce31ce31ce2ed82ed82ed82ed82ed82ed82ed82fef30b7222e2cce222e30b72ed831ce30682fa02fa02ed82fa02ed82fa02eae2ed82ed830042fa02fa02ed82fef2ed82ed82ed82ed831ce222e222e2fa02ed824222eae2ed830b7222e31ce

private def m2r9 : ℕ := 0x2e102e102e102e102e1021f42e102e102e102e102e102e102e102e102e102e102c062e102e102e102e102e101f382e102e102e101e702e102e102e102e102e102e102e102e102e102e102e102e102e102e102e101e702e102e102e102de62e102e102e102e10

private def m2r10 : ℕ := 0x2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2bdc2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae1f0e2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae1f0e2eae2eae2eae2dbc2eae2eae235a2eae

private def m2r12 : ℕ := 0x25782e102640276c27212e1022bc22d52e1023202e1022d52e102e102e102e102c062e10204f212c26592e102e102384212c2e102e10239d2e102e1022d52e102e10238422bc2e10212c212c2e102e10257824b02cce23842e1025912de62e10204f23e82708

private def m2r13 : ℕ := 0x325c311b3194325c325c31942e102e1023202e1023202e10270827082ed82fef2c062fef2fef2e1031942fa02ed82ed82e1027082e102ed82eae2e102e1023e823842ed82e1027082e102e1022bc2708325c27d024b02ed823202af02de62e102fef2a8c325c

private def m2r14 : ℕ := 0x2e102e102e102e102e102e102e102e1022bc2e1022bc2e1022bc22bc2e102e102c062e102e102e102e102e102e102e102e1022bc2e102e102e102e102e101f9c1f382e102e1022bc2e102e101e7022bc2e10238420642e1022bc26a42de62e102e1026402e10

private def m2r15 : ℕ := 0x25782e1021f4270827082e1022bc22bc2e1022bc2e1022bc2e102e102e102e102c062e10204f212c26592e102e102384212c2e102e1023842e102e1022d52e102e101f381e702e10212c212c2e102e10257824b02cce22bc2e1025912de62e10204f23e822bc

private def m2r16 : ℕ := 0x22bc2e1023202e1028342e102e1023e82e102e102e1023e82e102e102e102e102c062e1022431e702e102e102e102e102e102e102e102e102e102e102e102e102e1020641f9c2e102e101e702e102e102e102e102cce23e82e1022d52de62e102243212c23e8

private def m2r17 : ℕ := 0x22bc2e1022bc27082e102e102e102e102e1022bc2e102e102e102e102e102e102c062e102e101e702e102e102e102e102e102e102e1023842e102e102e102e102e1020001f382e102e101e702e102e102e102e102cce23842e1022d52de62e102e10212c2384

private def m2r18 : ℕ := 0x2ed82ed82ed82ed82ed82ed82e102e1022bc2e1022bc2e10238423842ed82ed82c062ed82ed82e102ed82ed82ed82ed82e1023842e102ed82eae2e102e10206420002ed82e1023842e102e101f3823842ed8244c212c2ed822bc276c2de62e102ed827082ed8

private def m2r20 : ℕ := 0x2e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e101e462e102e102e102e102e102e102e102e102e102e102e102e102e101e702e102e102e102e102e102e102e102e102e102e102e102cce2e102e102e101e462e102e102e102e10

private def m2r21 : ℕ := 0x2e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102c062e102e102e102e102e102e102e102e102e102e102e102e101e702e102e102e102e102e102e102e102e102e101e702e102e102cce2e102e102e102de62e102e102e102e10

private def m2r22 : ℕ := 0x2e102e102e102e102e102e102e102e101e702e101e702e101e7023842e102e102c062e102e102e102e102e102e102e102e101f382e102e102e101e702e1023e823842e102e1023842e102e1022bc1e702e101f381f382e101e7023e82de62e102e1022d52e10

private def m2r23 : ℕ := 0x27082e102640238422bc2e101f381e702e101f382e101e702e102e102e102e101e462e10204f22bc21f42e102e10200022bc2e102e101f382e102e1023202e102e10238422bc2e1022bc22bc2e102e10270826402cce20002e1027211e461f38204f25782384

private def m2r24 : ℕ := 0x2fa02fa02fa02fa02fa02fa02e102e102e102e102e102e102e102e1020c82fa02c062fa02fa02e102fa02fa02ed82ed82e102ed82e102ed82eae2e102e102f3c2e102ed82e102e102e102e102e102e102fa020002cce2ed82e102fa02de62e102fa02fa02fa0

private def m2r25 : ℕ := 0x2e102e102e102e102e102e102e102e101e702e101e702e101e7022bc2e102e102c062e102e102e102e102e102e102e102e101f382e102e102e102e102e10232022bc2e102e1022bc2e102e1021f41e702e101f381e702e101e7023202de62e102e1022bc2e10

private def m2r27 : ℕ := 0x27212e102640238422bc2e101f381e702e101f382e101e702e102e102e102e101e462e10217b22d521f42e102e10200022d52e102e101f382e102e102e102e102e10238422bc2e1022d522d52e102e10272126592cce20002e10273a1e461f38217b25912384

private def m2r28 : ℕ := 0x2e102e102e102e102e102e102e102e101e702e101e702e101e7023842e102e102c062e102e102e102e102e102e102e102e101f382e102e102e102e102e1023e823842e102e1023842e102e1022bc1e702e101f381f382e101e7023e82de62e102e1022d52e10

private def m2r29 : ℕ := 0x2e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102c062e102e102e102e1020c82e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102e102cce2e102e102e102de61e702e102e102e10

private def m2r32 : ℕ := 0x30b730b730b730b730b730b72ed82ed82ed82ed82ed82ed82ed82fef30b730b71e4530b730b72ed830b730682fa02fa02ed82fa02ed82fa02eae2ed82ed830042fa02fa02ed82fef2ed82ed82ed82ed830b72fa02cce2fa02ed830b720252ed830b730b730b7

private def m2r33 : ℕ := 0x2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce29fc2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce1f0e2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce2cce1d2e2cce2cce2cce2bdc2cce2cce235a2cce

private def m2r34 : ℕ := 0x30b730b730b730b730b730b72ed82ed82ed82ed82ed82ed82ed82ed82fa02fa02cce2fa021172ed830b730682fa02fa02ed82fa02ed82fa02eae2ed82ed830042ed82fa02ed82ed82ed82ed82ed82ed830b72ed82cce2fa02ed830b72eae2ed821172fa030b7

private def m2r35 : ℕ := 0x2e102e102e102e102e102e102e102e101f382e101f382e101f3822bc2e102e102c062e102e102e102e102e102e102e102e101f382e102e102e102e102e10232022bc2e102e1022bc2e102e1021f41f382e1020001e702e101f3823202de62e102e1022bc2e10

private def m2r40 : ℕ := 0x2e102e102e102e102e102e102e102e101e702e101e702e101f3823202e102e102c062e102e102e102e102e102e102e102e1020002e102e102e102e102e102e1022bc2e102e1023202e102e1022bc1f382e1020001f382e101e7023e82de62e102e1023842e10

private def m2r42 : ℕ := 0x2e102e102e102e102e102e102e102e101e702e101e702e101e702e102e102e102c062e102e102e102e102e102e102e102e101f382e102e102e102e102e1023e82e102e102e102e102e102e1022bc1e702e101f381f382e101e7023e82de62e102e1022d52e10

private def m2r44 : ℕ := 0x27082ed82640244c23842ed81f381f382e1020002e101f382e102e102ed82ed82c062ed8204f22bc22bc2ed82ed8200022bc2ed82e1020002eae2e1023202ed82e10238422bc2e1022bc22bc2e102e10270826402cce20002e1027212de62e10204f25782384

private def m2r45 : ℕ := 0x25782fef265927e927212fef22bc22d52e10239d2e1022d52e102e102ed82ed82c062ed8204f212c26592fa02ed82384212c2ed82e10239d2eae2e1022d52f3c2e10239d22d52e10212c212c2e102e10257824b02cce23842e1025912de62e10204f23e82708

private def m2r47 : ℕ := 0x22bc2e1022bc238422bc2e101f381e702e101f382e101e702e102e102e102e101e462e10217b1e7021f42e102e10200022d52e102e101f382e102e102e102e102e1020001f382e1022d51e702e102e10272126592cce20002e1022d51e461f38217b212c2384

private def m2 : Array ℕ := #[m2r0,m2r1,m2r2,m2r3,m2r4,m2r5,m2r6,m2r7,m2r8,m2r9,m2r10,m2r10,m2r12,m2r13,m2r14,m2r15,m2r16,m2r17,m2r18,m2r14,m2r20,m2r21,m2r22,m2r23,m2r24,m2r25,m2r18,m2r27,m2r28,m2r29,m2r27,m2r8,m2r32,m2r33,m2r34,m2r35,m2r24,m2r13,m2r28,m2r7,m2r40,m2r7,m2r42,m2r27,m2r44,m2r45,m2r16,m2r47,m2r44,m2r28,m2r35]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_0 : (List.range' 0 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_6 : (List.range' 6 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_12 : (List.range' 12 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_18 : (List.range' 18 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_24 : (List.range' 24 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_30 : (List.range' 30 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_36 : (List.range' 36 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_42 : (List.range' 42 6).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm2_48 : (List.range' 48 3).all (fun i => minor m2 m1 m1 i 51 51) = true := by decide +kernel

private theorem checkm2 : (List.range 51).all (fun i => minor m2 m1 m1 i 51 51) = true := by
  change ((List.range' 0 6) ++ (List.range' 6 6) ++ (List.range' 12 6) ++ (List.range' 18 6) ++ (List.range' 24 6) ++ (List.range' 30 6) ++ (List.range' 36 6) ++ (List.range' 42 6) ++ (List.range' 48 3)).all (fun i => minor m2 m1 m1 i 51 51) = true
  simp only [List.all_append, checkm2_0, checkm2_6, checkm2_12, checkm2_18, checkm2_24, checkm2_30, checkm2_36, checkm2_42, checkm2_48, Bool.and_self]

private theorem boundm2 {i j t : ℕ} (hi : i < 51) (hj : j < 51) (ht : t < 51) : at2 m2 i j ≤ at2 m1 i t + at2 m1 t j :=
  certify (List.all_eq_true.mp checkm2 i (List.mem_range.mpr hi)) hj ht

private def m3r0 : ℕ := 0x24b023be212c2640264021f421f421f41da821f41da821f41da822bc2d482292262f22921f87206425912d481f3822bc20641e701e7022bc1e462d48220d232022bc1e701da822bc2064206421f41da824b01e701e4621f41da82320262f25911f87220d21f4

private def m3r1 : ℕ := 0x276c229223e828fc28fc24b024b024b021f424b021f424b021f421f42d4821662486216622432320284d2d4821f42578232021f4212c25782292220d24c91ed41e70212c206421f4232023201da821f4276c21661f9c24b021f4235a248623e82243216624b0

private def m3r2 : ℕ := 0x268f2471230b281f281f230b23d323d3204f23d3204f23d3204f23d32f27234523a923452166224327702f27204f249b2243204f1f87249b2eae217b23ec22a72243204f1f8723d322432243217b204f268f21171f8723d3204f243723a9230b2166234523d3

private def m3r3 : ℕ := 0x2834229229152aa529dd2e10257825911e7026591e7025911e702384200021662b3e2166230b23e829152e102e10264023e81f382d4826592de62d48259123e8238426592591238423e823e822bc1e7028341f381f3826401e70235a2d1e2d48230b216629c4

private def m3r4 : ℕ := 0x29c42e1026402b542b542e10270827081e7027081e7027081e7023842e102e1026de2e10249b25782aa52e102e1027d025781f382e1027d02e101e70272123e82384238422bc23842578257822bc1e7029c41f381f3827081e7023e826de2640249b22d52708

private def m3r5 : ℕ := 0x21f42d48225821f421f42d481e701da82d481da82d481da82d482d482d482d481d7e2d481f871da8212c2d482d481f3821f42d482d481e702d482d481da82d482d481f9c1ed42d4821f41da82d482d48264025782c061f382d48220d1d7e1e701f8720642258

private def m3r6 : ℕ := 0x26402ed82640238423842ed81f381f382d481f382d481f382d482e102ed82ed81f0e2ed8204f21f422bc2ed82e10200022bc2e102d4820002de62d4823202e742e10238422bc2e1022bc21f42d482d48270826402c0620002d4826591f0e2000204f24b02384

private def m3r7 : ℕ := 0x2d482d482d482d482d482d482d482d481da82d481da82d481da822582d482d482b3e2d482d482d482d482d482d482d482d481e702d482d482d482d482d48232021f42d482d4822582d482d4821f41da82d481e701e702d481da823202d1e2d482d48220d2d48

private def m3r8 : ℕ := 0x25b2310626de27a626de31062166222e2e10235a2e10222e2e103106306831061f5c31062345216625b22fa02ed8222e21662ed82e1022f62eae2e10235a2f3c2ed82422235a3106216621662e102e1025b224ea2cce222e2e1025cb213c21662345242225b2

private def m3r9 : ℕ := 0x25782d482640238422bc2d481f381e702d481f382d481e702d482d482d482d482b3e2d481f87212c21f41f382d4820002d482d482d481f382d482d482d482d482d48238422bc2d482d482d482d482d482d482d482c0620002d4825912d1e2d481f8723e82384

private def m3r10 : ℕ := 0x26de2de62616235a22922de61f0e1e462de61f0e2de61e462de62de62de62de62bdc2de62025229221ca2de62de61fd622922de62de61f0e2dbc2de61e462de62de6235a22922de6229222922de62de626de26162bdc1fd62de626f72dbc2de62025254e235a

private def m3r12 : ℕ := 0x276c229223e828fc28fc300424b024b0220d24b0220d24b0220d26402e1021662486216622432320284d2ed82e102578232022bc2d4825782de6220d24c9232022bc212c206426402320232021f4220d276c2166216624b0220d235a248623e82243216624b0

private def m3r13 : ℕ := 0x2640319426a426a426a430cc232022582d4822582d4822582d4831942fa031062616310625c721f425dc2ed82e1023e826402e102d4823202de62d482a282e742e1023e823203194264021f42d482d482e102d482c0623e82d4826592616270825c724b02708

private def m3r14 : ℕ := 0x21f42d482258264026402d4821f421f42d4821f42d4821f42d482d482d482d4821ca2d48217b1da825782d482d4822bc21f42d482d4822bc2d482d4825dc2d482d481f9c1ed42d4821f41da82d482d4829c428fc2c0622bc2d48220d21ca22bc217b20642320

private def m3r15 : ℕ := 0x276c229223e828fc28fc2d4824b024b021f424b021f424b021f421f42d4821662486216622432320284d2d482d482578232021f42d4825782d48220d24c91ed41e70212c206421f4232023201da821f4276c21661f9c24b021f4235a248623e82243216624b0

private def m3r16 : ℕ := 0x24b02486257826a426592d4821f4220d232022582320220d232023202d48235a2b3e235a1f87206425912d482d4822bc206423202d4822d52d482d48220d20001f9c22bc21f42320206420641ed4232024b0235a20c822bc232024c92d1e2d481f8723202640

private def m3r17 : ℕ := 0x24b02d48257826a426592d4821f4220d21f4225821f4220d22bc22bc2d482d482b3e2d481f87206425912d482d4822bc206422bc2d4822d52d482d48220d1f9c1f3822bc21f422bc206420641e7022bc24b02384206422bc21f424c92d1e2d481f8723202640

private def m3r18 : ℕ := 0x22bc2e102320264026402e1022bc21f42d4821f42d4821f42d482e102e102e1022922e1022431e7025782e102e10238422bc2e102d4822bc2de62d4826a42e102e1020641f9c2e1022bc1e702d482d482a8c29c42c0623842d4822d5229223842243212c23e8

private def m3r20 : ℕ := 0x2d482d482d482d482d482d482d482d482d482d482d482d482d482d482d482d482b142d482d482d482d482d482d482d482d482d482d482d481e461da82d482d482d482d482d482d482d482d482d481da82d482d481e462d482d482d482cf42d482d4822922d48

private def m3r21 : ℕ := 0x2d482d482d482d482d482d482d482d482d482d482d482d482d482d482d482d481d7e2d482d482d482d482d482d482d482d482d482d482d482d482d481da82d482d482d482d482d482d482d482d482d482d482d482c062d482d482d481d7e2d482d482d482d48

private def m3r22 : ℕ := 0x26402d48257821f421f42d481e701da82d481da82d481da82d482d482d482d481d7e2d48204f21f4212c2d482d481f38220d2d482d481e702d482d481da82d482d4822bc21f42d48220d21f42d482d48265925912c061f382d4826591d7e1e70204f24b02258

private def m3r23 : ℕ := 0x28fc229225782a8c2a8c21f4264026401da826401da826401da822bc2d4821662616216623d324b029dd2d481f38270824b01e701e7027081e4622582659232022bc22bc21f422bc24b024b021f41da828fc1e701e4626401da823202616257823d321662640

private def m3r24 : ℕ := 0x2ed82ed82ed82ed82ed82ed82e102d482d482d482d482d482d482ed82ed82ed82cce2ed82de52d482ed821902e102ed82d482e102d482e102de62d482d482e742e102e102d482ed82d482d482d482d482ed82e102c062ed82d482ed82d1e1f382de52ed82ed8

private def m3r25 : ℕ := 0x25782d48257821f421f42d481e701da82d481da82d481da82d482d482d482d481d7e2d481f87212c212c2d482d481f3821f42d482d481e702d482d4822582d482d4822bc21f42d4821f4212c2d482d48264025782c061f382d4825911d7e1e701f8723e82258

private def m3r27 : ℕ := 0x291523be25912aa52aa521f4265926591da826591da826591da822bc2d482292262f229223ec24c929f62d481f38272124c91e701e7027211e462d482672232022bc22d5220d22bc24c924c921f41da829151e701e4626591da82320262f259123ec220d2659

private def m3r28 : ℕ := 0x26402d48257821f421f42d481e701da82d481da82d481da82d482d482d482d481d7e2d48204f21f4212c2d482d481f38220d2d482d481e702d482d4823202d482d4822bc21f42d48220d21f42d482d48265925912c061f382d4826591d7e1e70204f24b02258

private def m3r29 : ℕ := 0x2d482d482d482d482d48212c2d482d482d482d482d482d482d482d4820c82d482b3e2d482d482d482d482d481e702d482d482d481da82d482d482d482d482d482d482d482d482d482d482d482d482d482d4820001da82d482d482d482d1e2d482d482d482d48

private def m3r32 : ℕ := 0x2de52de52de52de52de52de52de52de52de52de52de52de52de52de52de52de52b132de52de52de52de52de52de52de52de52de52de52de520252de52de52de52de52de52de52de52de52de52de52de52de52de51e452de52de52de52cf32de52de524712de5

private def m3r33 : ℕ := 0x26de2de52616235a22922de51f0e1e462c061f0e2c061e462c062c062cce2cce29fc2cce1e45229221ca2d962cce1fd622922cce2c061f0e2bdc2c061e462d322c06235a22922c06229222922c062c0626de261629fc1fd62c0626f72bdc2c061e45254e235a

private def m3r34 : ℕ := 0x31ce235a319431ce31ce31942eae2de62e102e102e102de62e102fef3068222e2cce222e2de52e10316a2fa02ed82f762e102ed82e102eae2eae2e102de62f3c2ed82ed82e102fef2e102e102e102e1031ce222e222e2f762e1024222de62e102de5222e31ce

private def m3r35 : ℕ := 0x25782e10257822bc22bc2e101e701e702d481e702d481e702d482d482e102e101e462e101f87212c21f42e102e101f3821f42e102d481f382de62d4822582e102d4822bc21f42d4821f4212c2d482d48264025782c061f382d4825911e461f381f8723e822bc

private def m3r40 : ℕ := 0x26402d48257821f421f42d481e701da82d481da82d481da82d482d482d482d481e462d48204f21f4212c2d482d481f3822582d482d481e702d482d4823202d482d4822bc21f42d48225821f42d482d48270826402c061f382d4826591e461f38204f24b02258

private def m3r44 : ℕ := 0x28fc229225782a8c2a8c2e10264026401e7026401e7026401e7022bc2e1021662616216623d324b029dd2e102e10270824b01f382d4827082de622582659232022bc22bc21f422bc24b024b021f41e7028fc1f381e7026401e7023202616257823d321662640

private def m3r45 : ℕ := 0x276c229223e828fc28fc300424b024b0220d24b0220d24b0220d26402fa021662486216622432320284d2ed82e102578232022bc2d4825782de6220d24c9233922d5212c2064264023202320220d220d276c2166216624b0220d235a248623e82243216624b0

private def m3r47 : ℕ := 0x24b023be257826a4265921f421f4220d1da822581da8220d1da822bc2d482292262f22921f87206425912d481f3822bc20641e701e7022d51e462d48220d1f9c1f3822bc21f422bc206420641e701da824b01e701e4622bc1da82320262f25911f87220d2640

private def m3 : Array ℕ := #[m3r0,m3r1,m3r2,m3r3,m3r4,m3r5,m3r6,m3r7,m3r8,m3r9,m3r10,m3r10,m3r12,m3r13,m3r14,m3r15,m3r16,m3r17,m3r18,m3r14,m3r20,m3r21,m3r22,m3r23,m3r24,m3r25,m3r18,m3r27,m3r28,m3r29,m3r27,m3r8,m3r32,m3r33,m3r34,m3r35,m3r24,m3r13,m3r28,m3r7,m3r40,m3r7,m3r28,m3r27,m3r44,m3r45,m3r16,m3r47,m3r44,m3r28,m3r35]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_0 : (List.range' 0 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_6 : (List.range' 6 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_12 : (List.range' 12 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_18 : (List.range' 18 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_24 : (List.range' 24 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_30 : (List.range' 30 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_36 : (List.range' 36 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_42 : (List.range' 42 6).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm3_48 : (List.range' 48 3).all (fun i => minor m3 m2 m1 i 51 51) = true := by decide +kernel

private theorem checkm3 : (List.range 51).all (fun i => minor m3 m2 m1 i 51 51) = true := by
  change ((List.range' 0 6) ++ (List.range' 6 6) ++ (List.range' 12 6) ++ (List.range' 18 6) ++ (List.range' 24 6) ++ (List.range' 30 6) ++ (List.range' 36 6) ++ (List.range' 42 6) ++ (List.range' 48 3)).all (fun i => minor m3 m2 m1 i 51 51) = true
  simp only [List.all_append, checkm3_0, checkm3_6, checkm3_12, checkm3_18, checkm3_24, checkm3_30, checkm3_36, checkm3_42, checkm3_48, Bool.and_self]

private theorem boundm3 {i j t : ℕ} (hi : i < 51) (hj : j < 51) (ht : t < 51) : at2 m3 i j ≤ at2 m2 i t + at2 m1 t j :=
  certify (List.all_eq_true.mp checkm3 i (List.mem_range.mpr hi)) hj ht

private def m5r0 : ℕ := 0x206421a020c824b024b020641fd620641c1820641c1820641c1820c81f3820741dcc20741feb1c1823e825911da8209e1fd61ce01ce0212c1cb61cb6207d20001f9c1e0c1d4420c81fd61c181ed41c1824221ce01cb6209e1c18207d1fac1fd61feb1ed42190

private def m5r1 : ℕ := 0x232022f6235a251424c9235a2064207d206420c82064207d2064219021f421ca208821ca1df71ed4240123e8209e212c1ed4209e1fd621452074207d207d1e701e0c209e1fd621901ed41ed41d4420642320212c1e94212c20642339226822921df721902422

private def m5r2 : ℕ := 0x224322e122a7268f268f230b21b522431ebf22431ebf22431ebf230b204f21b51fab21b521ca1df725c7230b204f227d21b51f871f87230b1f5d1feb225c21df217b1feb1f23230b21b51df720b31ebf26011f871ebf227d1ebf225c218b21b521ca20b3236f

private def m5r3 : ℕ := 0x26de2292235a284d284d212c235a24011ce024011ce024011ce0219020c821662150216621b5229227852c801e70242222921da81da824c91d7e21ca24012258212c209e1fd6219022922292212c1ce026de1da81d7e24221ce022582330235a21b521452422

private def m5r4 : ℕ := 0x2578229224c929c429c4212c24ea25781ce025781ce025781ce021902c80216622e02166230b212c28fc26401e7025b223e81da81da826401d7e1ce025912258212c220d2145219023e8212c212c1ce028341da81d7e25911ce0225824c024c9230b21452591

private def m5r5 : ℕ := 0x2190210221f420642064276c1ce01c18207d1c18207d1c18207d24b02bb81fd61bee1fd61e951d441f9c1e7024b01da81fd6212c23e81ce0254e207d1c182190212c1f381e7024b01fd61d442064207d24221fd61fd61da8207d21a91bee1ce01e951fd620c8

private def m5r6 : ℕ := 0x24ea254e257821f421f428341e701da824c91da824c91da824c925782d4824221d7e24221f87209e212c200025781f38209e257824b01e70261624c91e46225821f422bc21f42578209e209e212c24c924ea242223201f3824c925031d7e1e701f87235a2258

private def m5r7 : ℕ := 0x276c21ca240129152915206424b024c91c1824c91c1824c91c1820c82bb8209e249f209e22432320284d2bb81da8257823201ce01ce025911cb6219024c9219020642145207d20c82320232020641c18276c1ce01cb624c91c182190249f24012243207d24c9

private def m5r8 : ℕ := 0x261624c0261624ea24c026de209e20742422209e24222074242224222ed8239420742394207321ca23f821662422216623942422235a213c24c0243b20742102209e235a22922422239421ca1fd6242227e0239421ca216624222588207421662073239424ea

private def m5r9 : ℕ := 0x2422248624b0212c212c2c801da81ce024011ce024011ce0240128342c80235a1cb6235a1f871fd6206420002c801e701fd624b02bb81da82c56240121ca252d24c921f4212c28341fd61fd6240124012422235a235a1e702401243b1cb61da81f8722922190

private def m5r10 : ℕ := 0x24c025ec248621022102280a1d7e1cb6254e1cb6254e1cb6254e254e2c5624c01c8c24c01f5d2074203a2c56254e1e462074254e24861d7e25ec25671cb6222e21ca21ca2102254e207420742102254e24c023f822f61e46254e24d91c8c1d7e1f5d23302166

private def m5r12 : ℕ := 0x232024c0235a276c276c235a22922320207d2320207d2320207d24222e1023942088239421b51ed426a423e8209e235a2292209e1fd623e82074207d233922bc2258209e1fd6242222921ed42190207d26de21451e94235a207d23392268229221b521902422

private def m5r13 : ℕ := 0x25dc254e2640251425142f3c219020c824c920c824c920c824c928fc2e102422209e2422236f2190244c27082c802258252d25782bb821902c5624c9254e25dc2578238422bc28fc252d219024b024c9297924222422225824c925f5209e2190236f24222578

private def m5r14 : ℕ := 0x2190210221f424b024b02af0212c2064207d2064207d2064207d24b02c801fd61fc01fd620b31d4423e822bc283421f42190212c276c212c28d2207d21022190212c1f381e7024b021901d442064207d25dc1fd61fd621f4207d21a9203a212c20b31fd622bc

private def m5r15 : ℕ := 0x232022f6235a251424c9235a2064207d206420c82064207d206421902bb821ca208821ca1df71ed4240123e8209e212c1ed4209e1fd621452074207d207d1e701e0c209e1fd621901ed41ed41d4420642320212c1e94212c20642339226822921df721902422

private def m5r16 : ℕ := 0x242223be251424c924c9254e1fd6207d2190207d2190207d219022bc2ce422921dcc22921f231fd624012ce42292209e1fd6225821ca2145222e2339207d1f9c1f382258219022bc1fd61fd61e702190242222582064209e2190243b1fac1fd61f2322922422

private def m5r17 : ℕ := 0x23e823be24b024c924c925781fd6207d2064207d2064207d206422582c8022921dcc22921ebf1f9c24012c8022bc209e1f9c212c21f4214521ca2339207d1f381ed421f4212c22581f9c1f9c1e0c206423e8212c2000209e206424011fac1fd61ebf22582422

private def m5r18 : ℕ := 0x225821ca22bc24b024b02bb8212c20642145206421452064214525782d48209e203a209e217b1e0c23e8238428fc21f4225821f42834212c299a214521ca225821f420001f38257822581e0c212c214526a4209e209e21f421452271203a212c217b209e2384

private def m5r20 : ℕ := 0x280a21a02486299a299a2bb8254e254e1cb6254e1cb6254e1cb621ca2bb820742524207422e123be28eb2bb82bb8261623be1d7e2bb826161cb61c182567222e21ca21ca210221ca23be23be21021c18280a1d7e1cb6254e1cb6222e2524248622e12074254e

private def m5r21 : ℕ := 0x254e2bb8248621ca21022bb81d7e1cb62bb81d7e2bb81cb62bb82bb82bb82bb81bee2bb81e952102203a2bb82bb81e4621022bb82bb81d7e2bb82bb81c182bb82bb821ca21022bb8210221022bb82bb8254e24862a4c1e462bb825671bee2bb81e9523be21ca

private def m5r22 : ℕ := 0x24b0254e23e82064206427851ce01c1824c91c1824c91c1824c924c92bb824221bee24221e9520641f9c1e7024c91da8207d24c924011ce0256724c91c1821a92145212c206424c9207d2064207d24c924c9240122711da824c924c91bee1ce01e95232020c8

private def m5r23 : ℕ := 0x24b021a0235a286e286e2064242224221c1824221c1824221c1820c81f3820742218207421b5206427bf25781da824ea22921ce01ce024ea1cb61cb6243b21902064209e1fd620c82292206420641c1826de1ce01cb624221c18219023f8235a21b520742422

private def m5r24 : ℕ := 0x25782d482640238422bc2d481f381e702bb81f382bb81e702bb82d482d482d482b3e2d481f87212c21f41f382d4820002d482c802c801f382c562bb82bb82ce42c80238422bc2d482d482bb82bb82bb82d482c802c0620002bb825912b8e20001f8723e82384

private def m5r25 : ℕ := 0x2422248623e820642064276c1ce01c1824011c1824011c18240124b02bb8235a1bee235a1e951fd61f9c1e7024b01da81fd624b023e81ce0254e24011cb62190212c212c206424b01fd61fd6206424012422235a22581da82401243b1bee1ce01e95229220c8

private def m5r27 : ℕ := 0x24c921a02401291529152064243b24c91c1824c91c1824c91c1820c81f382074223120742243207d284d25911da8250323201ce01ce025911cb61cb624c9219020642145207d20c82320207d20641c18276c1ce01cb624c91c182190241124012243207424c9

private def m5r28 : ℕ := 0x24b0254e23e82064206427851ce01c1824c91c1824c91c1824c924c92bb824221bee24221e9520641f9c1e7024c91da8207d24c924011ce0256724c91cb621a92145212c206424c9207d2064207d24c924c9240122711da824c924c91bee1ce01e95232020c8

private def m5r29 : ℕ := 0x26a4210227852915284d21f423e824011ce024c91ce024011ce021f41e701fd629ae1fd6217b225827852c801f3824b022581da81e7024c92c562bb82401225821f424c9240121f422582258212c1ce026a41da81da824b01ce021ca2b8e2bb8217b1fd62834

private def m5r32 : ℕ := 0x29e9219f26652b792b792e35272d272d1e95272d1e95272d1e9523a92e3520732703207324c0259d2aca2de52d1d27f5259d1f5d2c5527f52cf31e952746240d23a923a922e123a9259d259d22e11e9529e91f5d1f5d272d1e9522672703266524c02073272d

private def m5r33 : ℕ := 0x22e025ec240c21022102280a1d7e1cb6254e1cb6254e1cb6254e254e2c5624c01c8a24c01f5d1e94203a2c06254e1e461e94254e24861d7e25ec25671cb6222e21ca21502088254e1e941e942102254e22e0221822f61e46254e22f91c8c1d7e1f5d21502166

private def m5r34 : ℕ := 0x27a62588242229362936242224ea24ea216624ea216624ea216624ea2ed8245c24c0245c227d235a28872e10216625b2235a2166209e25b2213c2292250323be235a2166209e24ea235a235a2292216627a6222e1f5c24ea2166254e24c02422227d245c24ea

private def m5r35 : ℕ := 0x2422248624b0212c212c276c1da81ce024011ce024011ce0240124b02c80235a1cb6235a1ebf1fd620641f3824b01e701fd624b023e81da8254e24011d7e2190212c21f4212c24b01fd61fd6206424012422235a22581e702401243b1cb61da81ebf22922190

private def m5r40 : ℕ := 0x24b0254e23e82064206428341ce01c1824c91c1824c91c1824c925142bb824221bee24221ebf20641f9c1f3825781da8207d251424b01ce0261624c91d7e21f42190212c20642514207d206420c824c924c9240122bc1da824c924c91bee1ce01ebf232020c8

private def m5r44 : ℕ := 0x24b021ca235a286e286e212c242224221ce024221ce024221ce021902c80209e2218209e21b5206427bf25781e7024ea22921da81da824ea1d7e20c8243b2258212c209e1fd6219022922064212c1ce026de1da81d7e24221ce0225823f8235a21b5209e2422

private def m5r47 : ℕ := 0x23e821a0240124c924c920641fd6207d1c18207d1c18207d1c1820c81f3820741dcc20741ebf1f9c240125911da8209e1f9c1ce01ce021451cb61cb6207d1f381ed42145207d20c81f9c1f9c1e0c1c1823e81ce01cb6209e1c1821901fac1fd61ebf20742422

private def m5 : Array ℕ := #[m5r0,m5r1,m5r2,m5r3,m5r4,m5r5,m5r6,m5r7,m5r8,m5r9,m5r10,m5r10,m5r12,m5r13,m5r14,m5r15,m5r16,m5r17,m5r18,m5r14,m5r20,m5r21,m5r22,m5r23,m5r24,m5r25,m5r18,m5r27,m5r28,m5r29,m5r27,m5r8,m5r32,m5r33,m5r34,m5r35,m5r24,m5r13,m5r28,m5r7,m5r40,m5r7,m5r28,m5r27,m5r44,m5r12,m5r16,m5r47,m5r44,m5r28,m5r35]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_0 : (List.range' 0 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_6 : (List.range' 6 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_12 : (List.range' 12 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_18 : (List.range' 18 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_24 : (List.range' 24 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_30 : (List.range' 30 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_36 : (List.range' 36 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_42 : (List.range' 42 6).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm5_48 : (List.range' 48 3).all (fun i => minor m5 m2 m3 i 51 51) = true := by decide +kernel

private theorem checkm5 : (List.range 51).all (fun i => minor m5 m2 m3 i 51 51) = true := by
  change ((List.range' 0 6) ++ (List.range' 6 6) ++ (List.range' 12 6) ++ (List.range' 18 6) ++ (List.range' 24 6) ++ (List.range' 30 6) ++ (List.range' 36 6) ++ (List.range' 42 6) ++ (List.range' 48 3)).all (fun i => minor m5 m2 m3 i 51 51) = true
  simp only [List.all_append, checkm5_0, checkm5_6, checkm5_12, checkm5_18, checkm5_24, checkm5_30, checkm5_36, checkm5_42, checkm5_48, Bool.and_self]

private theorem boundm5 {i j t : ℕ} (hi : i < 51) (hj : j < 51) (ht : t < 51) : at2 m5 i j ≤ at2 m2 i t + at2 m3 t j :=
  certify (List.all_eq_true.mp checkm5 i (List.mem_range.mpr hi)) hj ht

private def m6r0 : ℕ := 0x2258222e22921f9c1f9c22921c181b501f9c1b501f9c1b501f9c20c8259121021b2621021d2f1e0c1ed41da81fd61ce01e0c1fd61f0e1c181fac1fb51bee1da81d441fd61f0e20c81e0c1e0c1c7c1f9c225820641dcc1ce01f9c22711b261c181d2f20c82000

private def m6r1 : ℕ := 0x20c8203a212c23e823e8254e1fd61f9c1fb51f9c1fb51f9c1fb5235a23e81f0e1ef81f0e1fab1c7c2320209e2292209e20c8206421ca206422681fb51fac203a1fd61e701da8235a20c81c7c1f0e1fb525141f0e1f0e209e1fb520e11f7220641fab1f0e21f4

private def m6r2 : ℕ := 0x2437240d24712243224324711ebf1df7217b1df7217b1df7217b22a7230b22e11dcd22e11f0e1feb217b204f21b51f871feb21b520ed1ebf218b21941e951f871f2321b520ed22a71feb1feb1e5b217b243722431fab1f87217b24501dcd1ebf1f0e22a722a7

private def m6r3 : ℕ := 0x24b023f823e82064206426161ce01c1823391c1823391c182339235a2bb822cc1bee22cc1e9520641f9c1e70235a1da8207d235a22921ce0233023391cb6203a1fd6212c2064235a207d20641f0e233924c922cc21021da8233924c01bee1ce01e9522cc20c8

private def m6r4 : ℕ := 0x24b0254e23e82064206427851ce01c1824b01c1824b01c1824b024c9264024221bee24221e9520641f9c1e7024c91da8207d24c924011ce024c024c91c1821a92145212c206424c9207d2064207d24b024c9240122711da824b024c91bee1ce01e95232020c8

private def m6r5 : ℕ := 0x235a20d82292240124011f9c1f0e1fb51b501fb51b501fb51b5020001e701fac1d041fac1e5b1f0e233924b01ce01fd61f0e1c181c18207d1bee1b501fb51ed41e701fd61f0e20001f0e1f0e1da81b50235a1c181bee1fd61b5020c81ee41f0e1e5b1fac235a

private def m6r6 : ℕ := 0x24b021ca235a284d284d212c235a24011ce024011ce024011ce021902000209e2150209e21b52064278525781e70242222921da81da824c91d7e1d7e24012258212c209e1fd6219022922064212c1ce026de1da81d7e24221ce022582330235a21b5209e2422

private def m6r7 : ℕ := 0x23e8248623201f9c1f9c26bd1c181b5024011b5024011b50240124012af0235a1b26235a1dcd1f9c1ed41da824011ce01fb5240123391c18249f24011bee20e1207d20641f9c24011fb51f9c1fb524012401233921a91ce0240124011b261c181dcd22582000

private def m6r8 : ℕ := 0x235a22b623be27a627a6242222cc235a1fac235a1fac235a1fac24222166218a20c2218a22e11f0e26de24222166239422cc2074209e242220741fac237322f622922102203a242222cc1f0e21ca1fac271820741fd623941fac237322a222cc22e1218a2486

private def m6r9 : ℕ := 0x261621ca2292278527852064229223391c1823391c1823391c1820c82000209e2088209e20ed21ca26bd2bb81da8235a21ca1ce01ce024011cb621022339219020641fd61f0e20c821ca21ca20641c1826161ce01cb6235a1c1821902268229220ed207d235a

private def m6r10 : ℕ := 0x248621a0233028442844203a23f823f81bee23f81bee23f81bee209e2b8e207421ee2074218b203a2795254e1d7e24c022681cb61cb624c01c8c1bee24112166203a20741fac209e2268203a203a1bee26b41cb61c8c23f81bee216623ce2330218b205323f8

private def m6r12 : ℕ := 0x251423f8254e240123f8254e1fd61fac22581fb522581fac2258235a23e822cc1f8b22cc1fab20c82330209e2292209e20c8229221ca2074226822711fac203a1fd6229221ca235a20c820c81f0e2258251422cc2088209e225824c01f8b207d1fab22cc2422

private def m6r13 : ℕ := 0x27a625b227e9284d284d244c235a24012000240120002401200024b0270824862150248622a7235a27852c8021902422235a20c820c824c9209e24862401232022bc252d246524b0235a235a21f4200027a620c8209e2422200025782330235a22a7246527a6

private def m6r14 : ℕ := 0x235a22f6244c2401240123e81f0e1fb51f9c1fb51f9c1fb51f9c21f422bc21ca1d0421ca1e5b1f0e23392834212c1fd61f0e20642064207d203a203a1fb51ed41e70219020c821f41f0e1f0e1da81f9c235a20641f9c1fd61f9c23731ee41f0e1e5b21ca235a

private def m6r16 : ℕ := 0x21f421662258251425142292219020c81fb520c81fb520c81fb5235a2ce4203a1fc0203a20ed1da8244c22921fd6225821ca1fd61f0e21901fac1fb5216621f421901f9c1ed4235a21ca1da820c81fb52616203a1dcc22581fb5220d209e219020ed203a2320

private def m6r17 : ℕ := 0x2190210221f423e823e8229220641f9c1fb51f9c1fb51f9c1fb5235a2c801fd61f721fd620b31d44232022bc1fd6212c21901fd61f0e20641fac1fb521022190212c1f381e70235a21901d4420641fb525dc1fd61dcc212c1fb521a91f72206420b31fd622bc

private def m6r18 : ℕ := 0x242223be251424c924c923e81fd6207d1f9c207d1f9c207d1f9c22bc238422921dcc22921f231fd6240128fc212c209e1fd6206420642145203a2102207d1f9c1f382258219022bc1fd61fd61e701f9c24222064203a209e1f9c243b1fac1fd61f2322922422

private def m6r20 : ℕ := 0x23f8252423be203a203a27421cb61bee24861bee24861bee248624862af023f81b2623f81dcd1fac1f722af024861d7e1fac248623be1cb62524249f1b50216621022102203a24861fac1fac203a248623f82330222e1d7e248624111b261cb61dcd2268209e

private def m6r21 : ℕ := 0x274220d823be28d228d22af0248624861bee24861bee24861bee21022af01fac245c1fac221922f628232af02af0254e22f61cb62af0254e1bee1b50249f216621022102203a210222f622f6203a1b5027421cb61bee24861bee2166245c23be22191fac2486

private def m6r22 : ℕ := 0x240120d82339284d284d1f9c235a24011b5024011b5024011b5020001e701fac21501fac217b1fb5278524c91ce0242222581c181c1824c91bee1b50240120c81f9c207d1fb5200022581fb51f9c1b5026a41c181bee24011b5020c823302339217b1fac2401

private def m6r23 : ℕ := 0x23e823f823201f9c1f9c26161c181b50235a1b50235a1b50235a235a257822cc1b2622cc1dcd1f9c1ed41da8235a1ce01fac235a22921c1823f823731bee203a1fd620641f9c235a1fac1f9c1f0e235a23f822cc21021ce0235a24011b261c181dcd22582000

private def m6r24 : ℕ := 0x276c21ca284d29dd291522bc24b024c91da825911da824c91da822bc1f38209e2a76209e22432320284d2d482000257823201e701f3825912b8e2af024c9232022bc259124c922bc2320232021f41da8276c1e701e7025781da822922ac62bb82243209e28fc

private def m6r25 : ℕ := 0x23e820d82292278527851f9c229223391b5023391b5023391b5020001e701fac20881fac20ed1f9c26bd24b01ce0235a21ca1c181c1824011bee1bee233920c81f9c1fd61f0e200021ca1f9c1f9c1b5026161c181bee235a1b5020c82268229220ed1fac235a

private def m6r27 : ℕ := 0x23e8248623201f9c1f9c26bd1c181b5024011b5024011b50240124012591235a1b26235a1dcd1f9c1ed41da824011ce01fac240123391c18241124011bee20e1207d20641f9c24011fac1f9c1fb5240123f8233021a91ce0240124011b261c181dcd22582000

private def m6r28 : ℕ := 0x240120d82339284d284d1f9c235a24011b5024011b5024011b5020001e701fac21501fac217b1fb5278524c91ce0242222581c181c1824c91bee1bee240120c81f9c207d1fb5200022581fb51f9c1b5026a41c181bee24011b5020c823302339217b1fac2401

private def m6r29 : ℕ := 0x235a23be23e8206420642bb81ce01c1823391c1823391c182339276c2bb822921bee22921ebf1f0e1f9c1f382bb81da81f0e23e82af01ce02b8e2339210224652401212c2064276c1f0e1f0e23392339235a229222921da8233923731bee1ce01ebf21ca20c8

private def m6r32 : ℕ := 0x23f7270325232219221929211e951dcd26651dcd26651dcd266526652d6d25d71da125d720741fab21512d1d26651f5d1fab2665259d1e952703267e1dcd234522e12267219f26651fab1fab2219266523f7232f240d1f5d266524101da31e9520742267227d

private def m6r33 : ℕ := 0x248621a0215026642664203a221822181bee22181bee22181bee209e2b8e207421ee20741fab203a25b5254e1d7e22e020881cb61cb622e01c8c1bee223120ec203a1e941dcc209e2088203a1fc01bee24d41cb61c8a22181bee216621ee21501fab20532218

private def m6r34 : ℕ := 0x261624c0261624ea24c026de209e20742422209e24222074242224222e10239420742394207321ca23f821662422216623942422235a213c24c0243b20742102209e235a22922422239421ca1fd6242227e0239421ca216624222588207421662073239424ea

private def m6r35 : ℕ := 0x23e821022292278527852064229223391c1823391c1823391c1820c81f381fd620881fd620ed1f9c26bd24b01da8235a21ca1ce01ce024011cb61cb62339219020641fd61f0e20c821ca1f9c20641c1826161ce01cb6235a1c1821902268229220ed1fd6235a

private def m6r40 : ℕ := 0x244c21022339284d284d1f9c235a24011b5024011b5024011b5020001f381fd621501fd6217b2000278525781ce0242222581c181c1824c91bee1cb6240120c81f9c207d1fb52000225820001f9c1b5026a41c181bee24011b5020c823302339217b1fb52401

private def m6r44 : ℕ := 0x242223f823e82064206426161ce01c18235a1c18235a1c18235a235a257822cc1bee22cc1e951fd61f9c1e70235a1da81fd6235a22921ce023f823731cb6203a1fd6212c2064235a1fd61fd61f0e235a242222cc21021da8235a243b1bee1ce01e95229220c8

private def m6r47 : ℕ := 0x2190210221f41f9c1f9c22921c181b501fb51b501fb51b501fb5235a25911fd61b261fd61dcd1d441ed41da81fd61ce01fac1fd61f0e1c181fac1fb51bee20e1207d1f381e70235a1fac1d441fb51fb523f81fd61dcc1ce01fb521a91b261c181dcd1fd62000

private def m6 : Array ℕ := #[m6r0,m6r1,m6r2,m6r3,m6r4,m6r5,m6r6,m6r7,m6r8,m6r9,m6r10,m6r10,m6r12,m6r13,m6r14,m6r1,m6r16,m6r17,m6r18,m6r14,m6r20,m6r21,m6r22,m6r23,m6r24,m6r25,m6r18,m6r27,m6r28,m6r29,m6r27,m6r8,m6r32,m6r33,m6r34,m6r35,m6r24,m6r13,m6r28,m6r7,m6r40,m6r7,m6r28,m6r27,m6r44,m6r12,m6r16,m6r47,m6r44,m6r28,m6r35]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_0 : (List.range' 0 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_6 : (List.range' 6 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_12 : (List.range' 12 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_18 : (List.range' 18 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_24 : (List.range' 24 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_30 : (List.range' 30 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_36 : (List.range' 36 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_42 : (List.range' 42 6).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem checkm6_48 : (List.range' 48 3).all (fun i => minor m6 m3 m3 i 51 51) = true := by decide +kernel

private theorem checkm6 : (List.range 51).all (fun i => minor m6 m3 m3 i 51 51) = true := by
  change ((List.range' 0 6) ++ (List.range' 6 6) ++ (List.range' 12 6) ++ (List.range' 18 6) ++ (List.range' 24 6) ++ (List.range' 30 6) ++ (List.range' 36 6) ++ (List.range' 42 6) ++ (List.range' 48 3)).all (fun i => minor m6 m3 m3 i 51 51) = true
  simp only [List.all_append, checkm6_0, checkm6_6, checkm6_12, checkm6_18, checkm6_24, checkm6_30, checkm6_36, checkm6_42, checkm6_48, Bool.and_self]

private theorem boundm6 {i j t : ℕ} (hi : i < 51) (hj : j < 51) (ht : t < 51) : at2 m6 i j ≤ at2 m3 i t + at2 m3 t j :=
  certify (List.all_eq_true.mp checkm6 i (List.mem_range.mpr hi)) hj ht

private theorem positive : ∀ i ∈ List.range 51, ∀ j ∈ List.range 51, 0 < at2 m5 i j + at2 m6 j i := by decide +kernel

theorem lap_positive (c x y : ℕ → W) (hc : ∀ i, c i ∈ centers)
    (hx : ∀ i, x i ∈ entrance (c i)) (hy : ∀ i, y i ∈ exit (c i))
    (hi : ∀ i, inner (c i) (x i) (y i) = true)
    (he : ∀ i, across (y i) (x (i+1)) = true)
    (closeC : c 11 = c 0) (closeX : x 11 = x 0) :
    0 < ∑ i ∈ Finset.range 11, (base (c i) + extra (c i) (y i) (c (i+1)) (x (i+1))) := by
  let a i := entranceId (c i) (x i)
  let b i := exitId (c i) (y i)
  let f i := base (c i) + extra (c i) (y i) (c (i+1)) (x (i+1))
  have ar (i) : a i < 51 := in_range _ (hc i) _ (hx i)
  have br (i) : b i < 38 := out_range _ (hc i) _ (hy i)
  have one (i) : at2 m1 (a i) (a (i+1)) ≤ f i :=
    (boundm1 (ar _) (ar _) (br i)).trans (add_le_add (in_step (hc _) (hx _) (hy _) (hi _))
      (out_step (hc _) (hy _) (hc _) (hx _) (he _)))
  have two (i) : at2 m2 (a i) (a (i+2)) ≤ f i + f (i+1) :=
    (boundm2 (ar _) (ar _) (ar (i+1))).trans (add_le_add (one i) (one (i+1)))
  have three (i) : at2 m3 (a i) (a (i+3)) ≤ (f i + f (i+1)) + f (i+2) :=
    (boundm3 (ar _) (ar _) (ar (i+2))).trans (add_le_add (two i) (one (i+2)))
  have five := (boundm5 (ar 0) (ar 5) (ar 2)).trans (add_le_add (two 0) (three 2))
  have six := (boundm6 (ar 5) (ar 11) (ar 8)).trans (add_le_add (three 5) (three 8))
  have close : a 11 = a 0 := by simp only [a,closeC,closeX]
  rw [close] at six
  have z := positive (a 0) (List.mem_range.mpr (ar 0)) (a 5) (List.mem_range.mpr (ar 5))
  change 0 < ∑ i ∈ Finset.range 11, f i
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  norm_num1 at five six ⊢
  linarith only [z,five,six]

end OMA.Ghidelli.ElevenFinal.Band

-- ElevenFinalBandGeometry
namespace OMA.Ghidelli.ElevenFinal.Band
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
theorem band_positive (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (a : G.Dart) (h : faceSize r a = 11)
    (ring : ∀ d ∈ boundaryDarts r a, faceVector r d.fst ∈ low) :
    0 < ∑ i ∈ Finset.range 11, charge r (((faceSuccessor r)^i) a) := by
  classical
  let p := faceSuccessor r
  let d (i : ℕ) := (p^i) a
  let c i := word r (d i)
  let x i := word r (lsp r (d i))
  let y i := word r (rsp r (d i))
  have mem (i) : d i ∈ boundaryDarts r a := (mem_boundaryDarts r).mpr
    (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have sz i : faceSize r (d i) = 11 :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp (mem i))).symm.trans h
  have ws i := words_at r hr hf hd hk (d i) (sz i) (ring _ (mem i))
  have next (i) : d (i+1) = p (d i) := by simp only [d,pow_succ',Equiv.Perm.mul_apply]
  have close : d 11 = d 0 := by
    have z := dart_lap r (d := a) (k := 11) (by simp [size,h]) (by decide)
    simpa only [d,p,pow_zero,Equiv.Perm.one_apply] using z
  have res := lap_positive c x y (fun i => (ws i).1) (fun i => (ws i).2.1) (fun i => (ws i).2.2)
    (fun i => compatible_inner r hr hf hd hk (d i) (ws i).1)
    (fun i => by dsimp only [x,y]; rw [next]; exact compatible_across r hr hd _)
    (congrArg (word r) close) (congrArg (fun e => word r (lsp r e)) close)
  simpa only [c,x,y,next,charge,p] using res

end OMA.Ghidelli.ElevenFinal.Band

-- ElevenFinalWaiver
namespace OMA.Ghidelli.ElevenFinal.Waiver
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Band Costs
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

open Classical in
noncomputable def tight (d : G.Dart) : Prop := faceSize r d = 11 ∧
  ∀ e ∈ boundaryDarts r d, faceVector r e.fst ∈ Band.low

def trigger (d : G.Dart) : Prop := tight r d ∧ word r d = [11,3,4,3] ∧
  word r (p r d) = [11,3,4,3] ∧ sorted (word r (rsp r d)) = [3,4,4,5]

noncomputable def active (v : Fin n) : Bool := by classical exact decide (∃ d, trigger r d ∧ (rsp r d).fst = v)

private def cert (w : W) : Prop :=
    (w[0]! = 3 → w[1]! = 4 → outerSize w < 14 → w[2]! < 14) ∧
    (w[0]! = 4 → w[1]! = 3 → w[2]! < 14 → outerSize w < 14) ∧
    (w[0]! = 4 → outerSize w < 14 → w[1]! < 14 → w.all (· < 14) = true) ∧
    (w[0]! = 4 → w[1]! = 3 → sorted w = [3,4,4,5] → w = [4,3,4,5] ∨ w = [4,3,5,4])

private instance (w : W) : Decidable (cert w) := by unfold cert; infer_instance

private theorem checked : ∀ t ∈ boundedTypes, ∀ w ∈ t.permutations', cert w := by decide +kernel

theorem uncapped_eq {t v : List ℕ} (small : ∀ i ∈ t, i < 14) (h : v.map (min 14) = t) : v = t := by
  induction v generalizing t with
  | nil => exact h
  | cons a v ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have ⟨eq,rest⟩ := List.cons.inj h
      have lt := small b List.mem_cons_self
      have ab : a = b := by omega
      rw [ab,ih (fun x hx => small x (List.mem_cons_of_mem b hx)) rest]

theorem raw_sorted : ∀ t ∈ boundedTypes, ∀ w ∈ t.permutations', sorted w = t := by decide +kernel

variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
include hr hf hd hk in
theorem sort_word (d : G.Dart) : sorted (word r d) = vector r d.fst :=
  raw_sorted _ (vector_mem r hf hd hk _) _ (List.mem_permutations'.mpr (word_facts r hr hd d).perm)

include hr in
private theorem root (d : G.Dart) : (r d).fst = d.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm

include hr hf hd hk in
private theorem known (d : G.Dart) : cert (word r d) := checked _ (vector_mem r hf hd hk d.fst) _
  (List.mem_permutations'.mpr (word_facts r hr hd d).perm)

private theorem triangle_joint (d : G.Dart) (f : size r (r d) = 3) :
    lsp r (p r d) = r (rsp r d) := by
  let y := lsp r (p r d)
  have a : p r y = d.symm := by
    change r (r.symm (r.symm (p r d))).symm.symm = _
    simp only [SimpleGraph.Dart.symm_symm,r.apply_symm_apply]
    exact r.symm_apply_apply _
  have b : p r (p r y) = r d := by rw [a]; exact congrArg r d.symm_symm
  have sz : size r y = size r (r d) := by
    rw [show y = (r.symm (r.symm (p r d))).symm from rfl,cross_size,r.apply_symm_apply,
      show r.symm (p r d) = d.symm from r.symm_apply_apply _,cross_size]
  have lap : p r (p r (p r y)) = y := dart_lap r (sz.trans f) (by decide)
  rw [b] at lap
  exact lap.symm

include hr hf hd hk in
private theorem middle (d : G.Dart) (hit : tight r d) (shape : word r d = [11,3,4,3]) :
    let u := p r (r (lsp r d))
    p r u = rsp r d ∧ (∀ e : G.Dart, e.fst = u.fst → faceSize r e < 14) := by
  classical
  let t := lsp r d
  let x := rsp r d
  let u := p r (r t)
  have F := word_facts r hr hd
  have deg : (word r d).length = 4 := shape ▸ rfl
  have ret := (F d).returns
  rw [deg] at ret
  have half : r (r d) = r.symm (r.symm d) := by
    apply r.injective; apply r.injective
    simpa only [r.apply_symm_apply] using (show r (r (r (r d))) = d from ret)
  have one : size r (r d) = 3 := (F d).one.symm.trans (congrArg (fun w : W => w[1]!) shape)
  have two : size r (r (r d)) = 4 := (F d).two.symm.trans (congrArg (fun w : W => w[2]!) shape)
  have last : size r (r.symm d) = 3 := (F d).last.symm.trans (congrArg outerSize shape)
  have x0 : size r x = 4 := (cross_size r (r d)).trans two
  have x1 : size r (r x) = 3 := by rw [←cross_size,show x = (r d).symm from rfl,SimpleGraph.Dart.symm_symm,one]
  have t0 : size r t = 3 := by
    rw [show t = (r.symm (r.symm d)).symm from rfl,cross_size,r.apply_symm_apply,last]
  have t1 : size r (r t) = 4 := by
    rw [←cross_size,show t = (r.symm (r.symm d)).symm from rfl,SimpleGraph.Dart.symm_symm,←half,two]
  have b : p r (p r x) = r t := by
    rw [show p r x = r (r d) from congrArg r (r d).symm_symm,half]; rfl
  have closed : p r (p r (p r (p r x))) = x := dart_lap r x0 (by decide)
  rw [b] at closed
  have close : p r u = x := closed
  have u0 : size r u = 4 := (congrArg (min 14)
    (faceSize_eq_of_sameCycle r (a := r t) Equiv.Perm.SameCycle.rfl.apply_right)).symm.trans t1
  have bounds (e : G.Dart) (sc : (p r).SameCycle d e) (z : G.Dart) (same : z.fst = e.fst) : size r z < 14 := by
    have l := hit.2 e ((mem_boundaryDarts r).mpr sc)
    have mem := (mem_faceVector_iff r e.fst _).mpr ⟨z,same,rfl⟩
    have check : ∀ v ∈ Band.low, ∀ m ∈ v, m < 14 := by decide
    have cap := check _ l _ mem
    unfold size; omega
  let a := (p r).symm d
  have st : size r (r a) = 3 := by
    have eq : a.symm = r.symm d := by simp [a,Blue.incoming]
    simpa only [←cross_size,eq] using last
  have prev : t = r (rsp r a) := by simpa only [a,Equiv.apply_symm_apply,t] using triangle_joint r a st
  have tSmall : size r (r.symm t) < 14 := by
    rw [prev,r.symm_apply_apply,rsp,cross_size]
    exact bounds a Equiv.Perm.SameCycle.rfl.symm_apply_right _ ((root r hr _).trans (root r hr _))
  have next : lsp r (p r d) = r x := triangle_joint r d one
  have xSmall : size r (r (r x)) < 14 := by
    rw [←next,←cross_size,lsp,SimpleGraph.Dart.symm_symm]
    have qroot (z : G.Dart) : (r.symm z).fst = z.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm
    exact bounds _ Equiv.Perm.SameCycle.rfl.apply_right _ ((qroot _).trans (qroot _))
  have lt := (known r hr hf hd hk t).1 (by rw [(F _).zero,t0]) (by rw [(F _).one,t1]) ((F _).last ▸ tSmall)
  have rt := (known r hr hf hd hk x).2.1 (by rw [(F _).zero,x0]) (by rw [(F _).one,x1]) ((F _).two ▸ xSmall)
  rw [(F _).two] at lt
  rw [(F _).last] at rt
  have ul : size r (r.symm u) < 14 := by rw [show r.symm u = (r t).symm from r.symm_apply_apply _,cross_size]; exact lt
  have ur : size r (r u) < 14 := by
    rw [←cross_size,show u.symm = r.symm x by rw [←close]; exact (r.symm_apply_apply _).symm]
    exact rt
  have cap := (known r hr hf hd hk u).2.2.1 (by rw [(F _).zero,u0]) ((F _).last ▸ ul) ((F _).one ▸ ur)
  refine ⟨close,?_⟩
  intro e he
  have mem := (mem_faceVector_iff r u.fst _).mpr ⟨e,he,rfl⟩
  have hmem := (F u).perm.mem_iff.mpr (show size r e ∈ vector r u.fst from List.mem_map.mpr ⟨_,mem,rfl⟩)
  have hcap := of_decide_eq_true (List.all_eq_true.mp cap _ hmem)
  unfold size at hcap
  omega

theorem tight_succ (d : G.Dart) (h : tight r d) : tight r (p r d) := by
  classical
  have same : (p r).SameCycle d (p r d) := Equiv.Perm.SameCycle.rfl.apply_right
  refine ⟨(faceSize_eq_of_sameCycle r same).symm.trans h.1,?_⟩
  intro e he
  exact h.2 _ ((mem_boundaryDarts r).mpr (same.trans ((mem_boundaryDarts r).mp he)))

include hr hf hd hk in
theorem waived (v : Fin n) (h : active r v = true) :
    faceVector r v = [3,4,4,5] ∧ ∀ z : G.Dart, z.fst = v → faceSize r z = 5 →
      left r z = 4 ∧ right r z = 4 ∧ safe5 r z = true := by
  classical
  obtain ⟨d,⟨hit,D,E,don⟩,rfl⟩ := of_decide_eq_true h
  let x := rsp r d
  let d' := p r d
  let y := lsp r d'
  have F := word_facts r hr hd
  have cap := sort_word r hr hf hd hk x
  have vec : faceVector r x.fst = [3,4,4,5] :=
    uncapped_eq (by decide) (cap.symm.trans don)
  have d0 : size r (r d) = 3 := (F d).one.symm.trans (congrArg (fun w : W => w[1]!) D)
  have x0 : size r x = 4 := (cross_size r (r d)).trans ((F d).two.symm.trans (congrArg (fun w : W => w[2]!) D))
  have x1 : size r (r x) = 3 := by rw [←cross_size,show x = (r d).symm from rfl,SimpleGraph.Dart.symm_symm,d0]
  have rot : y = r x := triangle_joint r d d0
  have w := (known r hr hf hd hk x).2.2.2 ((F x).zero.trans x0) ((F x).one.trans x1) don
  have y0 : size r (r y) = 4 := by
    rw [←cross_size,show y = (r.symm (r.symm d')).symm from rfl,SimpleGraph.Dart.symm_symm]
    exact (F d').penult.symm.trans (congrArg (fun u : W => u[u.length-2]!) E)
  have x2 : size r (r (r x)) = 4 := rot ▸ y0
  have wx : word r x = [4,3,4,5] := by
    refine w.resolve_right fun h => ?_
    have := (F x).two.symm.trans (congrArg (fun u : W => u[2]!) h)
    change size r (r (r x)) = 5 at this
    omega
  have len : (word r x).length = 4 := wx ▸ rfl
  have ret := (F x).returns
  rw [len] at ret
  have half : r (r x) = r.symm (r.symm x) := by
    apply r.injective; apply r.injective
    simpa only [r.apply_symm_apply] using (show r (r (r (r x))) = x from ret)
  let zz := r.symm x
  have fs : faceSize r zz = 5 := by
    have eq : size r zz = 5 := (F x).last.symm.trans (congrArg outerSize wx)
    unfold size at eq; omega
  have vz : zz.fst = x.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm
  have la : left r zz = 4 := by
    rw [Costs.left,show r.symm zz = r (r x) from half.symm]; unfold size at x2; omega
  have ra : right r zz = 4 := by rw [Costs.right,show r zz=x from r.apply_symm_apply _]; unfold size at x0; omega
  obtain ⟨cl,cap₀⟩ := middle r hr hf hd hk d hit D
  obtain ⟨_,cap₁⟩ := middle r hr hf hd hk d' (tight_succ r d hit) E
  let u := p r (r (lsp r d))
  have nextEq : r u = p r zz := by
    have cut : zz = u.symm := by change r.symm x = _; rw [←show p r u = x from cl]; exact r.symm_apply_apply _
    rw [cut]; exact (congrArg r u.symm_symm).symm
  have prevEq : p r (r y) = r ((p r).symm zz) := by
    rw [rot,Blue.incoming,show r.symm zz = r (r x) from half.symm]; rfl
  have nextCap : right r (p r zz) < 14 := cap₀ _ (by rw [←nextEq]; exact (root r hr _).trans (root r hr _))
  have prevCap : left r ((p r).symm zz) < 14 := cap₁ _ (by
    rw [show p r (r (lsp r d')) = r ((p r).symm zz) from prevEq,root r hr]
    exact ((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm)
  have lab (k : ℕ) (h : k < 14) : FaceTransfers.five.label k ≠ 2 := by
    simp only [FaceTransfers.five]; split <;> first | decide | omega
  have safe : safe5 r zz = true := by simp [safe5,lab _ prevCap,lab _ nextCap]
  refine ⟨vec,?_⟩
  intro z hz z5
  let s := Finset.univ.filter fun e : G.Dart => e.fst = x.fst
  let t := s.filter fun e => 5 = faceSize r e
  have count : (faceVector r x.fst).count 5 = t.card := by
    rw [←Multiset.coe_count,faceVector,Multiset.sort_eq,Multiset.count_map]; rfl
  rw [vec] at count
  obtain ⟨w',eq⟩ := Finset.card_eq_one.mp (show t.card = 1 from count.symm)
  have single (e : G.Dart) (h : e.fst = x.fst) (h' : faceSize r e = 5) : e = w' := by
    have m : e ∈ t := by simp [t,s,h,h']
    rwa [eq,Finset.mem_singleton] at m
  rw [show z = zz from (single z hz z5).trans (single zz vz fs).symm]
  exact ⟨la,ra,safe⟩

end OMA.Ghidelli.ElevenFinal.Waiver

-- ElevenFinalReceipts
namespace OMA.Ghidelli.ElevenFinal.Receipts
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Band Waiver Costs
private def rule (v : W) (a x b : ℕ) : ℤ :=
  if v = [3,3,3,3,4] then
    if x = 4 then 1100 else if x = 3 then (if a = 4 ∨ b = 4 then 1125 else 200) else 0
  else feeType v x

private theorem checked : ∀ t ∈ boundedTypes, ∀ w ∈ t.permutations',
    fee w 0 = rule (sorted w) (outerSize w) w[0]! w[1]! ∧
    fee w 1 = rule (sorted w) w[0]! w[1]! w[2]! := by decide +kernel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

def srcR (e : G.Dart) := r (rsp r e)

def srcL (e : G.Dart) := lsp r (p r e)

noncomputable def feeAt (d : G.Dart) := Budget.fee (faceVector r d.fst) (left r d) (faceSize r d) (right r d)

noncomputable def rslot (d : G.Dart) : ℚ :=
  if faceSize r d = 3 then (feeAt r d : ℚ)/100000 + (if active r d.fst then 2300/100000 else 0)
  else if faceSize r d = 4 then (feeAt r d : ℚ)/100000 else 0

noncomputable def lslot (d : G.Dart) : ℚ := if faceSize r d = 4 then (feeAt r d : ℚ)/100000 else 0

open Classical in
noncomputable def recvR (e : G.Dart) : ℤ :=
  if tight r e ∧ (right r e = 3 ∨ right r e = 4) then
    fee (word r (rsp r e)) 1 + (if trigger r e then 2300 else 0) else 0

open Classical in
noncomputable def recvL (e : G.Dart) : ℤ :=
  if tight r e ∧ right r e = 4 then fee (word r (srcL r e)) 0 else 0

noncomputable def gain (e : G.Dart) : ℚ := ((recvR r e : ℚ) + recvL r e)/100000

theorem sourceR_size (e : G.Dart) : faceSize r (srcR r e) = right r e := by
  exact (faceSize_eq_of_sameCycle r (a := r e) Equiv.Perm.SameCycle.rfl.apply_right).symm

theorem sourceL_size (e : G.Dart) : faceSize r (srcL r e) = right r e := by
  have ret : p r (srcL r e) = e.symm := by
    change r (r.symm (r.symm (p r e))).symm.symm = e.symm
    rw [SimpleGraph.Dart.symm_symm,r.apply_symm_apply]; exact r.symm_apply_apply _
  have a := faceSize_eq_of_sameCycle r (a := srcL r e) Equiv.Perm.SameCycle.rfl.apply_right
  have b := faceSize_eq_of_sameCycle r (a := e.symm) Equiv.Perm.SameCycle.rfl.apply_right
  rw [show p r e.symm = r e from congrArg r e.symm_symm] at b
  rw [ret] at a; exact a.trans b

variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
private theorem at_rule (d : G.Dart) (small : faceSize r d = 3 ∨ faceSize r d = 4) :
    rule (vector r d.fst) (size r (r.symm d)) (size r d) (size r (r d)) = feeAt r d := by
  have eq : vector r d.fst = [3,3,3,3,4] ↔ faceVector r d.fst = [3,3,3,3,4] :=
    ⟨uncapped_eq (by decide),fun h => by simp [vector,h]⟩
  have cap (k : ℕ) : min 14 k = 4 ↔ k = 4 := by omega
  have center : size r d = faceSize r d := by unfold size; omega
  unfold rule feeAt Budget.fee
  simp only [eq,center]
  simp only [vector,Band.size,Costs.left,Costs.right,cap]
  split_ifs <;> simp_all

include hr hf hd hk in
private theorem f0 (d : G.Dart) (small : faceSize r d = 3 ∨ faceSize r d = 4) :
    fee (word r d) 0 = feeAt r d := by
  have F := word_facts r hr hd d
  have z := (checked _ (vector_mem r hf hd hk _) _ (List.mem_permutations'.mpr F.perm)).1
  rwa [sort_word r hr hf hd hk,F.last,F.zero,F.one,at_rule r d small] at z

include hr hf hd hk in
private theorem f1 (d : G.Dart) (small : faceSize r (r d) = 3 ∨ faceSize r (r d) = 4) :
    fee (word r d) 1 = feeAt r (r d) := by
  have F := word_facts r hr hd d
  have z := (checked _ (vector_mem r hf hd hk _) _ (List.mem_permutations'.mpr F.perm)).2
  rw [sort_word r hr hf hd hk,F.zero,F.one,F.two] at z
  have atR := at_rule r (r d) small
  rw [r.symm_apply_apply,show (r d).fst = d.fst from ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm] at atR
  exact z.trans atR

private theorem nn (d : G.Dart) : 0 ≤ feeAt r d := by
  unfold feeAt Budget.fee
  split_ifs <;> first | decide | unfold feeType; split <;> decide

open Classical in
include hr hf hd hk in
theorem gain_budget : ∑ e, gain r e ≤ ∑ d, (rslot r d + lslot r d) := by
  classical
  have leftB (e : G.Dart) : (recvL r e : ℚ)/100000 ≤ lslot r (srcL r e) := by
    unfold recvL lslot
    rw [sourceL_size]
    split_ifs with h h'
    · rw [f0 r hr hf hd hk _ (Or.inr ((sourceL_size r e).trans h.2))]
    all_goals have nonneg : (0 : ℚ) ≤ feeAt r (srcL r e) := by exact_mod_cast nn r _
              simp_all only [Int.cast_zero,zero_div]
              first | exact le_rfl | exact div_nonneg nonneg (by norm_num) | tauto
  have rightB (e : G.Dart) : (recvR r e : ℚ)/100000 ≤ rslot r (srcR r e) := by
    unfold recvR rslot
    rw [sourceR_size]
    by_cases on : tight r e ∧ (right r e = 3 ∨ right r e = 4)
    · rw [if_pos on,f1 r hr hf hd hk _ ((sourceR_size r e) ▸ on.2)]
      have act : trigger r e → active r (srcR r e).fst = true := fun ht =>
        decide_eq_true ⟨e,ht,((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right)⟩
      have tri : trigger r e → right r e = 3 := by
        intro t
        have sh : size r (r e) = 3 := (word_facts r hr hd e).one.symm.trans (congrArg (fun w : W => w[1]!) t.2.1)
        unfold size at sh; unfold right; omega
      change ((feeAt r (srcR r e) + (if trigger r e then 2300 else 0) : ℤ) : ℚ)/100000 ≤ _
      by_cases yes : trigger r e
      · simp only [if_pos yes,if_pos (tri yes),act yes,if_true,Int.cast_add,Int.cast_ofNat]
        ring_nf
        exact le_rfl
      · simp only [if_neg yes,add_zero]
        rcases on.2 with a|a
        · simp only [if_pos a]
          cases active r (srcR r e).fst <;> norm_num
        · simp [a]
    · have nonneg : (0 : ℚ) ≤ feeAt r (srcR r e) := by exact_mod_cast nn r _
      rw [if_neg on]; split_ifs <;> norm_num <;> linarith only [nonneg]
  let rev : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm,SimpleGraph.Dart.symm,SimpleGraph.Dart.symm_involutive,SimpleGraph.Dart.symm_involutive⟩
  let eR := (r.trans rev).trans r
  let eL := ((((p r).trans r.symm).trans r.symm).trans rev)
  have eqR : (∑ e, rslot r (srcR r e)) = ∑ e, rslot r e := Equiv.sum_comp eR _
  have eqL : (∑ e, lslot r (srcL r e)) = ∑ e, lslot r e := Equiv.sum_comp eL _
  have R := Finset.sum_le_sum (s := Finset.univ) (fun e _ => rightB e)
  have L := Finset.sum_le_sum (s := Finset.univ) (fun e _ => leftB e)
  simpa only [gain,add_div,Finset.sum_add_distrib,eqR,eqL] using add_le_add R L

end OMA.Ghidelli.ElevenFinal.Receipts

-- HeartSeedElevenVertex
namespace OMA.Ghidelli.HeartSeed.Full
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open ElevenFinal MediumFace Classical
def exception (l : List ℕ) (a x b : ℕ) : Prop :=
  (x = 7 ∧ l ∈ [[3,3,7],[3,3,3,7],[3,3,4,7]]) ∨
  (x = 5 ∧ (a ∈ [3,6,7] ∨ b ∈ [3,6,7]) ∧
    l ∉ [[3,3,5,7],[5,6,7],[3,3,3,3,5],[3,5,40],[3,5,41]])

instance (l : List ℕ) (a x b : ℕ) : Decidable (exception l a x b) := inferInstanceAs (Decidable (_ ∨ _))

def premium (l : List ℕ) (a x b : ℕ) : ℚ := if exception l a x b then 1/105+1/1000000 else 0

def smallPay (v : List ℕ) (K : ℚ) (β : Bool) (a x b : ℕ) : ℚ :=
  if x = 11 ∨ x = 13 then Budget.bigPay v K β a x b else 0

def bill (v : List ℕ) (K : ℚ) (β waive : Bool) (a x b : ℕ) : ℚ :=
  smallPay v K β a x b + longPart K x + other v K waive a x b +
    (if x = 3 then (Budget.fee v a x b : ℚ) / 100000 + (if waive then 2300/100000 else 0)
     else if x = 4 then 2*(Budget.fee v a x b : ℚ)/100000 else 0) + premium v a x b

def total (v : List ℕ) (K : ℚ) (β waive : Bool) (w : List ℕ) : ℚ :=
  ((List.range w.length).map fun i =>
    bill v K β waive w[(i+w.length-1)%w.length]! w[i]! w[(i+1)%w.length]!).sum

def test (t : FaceRow) := (List.range 99).all fun m =>
  let v := t.initial ++ [m]
  let K := prefixBase t.initial + (m : ℚ)⁻¹
  if (∀ a ∈ t.initial, a ≤ m) ∧ 3 ≤ m ∧ 0 < K then
    v.permutations'.all fun w =>
      if w[0]! = m then
        decide (∀ β waive : Bool, (waive = true → v = [3,4,4,5] ∧
            (w.rotate (w.idxOf 5) = [5,4,3,4])) →
          total v K β waive w ≤ K - target v)
      else true
  else true

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_1 : test ⟨[3, 3], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_2 : test ⟨[3, 4], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_3 : test ⟨[3, 5], none, none⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_4 : test ⟨[3, 6], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_5 : test ⟨[3, 7], some 41, some 30⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_6 : test ⟨[3, 8], some 23, some 20⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_7 : test ⟨[3, 9], some 17, some 16⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_8 : test ⟨[3, 10], some 14, some 14⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_9 : test ⟨[3, 11], some 13, some 12⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_10 : test ⟨[4, 4], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_11 : test ⟨[4, 5], some 19, some 17⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_12 : test ⟨[4, 6], some 11, some 11⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_13 : test ⟨[4, 7], some 9, some 9⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_14 : test ⟨[5, 5], some 9, some 10⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_15 : test ⟨[5, 6], some 7, some 7⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_16 : test ⟨[3, 3, 3], none, some 105⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_17 : test ⟨[3, 3, 4], some 11, some 11⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_18 : test ⟨[3, 3, 5], some 7, some 7⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_19 : test ⟨[3, 4, 4], some 5, some 6⟩ = true := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
private theorem checked_20 : test ⟨[3, 3, 3, 3], some 5, some 6⟩ = true := by decide +kernel

private theorem checked : faceRows.all test = true := by
  simp only [faceRows,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨checked_1, checked_2, checked_3, checked_4, checked_5, checked_6, checked_7, checked_8, checked_9, checked_10, checked_11, checked_12, checked_13, checked_14, checked_15, checked_16, checked_17, checked_18, checked_19, checked_20⟩

private theorem total_eq {q : ℕ} [NeZero q] (big : 3 ≤ q) (f : Fin q → ℕ) (v : List ℕ) (K : ℚ) (β waive : Bool) :
    total v K β waive (List.ofFn f) =
      ∑ i : Fin q, bill v K β waive (f (i-1)) (f i) (f (i+1)) := by
  unfold total
  rw [List.length_ofFn,←List.sum_toFinset _ (List.nodup_range)]
  simp only [List.toFinset_range]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have pos : 0 < q := NeZero.pos q
  have get (j : ℕ) (hj : j < q) : (List.ofFn f)[j]! = f ⟨j,hj⟩ := by
    rw [getElem!_pos _ j (by simpa using hj),List.getElem_ofFn]
  rw [get _ (Nat.mod_lt _ pos),get _ i.isLt,get _ (Nat.mod_lt _ pos)]
  congr 2
  · apply Fin.ext
    simp [Fin.sub_def,Nat.mod_eq_of_lt (show 1 < q by omega)]
    congr 1
    omega
  · apply Fin.ext
    simp [Fin.val_add]

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
noncomputable def actual (β waive : Fin n → Bool) (d : G.Dart) := bill (faceVector r d.fst) (curvature r d.fst)
  (β d.fst) (waive d.fst) (faceSize r (r.symm d)) (faceSize r d) (faceSize r (r d))

open Classical in
theorem available (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (hk : ∀ v, 0 < curvature r v) (cap : ∀ d, faceSize r d ≤ 98)
    (β waive : Fin n → Bool) (v : Fin n)
    (ok : waive v = true → faceVector r v = [3,4,4,5] ∧
      ∀ d : G.Dart, d.fst = v → faceSize r d = 5 → faceSize r (r.symm d) = 4 ∧ faceSize r (r d) = 4) :
    (∑ e ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), actual r β waive e) ≤ curvature r v - target (faceVector r v) := by
  classical
  obtain ⟨t,ht,m,hm,vec,eq⟩ := vertex_row r hf v (hd v) (hk v)
  obtain ⟨d,dv,root⟩ := (mem_faceVector_iff r v m).mp (by simp [vec])
  let s := Finset.univ.filter fun d : G.Dart => d.fst = v
  let q := s.card
  have deg : q = Nat.card (G.neighborSet v) := by
    simp [q,s,G.dart_fst_fiber_card_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have big : 3 ≤ q := deg ▸ hd v
  let _ : NeZero q := ⟨by omega⟩
  have mem : d ∈ s := by simp [s,dv]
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

  have hs := (faceVector_spec r v hf).1
  rw [vec,List.pairwise_append] at hs
  have ord : ∀ z ∈ t.initial, z ≤ m := fun z hz => hs.2.2 _ hz m (by simp)
  have test₀ := List.all_eq_true.mp checked t ht
  unfold test at test₀
  have hm' : m < 99 := by have := cap d; omega
  have h := List.all_eq_true.mp test₀ m (List.mem_range.mpr hm')
  rw [if_pos ⟨ord,hm,eq ▸ hk v⟩] at h
  have z := List.all_eq_true.mp h w (List.mem_permutations'.mpr (vec ▸ perm))
  have len : w.length = q := List.length_ofFn
  have get (j : ℕ) (hj : j < q) : w[j]! = f ⟨j,hj⟩ := by
    rw [getElem!_pos _ _ (by omega)]
    exact List.getElem_ofFn ..
  have a0 : a 0 = d := by simp [a]
  have f0 : w[0]! = m := by rw [get _ (by omega)]; simpa [f,a] using root
  rw [if_pos f0] at z
  have param (hw : waive v = true) : faceVector r v = [3,4,4,5] ∧ w.rotate (w.idxOf 5) = [5,4,3,4] := by
    obtain ⟨ve,corner⟩ := ok hw
    have vv := vec.symm.trans ve
    have mm : m = 5 := by simpa using congrArg List.getLast? vv
    have pm := perm
    rw [ve] at pm
    obtain ⟨back,front⟩ := corner d dv (root.trans mm)
    have next0 := next (0 : Fin q)
    have prev0 := prev (0 : Fin q)
    rw [a0] at next0 prev0
    have f1 : w[1]! = 4 := by
      rw [get 1 (by omega)]
      have h : (⟨1,by omega⟩ : Fin q) = 0+1 := by ext; simp [Nat.mod_eq_of_lt (show 1 < q by omega)]
      rw [h,show f (0+1) = faceSize r (a (0+1)) from rfl,←next0,front]
    have fl : w[w.length-1]! = 4 := by
      rw [len,get _ (by omega)]
      have h : (⟨q-1,by omega⟩ : Fin q) = 0-1 := by
        apply Fin.ext
        simp only [Fin.val_mk,Fin.sub_def,Fin.val_zero,Nat.add_zero]
        change q-1 = (q-(1%q))%q
        rw [Nat.mod_eq_of_lt (show 1 < q by omega),Nat.mod_eq_of_lt (show q-1 < q by omega)]
      rw [h,show f (0-1) = faceSize r (a (0-1)) from rfl,←prev0,back]
    have cert : ∀ z ∈ ([3,4,4,5] : List ℕ).permutations', z[0]! = 5 → z[1]! = 4 → z[z.length-1]! = 4 →
      z.rotate (z.idxOf 5) = [5,4,3,4] := by decide
    exact ⟨ve,cert _ (List.mem_permutations'.mpr pm) (f0.trans mm) f1 fl⟩
  rw [←eq,←vec] at z
  have budget := of_decide_eq_true z (β v) (waive v) param
  change (∑ e ∈ s, actual r β waive e) ≤ _
  rw [←image,Finset.sum_map]
  simpa only [w,total_eq big,actual,Function.Embedding.coeFn_mk,emb,av,prev,next,f] using budget

end OMA.Ghidelli.HeartSeed.Full

-- ElevenFinalTight
namespace OMA.Ghidelli.ElevenFinal.Tight
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Band Blue Boundary Waiver Costs Receipts
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private abbrev p := faceSuccessor r

private def half (b : Bool) (m : ℕ) : ℤ := if m = 13 then (if b then -361 else -121) else 0

private noncomputable def levy (d : G.Dart) := half (marked r d.fst) (right r d)

private theorem base_test : ∀ l ∈ Band.low, ∀ w ∈ l.permutations', ∀ b : Bool, w[0]! = 11 →
    ((base w + half b (outerSize w) + half b w[1]! : ℤ) : ℚ) ≤
    100000*((1-(l.length:ℚ)/2+(l.map (fun a : ℕ => (a:ℚ)⁻¹)).sum-2/209)*Mixed.weight l b) := by decide +kernel

variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hk : ∀ v, 0 < curvature r v)
include hr hf hd hk in
private theorem shared (e : G.Dart) (h : Pair (size r e) (size r e.symm)) :
    marked r e.fst = marked r e.snd := by
  have rev : Pair (size r e.symm) (size r e.symm.symm) := by
    rw [SimpleGraph.Dart.symm_symm]; exact h.elim (fun hh => Or.inr hh.symm) (fun hh => Or.inl hh.symm)
  apply Bool.eq_iff_iff.mpr
  exact (data r hr hf hd hk e h).marked_iff.trans ((reverse r e).symm.trans (data r hr hf hd hk e.symm rev).marked_iff.symm)

include hr hf hd hk in
private theorem vertex (e : G.Dart) (ht : tight r e) :
    ((base (word r e) + levy r ((p r).symm e) + levy r e : ℤ) : ℚ) ≤ 100000*pay r e := by
  classical
  let q := (p r).symm e
  have hs := ht.1
  have v := ht.2 e ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  have F := word_facts r hr hd e
  have vec : vector r e.fst = faceVector r e.fst := (show ∀ l ∈ Band.low, l.map (min 14) = l by decide) _ v
  have perm := F.perm
  rw [vec] at perm
  have hd0 : (word r e)[0]! = 11 := F.zero.trans (by simp [size,hs])
  have arith := base_test _ v _ (List.mem_permutations'.mpr perm) (marked r e.fst) hd0
  rw [←(faceVector_spec r _ hf).2.2.2] at arith
  have side (d : G.Dart) (root : d.fst = e.fst) : size r d = faceSize r d := by
    have mem := (mem_faceVector_iff r e.fst _).mpr ⟨d,root,rfl⟩
    have test : ∀ l ∈ Band.low, ∀ x ∈ l, x ≤ 14 := by decide
    exact min_eq_right (test _ v _ mem)
  have leftEq := F.last.trans (side _ ((hr _ _).mp Equiv.Perm.SameCycle.rfl.symm_apply_right).symm)
  have rightEq := F.one.trans (side _ ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm)
  change outerSize _ = left r e at leftEq
  change _ = right r e at rightEq
  have prev : right r q = left r e := by simpa only [q,Equiv.apply_symm_apply] using (left_succ r q).symm
  have identify : levy r q = half (marked r e.fst) (left r e) := by
    unfold levy; rw [prev]
    by_cases h : left r e = 13
    · have fs : faceSize r q = 11 := (faceSize_eq_of_sameCycle r (a := e) Equiv.Perm.SameCycle.rfl.symm_apply_right).symm.trans hs
      have other : size r q.symm = 13 := by rw [show q.symm = r.symm e by simp [q,incoming]]; change min 14 (left r e) = _; simp [h]
      have sh := shared r hr hf hd hk q (Or.inl ⟨by simp [size,fs],other⟩)
      have endpt : q.snd = e.fst := by
        have rt : (r q.symm).fst = q.symm.fst := ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
        change q.symm.fst = e.fst
        rw [show r q.symm = e from (p r).apply_symm_apply e] at rt
        exact rt.symm
      rw [endpt] at sh
      rw [sh]
    · simp [half,h]
  change ((base (word r e) + levy r q + levy r e : ℤ) : ℚ) ≤ _
  rw [identify]
  simpa only [pay,Budget.bigPay,hs,if_true,levy,leftEq,rightEq] using arith

private theorem thirteen_tri : ∀ t ∈ boundedTypes, ∀ w ∈ t.permutations',
  w[0]! = 13 → w[1]! = 3 → (w[2]! = 11 ↔ sorted w = [3,11,13]) := by decide +kernel

include hr hf hd hk in
private theorem across_blue (e : G.Dart) (he : faceSize r e = 11) (h : right r e = 13) :
    marked r e.fst = true ↔ sorted (word r (rsp r e)) = [3,11,13] ∧ sorted (word r (srcL r e)) = [3,11,13] := by
  let s := e.symm
  let d := p r e
  let y := srcL r e
  have F := word_facts r hr hd
  have sa : size r e = 11 := by simp [size,he]
  have sb : size r e.symm = 13 := by rw [cross_size]; change min 14 (right r e) = _; simp [h]
  have side : Pair (size r e) (size r e.symm) := Or.inl ⟨sa,sb⟩
  have reversed : Pair (size r s) (size r s.symm) := Or.inr ⟨sb,by simpa [s] using sa⟩
  have D := data r hr hf hd hk s reversed
  have idY : y = (r d).symm := by
    change (r.symm (r.symm (r s))).symm = (r (r s)).symm
    rw [r.symm_apply_apply,D.before]
  have yr : size r (r y) = 3 := by rw [←cross_size,idY,SimpleGraph.Dart.symm_symm]; exact D.third
  have y0 : size r y = 13 := by rw [idY,cross_size]; change size r (r (r (r s))) = _; rwa [D.order]
  have test := thirteen_tri _ (vector_mem r hf hd hk _) _ (List.mem_permutations'.mpr (F y).perm)
    ((F y).zero.trans y0) ((F y).one.trans yr)
  have f : flag r s.fst ↔ sorted (word r y) = [3,11,13] := by
    rw [←test,(F y).two]
    have id : size r (p r (r (r s))).symm = size r (r (r y)) := by
      rw [←cross_size]; congr 2; rw [idY]; rfl
    constructor
    · rintro ⟨t,hv,ht,op⟩
      rwa [D.triangle _ hv ht,id] at op
    · intro ok
      exact ⟨r (r s),((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm.trans
        (((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm),D.third,id.trans ok⟩
  rw [(data r hr hf hd hk e side).marked_iff]
  change (Pair _ _ ∧ flag r e.fst ∧ flag r s.fst) ↔ _
  rw [f,(flag_source r hr hf hd hk e side).2.2.2 sb]
  simp [side,y]

include hr hf hd hk in
private theorem outgoing (e : G.Dart) (ht : tight r e) :
    extra (word r e) (word r (rsp r e)) (word r (p r e)) (word r (srcL r e)) =
      2*levy r e + recvR r e + recvL r e := by
  classical
  have F := word_facts r hr hd (rsp r e)
  have fs : (word r (rsp r e))[1]! = min 14 (right r e) :=
    F.one.trans (congrArg (min 14) (sourceR_size r e))
  unfold extra levy half recvR recvL
  rw [fs]
  have test (k : ℕ) (hk : k < 14) : min 14 (right r e) = k ↔ right r e = k := by omega
  simp only [test 13 (by decide),test 3 (by decide),test 4 (by decide),ht,true_and]
  by_cases h13 : right r e = 13
  · have eq := across_blue r hr hf hd hk e ht.1 h13
    simp only [h13,if_true]
    split_ifs <;> simp_all
  · have triangle : trigger r e → right r e = 3 := by
      intro H
      have hh := (word_facts r hr hd e).one.symm.trans (congrArg (fun w : W => w[1]!) H.2.1)
      change min 14 (right r e) = 3 at hh
      omega
    have tt : trigger r e ↔ sorted (word r (rsp r e)) = [3,4,4,5] ∧ word r e = [11,3,4,3] ∧ word r (p r e) = [11,3,4,3] := by
      simp only [trigger,ht,true_and,and_left_comm,and_comm]
    rw [tt] at triangle ⊢
    simp only [h13,if_false,mul_zero,zero_add]
    split_ifs <;> simp_all

open Classical in
include hr hf hd hk in
theorem positive (a : G.Dart) (ht : tight r a) : 0 < ∑ e ∈ boundaryDarts r a, (pay r e + gain r e) := by
  classical
  let d := Boundary.walk r (N := 11) a
  have atFace (i : Fin 11) : tight r (d i) := by
    have sc : (p r).SameCycle a (d i) := Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
    refine ⟨face r a ht.1 i,fun e he => ht.2 e ((mem_boundaryDarts r).mpr (sc.trans ((mem_boundaryDarts r).mp he)))⟩
  have nx := next r a ht.1
  have prev (i : Fin 11) : (p r).symm (d i) = d (i-1) := by
    have z := nx (i-1)
    rw [sub_add_cancel] at z
    exact (p r).symm_apply_eq.mpr z
  have shift : (∑ i : Fin 11, levy r (d (i-1))) = ∑ i, levy r (d i) := by
    have z (j : Fin 11) : (∑ i : Fin 11, levy r (d (i+j))) = ∑ i, levy r (d i) :=
      Equiv.sum_comp (Equiv.addRight j) (fun i => levy r (d i))
    simpa only [sub_eq_add_neg] using z (-1)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => vertex r hr hf hd hk (d i) (atFace i))
  have extraEq (i : Fin 11) : charge r (d i) = base (word r (d i)) + (2*levy r (d i) + recvR r (d i) + recvL r (d i)) :=
    congrArg _ (outgoing r hr hf hd hk _ (atFace i))
  have ne := band_positive r hr hf hd hk a ht.1 ht.2
  have pos : (0 : ℤ) < ∑ i : Fin 11, charge r (d i) := by
    rw [←Fin.sum_univ_eq_sum_range] at ne
    exact ne
  rw [Finset.sum_congr rfl (fun i _ => extraEq i)] at pos
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at pos
  have posQ : (0 : ℚ) < (∑ i : Fin 11, (base (word r (d i)) : ℚ)) + (2*(∑ i, (levy r (d i) : ℚ)) +
      (∑ i, (recvR r (d i) : ℚ)) + ∑ i, (recvL r (d i) : ℚ)) := by exact_mod_cast pos
  have shiftQ : (∑ i : Fin 11, (levy r (d (i-1)) : ℚ)) = ∑ i, (levy r (d i) : ℚ) := by exact_mod_cast shift
  simp only [prev,Int.cast_add,Finset.sum_add_distrib,shiftQ,←Finset.mul_sum] at total
  rw [sum_face r a ht.1]
  change 0 < ∑ i : Fin 11, (pay r (d i) + gain r (d i))
  simp only [gain,Finset.sum_add_distrib,←Finset.sum_div]
  linarith only [posQ,total]

end OMA.Ghidelli.ElevenFinal.Tight

-- HeartSeedElevenFaces
namespace OMA.Ghidelli.HeartSeed.Full
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open ElevenFinal ElevenFinal.Costs ElevenFinal.Boundary ElevenFinal.Receipts ElevenFinal.Waiver MediumFace
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private theorem fee_nonneg (w : Band.W) (k : ℕ) : 0 ≤ Band.fee w k := by
  unfold Band.fee; split_ifs <;> first | decide | unfold Band.feeType; split <;> decide

private theorem gain_nonneg (d : G.Dart) : 0 ≤ gain r d := by
  classical
  have nr : 0 ≤ recvR r d := by
    unfold recvR; split_ifs <;> first | exact le_rfl | linarith only [fee_nonneg (Band.word r (Band.rsp r d)) 1]
  have nl : 0 ≤ recvL r d := by unfold recvL; split <;> first | exact le_rfl | exact fee_nonneg _ _
  dsimp only [gain]; positivity

noncomputable def facePay (d : G.Dart) : ℚ :=
  if faceSize r d = 11 ∨ faceSize r d = 13 then pay r d else 0

noncomputable def net (d : G.Dart) := facePay r d + gain r d

open Classical in
private theorem face_totals (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) (a : G.Dart) :
    0 ≤ ∑ e ∈ boundaryDarts r a, net r e ∧
    (faceSize r a = 11 → 0 < ∑ e ∈ boundaryDarts r a, net r e) := by
  classical
  let S := boundaryDarts r a
  have fs (e) (em : e ∈ S) : faceSize r e = faceSize r a :=
    (faceSize_eq_of_sameCycle r ((mem_boundaryDarts r).mp em)).symm
  have gg := Finset.sum_nonneg (s := S) (fun e _ => gain_nonneg r e)
  change 0 ≤ ∑ e ∈ S, net r e ∧ (faceSize r a = 11 → 0 < ∑ e ∈ S, net r e)
  simp only [net,Finset.sum_add_distrib]
  have netEq (h : faceSize r a = 11 ∨ faceSize r a = 13) : (∑ e ∈ S, facePay r e) = ∑ e ∈ S, pay r e := by
    apply Finset.sum_congr rfl
    intro e em; simp only [facePay,fs _ em,h,if_true]
  by_cases h11 : faceSize r a = 11
  · have strict : 0 < (∑ e ∈ S, pay r e) + ∑ e ∈ S, gain r e := by
      by_cases ring : tight r a
      · simpa only [Finset.sum_add_distrib] using Tight.positive r hr hf hp.2.1 hk a ring
      · have miss : ∃ e ∈ S, faceVector r e.fst ∉ Mixed.low := by
          by_contra! all
          exact ring ⟨h11,all⟩
        exact add_pos_of_pos_of_nonneg (mixed11 r hr hf hp.2.1 hk a h11 miss) gg
    rw [netEq (Or.inl h11)]
    exact ⟨strict.le,fun _ => strict⟩
  constructor
  · by_cases h13 : faceSize r a = 13
    · have z := thirteen r hr hf hp.2.1 hk a h13
      change 0 < ∑ e ∈ S, pay r e at z
      rw [netEq (Or.inr h13)]
      linarith only [z,gg]
    · have zero : (∑ e ∈ S, facePay r e) = 0 := Finset.sum_eq_zero fun e em => by
        simp only [facePay,fs _ em,h11,h13,false_or,if_false]
      rw [zero,zero_add]; exact gg
  · exact fun h => (h11 h).elim

open Classical in
theorem eleven_positive (hp : IsPCC G)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (a : G.Dart) (ha : faceSize r a = 11) : 0 < ∑ d, net r d := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid (faceSuccessor r))
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  rw [←Finset.sum_fiberwise Finset.univ q]
  have eqs (d : G.Dart) : Finset.univ.filter (fun e => q e = q d) = boundaryDarts r d := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_boundaryDarts]
    exact ⟨fun h => Quotient.exact h.symm,fun h => (Quotient.sound h).symm⟩
  apply Finset.sum_pos'
  · intro x _
    obtain ⟨d,rfl⟩ := Quotient.mk_surjective x
    rw [eqs]
    exact (face_totals r hp hr hf hk d).1
  · refine ⟨q a,Finset.mem_univ _,?_⟩
    rw [eqs]
    exact (face_totals r hp hr hf hk a).2 ha

end OMA.Ghidelli.HeartSeed.Full

-- HeartSeedElevenChain
namespace OMA.Ghidelli.HeartSeed.Full
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open ElevenFinal ElevenFinal.Costs ElevenFinal.Boundary ElevenFinal.Receipts ElevenFinal.Waiver
open MediumFace Heart Classical
variable {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
set_option maxRecDepth 4096 in
private noncomputable def levyAt (d : G.Dart) := premium (faceVector r d.fst) (left r d) (faceSize r d) (right r d)

include hp hr he hf hk in
set_option maxRecDepth 4096 in
theorem ledger :
    ∑ d, net r d + ∑ d, longCharge r d + ∑ d, refund r d + ∑ d, unspentSeven r d +
      ∑ d, levyAt r d ≤ ∑ v, (curvature r v - target (faceVector r v)) := by
  let β := Blue.marked r
  let w := active r
  have loc (x : Fin 209) := available r hr hf hp.2.1 hk (face_le_98_of_209_le r hp le_rfl hr he hf hk)
    β w x (fun hw => by
      obtain ⟨shape,f⟩ := waived r hr hf hp.2.1 hk x hw
      exact ⟨shape,fun d hd h₅ => ⟨(f d hd h₅).1,(f d hd h₅).2.1⟩⟩)
  have sm := other_budget r hr hf hp.2.1 hk w (by
    intro d h h₅ _ _
    exact ((waived r hr hf hp.2.1 hk d.fst h).2 d rfl h₅).2.2)
  have gains := gain_budget r hr hf hp.2.1 hk
  have sums := Finset.sum_le_sum (s := Finset.univ) (fun x _ => loc x)
  rw [Finset.sum_fiberwise] at sums
  have split (d : G.Dart) : actual r β w d = facePay r d + longPart (curvature r d.fst) (faceSize r d) +
      otherActual r w d + (rslot r d + lslot r d) + levyAt r d := by
    simp only [actual,bill,facePay,smallPay,pay,otherActual,rslot,lslot,levyAt,feeAt,left,right,β,w]
    split_ifs <;> first | (exfalso; omega) | ring
  simp only [split,Finset.sum_add_distrib] at sums
  rw [Finset.sum_add_distrib] at gains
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
  have re := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => both d)
  simp only [Finset.sum_add_distrib,perm] at re
  simp only [net,Finset.sum_add_distrib]
  linarith only [sums,gains,sm,re]

include hp hr he hf hk in
set_option maxRecDepth 4096 in
theorem chain_of_eleven (a : G.Dart) (h11 : faceSize r a = 11) :
    ∃ x : G.Dart, ∀ d ∈ chainMarks r x, Marked r d := by
  have z := ledger r hp hr he hf hk
  have pos := eleven_positive r hp hr hf hk a h11
  have ub := budget_cap r he
  have longNN := (long_sum r hp hr he hf hk).1
  have refNN (d : G.Dart) : 0 ≤ refund r d := by unfold refund; split <;> first | rfl | exact unusedTip_nonneg r _
  have prNN (d : G.Dart) : 0 ≤ levyAt r d := by unfold levyAt premium; split <;> norm_num
  have f := Finset.sum_nonneg (s := Finset.univ) (fun d _ => refNN d)
  have u := Finset.sum_nonneg (s := Finset.univ) (fun d _ => unspentSeven_nonneg r d)
  have c := Finset.sum_nonneg (s := Finset.univ) (fun d _ => prNN d)
  have cap : ∑ d, longCharge r d + ∑ d, refund r d ≤ 1/105 := by linarith only [z,pos,ub,u,c]
  have excl (e : G.Dart) : ¬ exception (faceVector r e.fst) (left r e) (faceSize r e) (right r e) := by
    intro bad
    have lim := Finset.single_le_sum (fun d _ => prNN d) (Finset.mem_univ e)
    rw [levyAt,premium,if_pos bad] at lim
    linarith only [lim,z,pos,ub,u,f,longNN]
  have seed : ∃ v, Diamond (faceVector r v) := by
    by_contra! nd
    have base (v : Fin 209) : target (faceVector r v) = 2/209 := if_neg (fun h => nd v (h.elim Or.inr Or.inl))
    simp only [base,Finset.sum_sub_distrib,gaussBonnet G r he,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at z
    linarith only [z,pos,longNN,f,u,c]
  have tri := triangle_rules_of_limits r hp hr (fun v h => by
    have m : 7 ∈ faceVector r v := (by decide : ∀ l ∈ shortBad, 7 ∈ l) _ h
    obtain ⟨e,ev,s⟩ := (mem_faceVector_iff r v 7).mp m
    apply excl e
    exact Or.inl ⟨s,ev ▸ h⟩) (fun e => by
      have pt := Finset.single_le_sum (fun d _ => unspentSeven_nonneg r d) (Finset.mem_univ e)
      linarith only [pt,z,pos,ub,f,longNN,c])
  apply chain_of_local_rules r hr hf hp.2.1 hk _ tri seed
  apply pentagon_pure_of_no_crossing r hp hr
  intro d crossed
  obtain ⟨sz,edge,nd₁,nd₂⟩ := crossed
  apply excl d
  refine Or.inr ⟨sz,edge,?_⟩
  have four := no_four_of_cap r hp hr he hf hk cap d.fst
  have fat {m : ℕ} (hm : forty m) : faceVector r d.fst ≠ [3,5,m] := by
    intro vec
    obtain ⟨e,ev,s⟩ := (mem_faceVector_iff r d.fst m).mp (by simp [vec])
    have h := (no_fat_of_cap r hp hr he hf hk cap e (s ▸ hm)).2
    exact h (by rw [ev,s,vec])
  simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
    And.intro nd₂ ⟨nd₁,four,fat (Or.inl rfl : forty 40),fat (Or.inr rfl : forty 41)⟩

end OMA.Ghidelli.HeartSeed.Full

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1.H2 := by
  rintro G hp r hr he hf hk vec p move marked ⟨v,hv⟩
  change OMA.Ghidelli.faceVector r v = [3,3,4,11] at hv
  obtain ⟨a,_,ha⟩ := (OMA.Ghidelli.mem_faceVector_iff r v 11).mp (by simp [hv])
  exact OMA.Ghidelli.HeartSeed.Full.chain_of_eleven r hp hr he hf hk a ha
