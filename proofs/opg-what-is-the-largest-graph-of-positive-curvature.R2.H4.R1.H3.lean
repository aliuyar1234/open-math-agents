import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1

namespace OMA.Ghidelli.Surgery
open Matrix
open scoped Matrix
variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
def Regions {I W : Type} (a b : I → W) := Quot (fun x y => ∃ i, a i = x ∧ b i = y)

def region {I W : Type} (a b : I → W) (w : W) : Regions a b := Quot.mk _ w

theorem region_edge {I W : Type} (a b : I → W) (i : I) :
    region a b (a i) = region a b (b i) := Quot.sound ⟨i,rfl,rfl⟩

instance {I W : Type} [Finite W] (a b : I → W) : Finite (Regions a b) :=
  Finite.of_surjective (region a b) Quot.mk_surjective

noncomputable def incidence (a b : E → V) : Matrix E V ℚ := by
  classical exact fun i v => (if a i = v then 1 else 0) - (if b i = v then 1 else 0)

omit [Fintype E] in
private theorem gradient (a b : E → V) (x : V → ℚ) (i : E) :
    ((incidence a b).mulVec x) i = x (a i) - x (b i) := by
  classical simp [Matrix.mulVec, dotProduct, incidence, sub_mul, Finset.sum_sub_distrib,ite_mul]

omit [Fintype E] in
theorem incidence_rank (a b : E → V) :
    (incidence a b).rank + Nat.card (Regions a b) = Fintype.card V := by
  classical
  let M := (incidence a b).mulVecLin
  have spec (x : V → ℚ) : x ∈ LinearMap.ker M ↔ ∀ i, x (a i) = x (b i) := by
    simp only [LinearMap.mem_ker, M, Matrix.mulVecLin_apply, funext_iff,gradient,
      Pi.zero_apply,sub_eq_zero]
  let pull : (Regions a b → ℚ) →ₗ[ℚ] LinearMap.ker M := {
    toFun := fun g => ⟨fun v => g (region a b v), (spec _).2 (fun i => congrArg g (region_edge a b i))⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective pull := by
    constructor
    · intro x y eq
      funext q
      obtain ⟨v,rfl⟩ := Quot.mk_surjective q
      exact congrFun (congrArg Subtype.val eq) v
    · intro x
      refine ⟨Quot.lift x.val ?_,Subtype.ext rfl⟩
      rintro _ _ ⟨i,rfl,rfl⟩
      exact (spec _).1 x.property i
  let _ := Fintype.ofFinite (Regions a b)
  have k := (LinearEquiv.ofBijective pull bij).finrank_eq
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card] at k
  have h := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,←k] at h
  exact h

omit [Fintype E] [Fintype F] in
private theorem incidence_mul (a b : E → V) (N : Matrix V F ℚ) (i : E) (j : F) :
    (incidence a b * N) i j = N (a i) j - N (b i) j := by
  exact gradient a b (N.col j) i

abbrev Outside (c d : E → F) (S : Finset E) :=
  Regions (fun e : {e // e ∉ S} => c e) (fun e : {e // e ∉ S} => d e)

abbrev Inside (a b : E → V) (S : Finset E) :=
  Regions (fun e : S => a e) (fun e : S => b e)

private theorem cut_bound [Nonempty F] (a b : E → V) (c d : E → F)
    (conn : Subsingleton (Regions c d))
    (boundary : (incidence a b)ᵀ * incidence c d = 0) (S : Finset E) :
    Fintype.card V + Nat.card (Outside c d S) ≤ S.card + Nat.card (Inside a b S) + 1 := by
  classical
  let Q := Outside c d S
  let _ : Fintype Q := Fintype.ofFinite _
  let q : F → Q := region _ _
  have agree (e : E) (h : e ∉ S) : q (c e) = q (d e) := region_edge (fun i : {i // i ∉ S} => c i) (fun i => d i) ⟨e,h⟩
  let ac (e : S) := a e
  let bc (e : S) := b e
  let cc (e : S) := q (c e)
  let dc (e : S) := q (d e)
  let t : Q → Regions cc dc := region _ _
  have all (i : E) : t (q (c i)) = t (q (d i)) := by
    by_cases h : i ∈ S
    · exact region_edge cc dc ⟨i,h⟩
    · rw [agree _ h]
  let lift : Regions c d → Regions cc dc := Quot.lift (t ∘ q)
    (by rintro _ _ ⟨i,rfl,rfl⟩; exact all i)
  have : Subsingleton (Regions cc dc) := by
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := Quot.mk_surjective x
    obtain ⟨y,rfl⟩ := Quot.mk_surjective y
    obtain ⟨x,rfl⟩ := Quot.mk_surjective x
    obtain ⟨y,rfl⟩ := Quot.mk_surjective y
    exact congrArg lift (conn.elim (region c d x) (region c d y))
  have : Nonempty (Regions cc dc) := ⟨t (q (Classical.arbitrary F))⟩
  have rc := incidence_rank cc dc
  rw [Nat.card_unique,← Nat.card_eq_fintype_card] at rc
  have ra := incidence_rank ac bc
  let P : Matrix F Q ℚ := fun f j => if q f = j then 1 else 0
  have push (i : E) (j : Q) :
      (incidence c d * P) i j = (incidence (q ∘ c) (q ∘ d)) i j := by
    rw [incidence_mul]; rfl
  have z : (incidence a b)ᵀ * (incidence c d * P) = 0 := by rw [←Matrix.mul_assoc,boundary,Matrix.zero_mul]
  have restricted : (incidence ac bc)ᵀ * incidence cc dc = 0 := by
    ext v j
    have hz := congrFun (congrFun z v) j
    simp only [Matrix.mul_apply,Matrix.transpose_apply, Matrix.zero_apply, push] at hz ⊢
    change ∑ i : S, (incidence a b i v) * (incidence (q ∘ c) (q ∘ d) i j) = 0
    rw [Finset.sum_coe_sort S (fun i => incidence a b i v * incidence (q ∘ c) (q ∘ d) i j)]
    rw [←hz]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp [incidence,agree i hi]
  have ineq := Matrix.rank_add_rank_le_card_of_mul_eq_zero restricted
  rw [Matrix.rank_transpose,Fintype.card_coe] at ineq
  change (incidence ac bc).rank + Nat.card (Inside a b S) = Fintype.card V at ra
  change (incidence cc dc).rank + 1 = Nat.card (Outside c d S) at rc
  omega

theorem region_count [Nonempty F] [Nonempty V] (a b : E → V) (c d : E → F)
    (primal : Subsingleton (Regions a b)) (dual : Subsingleton (Regions c d))
    (boundary : (incidence a b)ᵀ * incidence c d = 0)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2) (S : Finset E) :
    Fintype.card V + Nat.card (Outside c d S) = S.card + Nat.card (Inside a b S) + 1 := by
  classical
  apply le_antisymm (cut_bound a b c d dual boundary S)
  have tr := congrArg Matrix.transpose boundary
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,Matrix.transpose_zero] at tr
  have h := cut_bound c d a b primal tr Sᶜ
  have leftEq : Nat.card (Outside a b Sᶜ) = Nat.card (Inside a b S) := by
    congr 1; unfold Outside Inside Regions
    congr 1; funext x y; apply propext; simp
  have rightEq : Nat.card (Inside c d Sᶜ) = Nat.card (Outside c d S) := by
    congr 1; unfold Outside Inside Regions
    congr 1; funext x y; apply propext; simp
  rw [leftEq,rightEq] at h
  have := Finset.card_compl_add_card S
  omega

end OMA.Ghidelli.Surgery

namespace OMA.Ghidelli.Surgery
theorem barrier_components {E V : Type} [Fintype V] (a b : E → V)
    (W : Finset V) (w : V) (hw : w ∈ W) (inside : ∀ e, a e ∈ W ∧ b e ∈ W)
    (connected : ∀ v ∈ W, region a b v = region a b w) :
    Nat.card (Regions a b) + W.card = Fintype.card V + 1 := by
  classical
  let color (v : V) : Option {v // v ∉ W} := if h : v ∈ W then none else some ⟨v,h⟩
  let label : Regions a b → Option {v // v ∉ W} := Quot.lift color (by
    rintro _ _ ⟨e,rfl,rfl⟩; simp [color,(inside e).1,(inside e).2])
  let repr : Option {v // v ∉ W} → Regions a b
    | none => region a b w
    | some v => region a b v
  let eqv : Regions a b ≃ Option {v // v ∉ W} := {
    toFun := label
    invFun := repr
    left_inv := by
      rintro ⟨v⟩
      change repr (color v) = region a b v
      by_cases h : v ∈ W
      · simpa [color,h,repr] using (connected v h).symm
      · simp [color,h,repr]
    right_inv := by
      rintro (_|⟨v,h⟩)
      · change color w = none; simp [color,hw]
      · change color v = _; simp [color,h] }
  have hc := Nat.card_congr eqv
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_subtype_compl,
    Fintype.card_coe] at hc
  have := Finset.card_le_univ W
  omega

theorem isolated_face {E F : Type} (c d : E → F) (S : Finset E) (T : Finset F)
    (isolate : ∀ e ∉ S, c e ∉ T ∧ d e ∉ T) {f g : F} (hf : f ∈ T)
    (eq : region (fun e : {e // e ∉ S} => c e) (fun e => d e) f = region _ _ g) : f = g := by
  classical
  let color (x : F) := x = f
  let test : Outside c d S → Prop := Quot.lift color (by
    rintro _ _ ⟨e,rfl,rfl⟩
    have h := isolate e e.property
    change (c e = f) = (d e = f)
    exact propext ⟨fun k => False.elim (h.1 (k.symm ▸ hf)), fun k => False.elim (h.2 (k.symm ▸ hf))⟩)
  have h := congrArg test eq
  change (f = f) = (g = f) at h
  exact (Eq.mp h rfl).symm

theorem isolated_injective {E F : Type} (c d : E → F) (S : Finset E) (T : Finset F)
    (isolate : ∀ e ∉ S, c e ∉ T ∧ d e ∉ T) :
    Set.InjOn (region (fun e : {e // e ∉ S} => c e) (fun e => d e)) T := by
  classical
  let color (f : F) := if f ∈ T then some f else none
  let q : Outside c d S → Option F := Quot.lift color (by
    rintro _ _ ⟨e,rfl,rfl⟩
    simp [color,(isolate e e.property).1,(isolate e e.property).2])
  intro x hx y hy eq
  have h := congrArg q eq
  change color x = color y at h
  simpa [color,Finset.mem_coe.mp hx,Finset.mem_coe.mp hy] using h

end OMA.Ghidelli.Surgery

namespace OMA.Ghidelli.Surgery
noncomputable section
open Classical
variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
abbrev loc (c d : E → F) (S : Finset E) : F → Outside c d S :=
  region _ _

def diskEdges [DecidableEq E] (c d : E → F) (S : Finset E) (j : Outside c d S) : Finset E :=
  Sᶜ.filter fun e => loc c d S (c e) = j

omit [Fintype E] [Fintype F] in
private theorem location_agrees (c d : E → F) (S : Finset E) (e : E) (h : e ∉ S) :
    loc c d S (c e) = loc c d S (d e) :=
  region_edge (fun i : {e // e ∉ S} => c i) (fun i => d i) ⟨e,h⟩

private theorem refinement_count [DecidableEq E] (c d : E → F) (S : Finset E) (j : Outside c d S) :
    let A := diskEdges c d S j
    Nat.card (Outside c d (S ∪ A)) + 1 =
      Nat.card (Outside c d S) + Nat.card {f // loc c d S f = j} := by
  intro A
  let q := loc c d S
  let q' := loc c d (S ∪ A)
  let U := {f // q f = j}
  let W := {k : Outside c d S // k ≠ j}
  let color (f : F) : U ⊕ W := if h : q f = j then Sum.inl ⟨f,h⟩ else Sum.inr ⟨q f,h⟩
  have spec (e : E) (h : e ∉ S) : e ∈ A ↔ q (c e) = j := by simp [A,diskEdges,h,q]
  let lower : Outside c d (S ∪ A) → U ⊕ W := Quot.lift color (by
    rintro _ _ ⟨⟨e,he⟩,rfl,rfl⟩
    have hs : e ∉ S := fun h => he (Finset.mem_union_left _ h)
    have hj : q (c e) ≠ j := fun h => he (Finset.mem_union_right _ ((spec e hs).2 h))
    have same : q (c e) = q (d e) := location_agrees c d S e hs
    simp [color,hj,←same])
  let mark (f : F) : Option (Outside c d (S ∪ A)) := if q f = j then none else some (q' f)
  let collapse : Outside c d S → Option (Outside c d (S ∪ A)) := Quot.lift mark (by
    rintro _ _ ⟨⟨e,he⟩,rfl,rfl⟩
    have same : q (c e) = q (d e) := location_agrees c d S e he
    by_cases h : q (c e) = j
    · simp [mark,←same,h]
    · have outside : e ∉ S ∪ A := fun hh => (Finset.mem_union.mp hh).elim he (fun hh => h ((spec _ he).1 hh))
      simp [mark,←same,h,show q' (c e) = q' (d e) from location_agrees c d (S ∪ A) e outside])
  have inj : Function.Injective lower := by
    rintro ⟨f⟩ ⟨g⟩ eq
    change color f = color g at eq
    by_cases hf : q f = j <;> by_cases hg : q g = j <;> simp [color,hf,hg] at eq
    · exact congrArg q' (congrArg Subtype.val eq)
    · have h := congrArg collapse (congrArg Subtype.val eq)
      change mark f = mark g at h
      change q' f = q' g
      simpa only [mark,if_neg hf,if_neg hg,Option.some.injEq] using h
  have surj : Function.Surjective lower := by
    rintro (⟨f,h⟩|⟨k,h⟩)
    · exact ⟨q' f,by change color f = _; simp [color,h]⟩
    · obtain ⟨f,rfl⟩ := Quot.mk_surjective k
      exact ⟨q' f,by change color f = _; simp [color,show q f ≠ j from h]; rfl⟩
  let _ : Fintype (Outside c d S) := Fintype.ofFinite _
  have cc := Nat.card_congr (Equiv.ofBijective lower ⟨inj,surj⟩)
  rw [Nat.card_sum] at cc
  have rest : Nat.card W + 1 = Nat.card (Outside c d S) := by
    change Nat.card {k : Outside c d S // k ≠ j} + 1 = _
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_unique]
    have : Nonempty (Outside c d S) := ⟨j⟩
    have := Fintype.card_pos (α := Outside c d S)
    omega
  change Nat.card (Outside c d (S ∪ A)) + 1 = Nat.card (Outside c d S) + Nat.card U
  omega

omit [Fintype E] in
private theorem enlarged_connected [DecidableEq E] [DecidableEq V] (a b : E → V) (full : Subsingleton (Regions a b))
    (B A : Finset E) (W L : Finset V) (w : V) (hw : w ∈ W)
    (anchor : ∀ v ∈ W, region (fun e : B => a e) (fun e => b e) v = region _ _ w)
    (fullStar : ∀ e, a e ∈ L ∨ b e ∈ L → e ∈ B ∪ A)
    (ends : ∀ e ∈ B ∪ A, a e ∈ W ∪ L ∧ b e ∈ W ∪ L) :
    Nat.card (Inside a b (B ∪ A)) + (W ∪ L).card = Fintype.card V + 1 := by
  let K := B ∪ A
  let α (e : K) := a e
  let β (e : K) := b e
  let q := region α β
  let embed : Inside a b B → Inside a b K := Quot.lift q (by
    rintro _ _ ⟨⟨e,he⟩,rfl,rfl⟩
    exact region_edge α β ⟨e,Finset.mem_union_left _ he⟩)
  have same (v : V) (h : v ∈ W) : q v = q w := congrArg embed (anchor v h)
  let color (v : V) := if v ∈ W ∪ L then q v else q w
  have value (v : V) (h : v ∉ L) : color v = q w := by
    by_cases hw' : v ∈ W <;> simp [color,hw',h,same v]
  let all : Regions a b → Inside a b K := Quot.lift color (by
    rintro _ _ ⟨e,rfl,rfl⟩
    by_cases h : e ∈ K
    · have en := ends e h
      simp only [color,if_pos en.1,if_pos en.2]
      exact region_edge α β ⟨e,h⟩
    · exact (value _ (fun hl => h (fullStar _ (Or.inl hl)))).trans
        (value _ (fun hl => h (fullStar _ (Or.inr hl)))).symm)
  apply barrier_components α β (W ∪ L) w (Finset.mem_union_left _ hw) (fun e => ends _ e.property)
  intro v h
  have conn := congrArg all (full.elim (region a b v) (region a b w))
  change color v = color w at conn
  simpa only [color,if_pos h,if_pos (Finset.mem_union_left L hw)] using conn

theorem disk_euler [DecidableEq E] [DecidableEq V] (a b : E → V) (c d : E → F)
    (primal : Subsingleton (Regions a b))
    (regions : ∀ B : Finset E, Fintype.card V + Nat.card (Outside c d B) = B.card + Nat.card (Inside a b B) + 1)
    (B : Finset E) (j : Outside c d B) (W L : Finset V) (w : V) (hw : w ∈ W)
    (dis : Disjoint W L) (ends : ∀ e ∈ B, a e ∈ W ∧ b e ∈ W)
    (anchor : ∀ v ∈ W, region (fun e : B => a e) (fun e => b e) v = region _ _ w)
    (fullStar : ∀ e, a e ∈ L ∨ b e ∈ L → e ∈ B ∪ diskEdges c d B j)
    (newEnds : ∀ e ∈ diskEdges c d B j, a e ∈ W ∪ L ∧ b e ∈ W ∪ L) :
    L.card + Nat.card {f // region (fun e : {e // e ∉ B} => c e) (fun e => d e) f = j} =
      (diskEdges c d B j).card + 1 := by
  let A := diskEdges c d B j
  have dEdges : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro e he h
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) he
  have conn := enlarged_connected a b primal B A W L w hw anchor fullStar (by
    intro e h
    rcases Finset.mem_union.mp h with h|h
    · exact ⟨Finset.mem_union_left _ (ends e h).1,Finset.mem_union_left _ (ends e h).2⟩
    · exact newEnds e h)
  have old := barrier_components (fun e : B => a e) (fun e => b e) W w hw (fun e => ends _ e.property) anchor
  have first := regions B
  have second := regions (B ∪ A)
  have refineCount := refinement_count c d B j
  change Nat.card (Outside c d (B ∪ A)) + 1 = _ at refineCount
  change Nat.card (Inside a b B) + W.card = _ at old
  rw [Finset.card_union_of_disjoint dis] at conn
  rw [Finset.card_union_of_disjoint dEdges] at second
  change L.card + Nat.card {f // loc c d B f = j} = A.card + 1
  omega

end
end OMA.Ghidelli.Surgery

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

end OMA.Ghidelli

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
end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
theorem mem_faceVector_iff {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
    (v : Fin n) (m : ℕ) :
    m ∈ faceVector r v ↔ ∃ d : G.Dart, d.fst = v ∧ faceSize r d = m := by
  classical
  simp [faceVector, Multiset.mem_map, Multiset.mem_sort]

end OMA.Ghidelli

namespace OMA.Ghidelli
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
def Diamond (l : List ℕ) := l = [5,6,7] ∨ l = [3,3,5,7]

private abbrev Word := List ℕ

private abbrev Transitions := List (Word × Word)

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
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

namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
def Marked (d : G.Dart) : Prop :=
  faceSize r d = 3 ∧ faceSize r d.symm = 3 ∧
    ∀ e ∈ boundaryDarts r d, Diamond (faceVector r e.fst)

def throughVertex (d : G.Dart) : G.Dart :=
  let p := faceSuccessor r
  p (r (r (p (p d))))

private def pentagonSide (d : G.Dart) : Prop :=
  faceSize r ((faceSuccessor r) d).symm = 5

private theorem tri_lap (d : G.Dart) (hd : faceSize r d = 3) :
    let p := faceSuccessor r
    p (p (p d)) = d := by
  classical
  have lap := (Nonagon.orbit_cycle (faceSuccessor r) d _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,hd] at lap
  exact lap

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

private theorem across_size (d : G.Dart) : faceSize r (r d) = faceSize r d.symm := by
  have eq := (faceSize_eq_of_sameCycle r (a := d.symm) Equiv.Perm.SameCycle.rfl.apply_right).symm
  simpa only [show faceSuccessor r d.symm = r d from congrArg r d.symm_symm] using eq

private theorem edge_side (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (d : G.Dart) (h : Marked r d) (h' : Marked r d.symm) :
    pentagonSide r d.symm ↔ pentagonSide r d := by
  classical
  let p := faceSuccessor r
  have lap := tri_lap r d h.1
  change p (p (p d)) = d at lap
  have prev : (p (p d)).symm = r.symm d := r.eq_symm_apply.mpr lap
  have inc := (mem_faceVector_iff r d.fst 3).mpr ⟨d,rfl,h.1⟩
  have vec : faceVector r d.fst = [3,3,5,7] :=
    (h.2.2 d ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)).resolve_left
      (fun h => by simp [h] at inc)
  let S := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have cy := Nonagon.orbit_cycle r d S (fun e => by simp [S,hr,eq_comm])
  have per := cy.pow_card_apply (by simp [S] : d ∈ S)
  have len := (faceVector_spec r d.fst hf).2.2.1
  rw [vec] at len
  change 4 = Nat.card (G.neighborSet d.fst) at len
  have size : S.card = 4 := by
    simpa only [S,G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,
      ←Nat.card_eq_fintype_card] using len.symm
  rw [size] at per
  have prev2 : r.symm (r.symm d) = r (r d) := by
    apply r.injective
    rw [r.apply_symm_apply]
    exact (r.eq_symm_apply.mpr per).symm
  have corner := (Nonagon.corner r hr hd (r.symm d)).1
  have rot := ((hr _ _).mp (Equiv.Perm.SameCycle.rfl.symm_apply_right (f := r) (x := d))).symm
  rw [prev2,rot,vec] at corner
  have os := sides_order r hr hd d h
  have os' := sides_order r hr hd d.symm h'
  change (_ ∧ _) ∨ (_ ∧ _) at os os'
  change faceSize r (p d.symm).symm = 5 ↔ faceSize r (p d).symm = 5
  have newSide : faceSize r (p d.symm).symm = faceSize r (r (r d)) := by
    rw [←across_size,show p d.symm = r d from congrArg r d.symm_symm]
  rcases os with ⟨a,b⟩|⟨a,b⟩ <;> rcases os' with ⟨c,_⟩|⟨c,_⟩
  all_goals change faceSize r (p d).symm = _ at a
  all_goals change faceSize r (p (p d)).symm = _ at b
  all_goals change faceSize r (p d.symm).symm = _ at c
  all_goals rw [prev] at b
  all_goals rw [←newSide,b,c] at corner
  all_goals simp_all

private theorem vertex_side (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart)
    (h : Marked r d) (h' : Marked r (throughVertex r d)) :
    pentagonSide r (throughVertex r d) ↔ ¬ pentagonSide r d := by
  let p := faceSuccessor r
  let tip := p (p d)
  let opposite := r (r tip)
  have sz := faceSize_eq_of_sameCycle r (a := opposite) Equiv.Perm.SameCycle.rfl.apply_right
  have tri : faceSize r opposite = 3 := sz.trans h'.1
  have lap := tri_lap r opposite tri
  have back : (p (p opposite)).symm = r.symm opposite := r.eq_symm_apply.mpr lap
  have eq : faceSize r (p (throughVertex r d)).symm = faceSize r tip.symm := by
    change faceSize r (p (p opposite)).symm = _
    rw [back,show r.symm opposite = r tip from r.symm_apply_apply _,across_size]
  change faceSize r (p (throughVertex r d)).symm = 5 ↔ faceSize r (p d).symm ≠ 5
  rw [eq]
  rcases sides_order r hr hd d h with ⟨a,b⟩|⟨a,b⟩
  all_goals change faceSize r (p d).symm = _ at a
  all_goals change faceSize r tip.symm = _ at b
  all_goals simp [a,b]

theorem four_dvd_chain_length (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (chain : ℕ → G.Dart) (k : ℕ)
    (marked : ∀ i ≤ k, Marked r (chain i))
    (paired : ∀ i < k, Marked r (chain i).symm)
    (step : ∀ i < k, chain (i+1) = throughVertex r (chain i).symm)
    (closed : chain k = chain 0) : 4 ∣ 2*k := by
  classical
  have flip (i : ℕ) (hi : i < k) : pentagonSide r (chain (i+1)) ↔ ¬pentagonSide r (chain i) := by
    have h := marked (i+1) (by omega)
    rw [step i hi] at h ⊢
    rw [vertex_side r hr hd _ (paired _ hi) h,edge_side r hr hf hd _ (marked i hi.le) (paired _ hi)]
  have parity (i : ℕ) (hi : i ≤ k) :
      (pentagonSide r (chain i) ↔ pentagonSide r (chain 0)) ↔ i % 2 = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      rw [flip i (by omega)]
      by_cases h0 : pentagonSide r (chain 0) <;> by_cases h1 : pentagonSide r (chain i) <;>
        simp_all <;> omega
  have h := (parity k le_rfl).mp (by rw [closed])
  omega

theorem four_dvd_closed_card (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (S : Finset G.Dart) (marked : ∀ d ∈ S, Marked r d)
    (edgeClosed : ∀ d ∈ S, d.symm ∈ S) (vertexClosed : ∀ d ∈ S, throughVertex r d ∈ S) :
    4 ∣ S.card := by
  classical
  let P := S.filter (pentagonSide r)
  let M := S.filter (fun d => ¬pentagonSide r d)
  have flip (d : G.Dart) (dm : d ∈ S) := vertex_side r hr hd d (marked _ dm) (marked _ (vertexClosed _ dm))
  have inj : Function.Injective (throughVertex r) := fun _ _ h =>
    (faceSuccessor r).injective ((faceSuccessor r).injective (r.injective (r.injective ((faceSuccessor r).injective h))))
  have pm : P.image (throughVertex r) ⊆ M := by
    intro e h
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sm,hp⟩ := Finset.mem_filter.mp dm
    exact Finset.mem_filter.mpr ⟨vertexClosed _ sm,fun h => (flip _ sm).mp h hp⟩
  have mp : M.image (throughVertex r) ⊆ P := by
    intro e h
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sm,hm⟩ := Finset.mem_filter.mp dm
    exact Finset.mem_filter.mpr ⟨vertexClosed _ sm,(flip _ sm).mpr hm⟩
  have h1 := Finset.card_le_card pm
  have h2 := Finset.card_le_card mp
  rw [Finset.card_image_of_injective _ inj] at h1 h2
  have sum : P.card + M.card = S.card := Finset.card_filter_add_card_filter_not ..
  have pair {d : G.Dart} (dm : d ∈ P) : d.symm ∈ P := by
    obtain ⟨sm,hp⟩ := Finset.mem_filter.mp dm
    exact Finset.mem_filter.mpr ⟨edgeClosed _ sm,
      (edge_side r hr hf hd d (marked _ sm) (marked _ (edgeClosed _ sm))).mpr hp⟩
  let edge := fun d : G.Dart => d.edge
  have fiber (w) (wm : w ∈ P.image edge) : (P.filter fun d => edge d = w).card = 2 := by
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp wm
    have eq : (P.filter fun e => edge e = edge d) = {d.symm,d} := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,edge,G.dart_edge_eq_iff]
      constructor
      · exact fun h => h.2.symm
      · rintro (rfl|rfl)
        · exact ⟨pair dm,Or.inr rfl⟩
        · exact ⟨dm,Or.inl rfl⟩
    rw [eq]; simp [d.symm_ne]
  have even := Finset.card_eq_sum_card_image edge P
  rw [Finset.sum_congr rfl fiber,Finset.sum_const,smul_eq_mul] at even
  exact ⟨(P.image edge).card,by omega⟩

end OMA.Ghidelli.Heart

namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
open Classical in
theorem chain_counts (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (S : Finset G.Dart) (marked : ∀ d ∈ S, Marked r d)
    (edgeClosed : ∀ d ∈ S, d.symm ∈ S) (vertexClosed : ∀ d ∈ S, throughVertex r d ∈ S) :
    let p := faceSuccessor r
    let T := (S ∪ S.image p) ∪ S.image (fun d => p (p d))
    2 * (T.image fun d => d.fst).card = 3*S.card ∧
      2 * (T.image fun d => d.edge).card = 5*S.card := by
  classical
  intro p T
  let B := S.image p
  let C := S.image (fun d => p (p d))
  have main {d : G.Dart} (h : d ∈ S) : faceSize r d.symm = 3 := (marked _ h).2.1
  have sides {d : G.Dart} (h : d ∈ S) := sides_order r hr hd d (marked _ h)
  have other {d : G.Dart} (h : d ∈ S) : faceSize r (p d).symm ≠ 3 ∧ faceSize r (p (p d)).symm ≠ 3 := by
    rcases sides h with ⟨x,y⟩|⟨x,y⟩
    all_goals change faceSize r (p d).symm = _ at x
    all_goals change faceSize r (p (p d)).symm = _ at y
    all_goals omega
  have ab : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    rintro d hm h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    exact (other he).1 (main hm)
  have ac : Disjoint S C := by
    apply Finset.disjoint_left.mpr
    rintro d hm h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    exact (other he).2 (main hm)
  have bc : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    rintro d b c
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp b
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp c
    exact (other hy).1 ((p.injective eq).symm ▸ main hx)
  have tc : T.card = 3*S.card := by
    change ((S ∪ B) ∪ C).card = _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),Finset.card_union_of_disjoint ab]
    have b : B.card = S.card := Finset.card_image_of_injective _ p.injective
    have c : C.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => p.injective (p.injective h))
    omega
  have split {d : G.Dart} (h : d ∈ T) : d ∈ S ∨ d ∈ B ∨ d ∈ C := by
    simpa only [T,Finset.mem_union,B,C,or_assoc] using h
  have ts : S ⊆ T := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have tb : B ⊆ T := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have tcc : C ⊆ T := fun _ h => Finset.mem_union_right _ h
  have sz (d : G.Dart) : faceSize r (p d) = faceSize r d :=
    (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm
  have rot (d : G.Dart) : (r d).fst = d.fst :=
    ((hr _ _).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have tri {d : G.Dart} (h : d ∈ T) : faceSize r d = 3 := by
    rcases split h with h|h|h
    · exact (marked _ h).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (sz _).trans (marked _ he).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (sz _).trans ((sz _).trans (marked _ he).1)
  have row {d : G.Dart} (h : d ∈ T) : faceVector r d.fst = [3,3,5,7] := by
    have diamond : Diamond (faceVector r d.fst) := by
      rcases split h with h|h|h
      · exact (marked _ h).2.2 d ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        exact (marked _ he).2.2 _ ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl.apply_right)
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        exact (marked _ he).2.2 _ ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl.apply_right.apply_right)
    have inc := (mem_faceVector_iff r d.fst 3).mpr ⟨d,rfl,tri h⟩
    exact diamond.resolve_left (fun v => by simp [v] at inc)
  have partner {d : G.Dart} (h : d ∈ T) : ∃ e ∈ T, e.fst = d.fst ∧ e ≠ d := by
    rcases split h with hm|hm|hm
    · have pair := edgeClosed d hm
      have pb : p d.symm ∈ B := Finset.mem_image_of_mem _ pair
      exact ⟨_,tb pb,(rot d.symm.symm).trans (congrArg (fun z : G.Dart => z.fst) d.symm_symm),
        fun eq => Finset.disjoint_left.mp ab hm (eq ▸ pb)⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
      have pair := edgeClosed e he
      exact ⟨_,ts pair,(rot e.symm).symm,
        fun eq => Finset.disjoint_left.mp ab (eq ▸ pair) (Finset.mem_image_of_mem _ he)⟩
    · obtain ⟨a,am,rfl⟩ := Finset.mem_image.mp hm
      let d := p (p a)
      let y := r (r d)
      have v := vertexClosed a am
      have ty : faceSize r y = 3 := (sz y).symm.trans (marked _ v).1
      have lap := (Nonagon.orbit_cycle p y _ (fun _ => mem_boundaryDarts r)).pow_card_apply
        ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
      rw [card_boundaryDarts,ty] at lap
      have eq : p (p (throughVertex r a)) = y := lap
      have ym : y ∈ C := eq ▸ (Finset.mem_image_of_mem (fun d => p (p d)) v)
      refine ⟨y,tcc ym,(rot _).trans (rot _),?_⟩
      let F := Finset.univ.filter fun x : G.Dart => x.fst = d.fst
      have cy := Nonagon.orbit_cycle r d F (fun e => by simp [F,hr,eq_comm])
      have count := (faceVector_spec r d.fst hf).2.2.1
      rw [row h] at count
      change 4 = Nat.card (G.neighborSet d.fst) at count
      have fc : F.card = 4 := by
        simpa only [F,G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] using count.symm
      intro fixed
      have dvd := (cy.pow_apply_eq (by simp [F] : d ∈ F) (n := 2)).mp fixed
      rw [fc] at dvd
      omega
  have fiber (v : Fin n) (vm : v ∈ T.image fun d => d.fst) :
      (T.filter fun d => d.fst = v).card = 2 := by
    obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp vm
    let F := (Finset.univ.filter fun x : G.Dart => x.fst = d.fst).filter fun x => 3 = faceSize r x
    have card : F.card = 2 := by
      have eq : (faceVector r d.fst).count 3 = F.card := by
        rw [←Multiset.coe_count,faceVector,Multiset.sort_eq,Multiset.count_map]; rfl
      rw [←eq,row dm]; decide
    have le : T.filter (fun e => e.fst = d.fst) ⊆ F := by
      intro e h
      obtain ⟨em,eq⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨by simp [eq],(tri em).symm⟩
    obtain ⟨e,em,eq,ne⟩ := partner dm
    exact le_antisymm ((Finset.card_le_card le).trans_eq card)
      (Finset.one_lt_card.mpr ⟨e,Finset.mem_filter.mpr ⟨em,eq⟩,d,Finset.mem_filter.mpr ⟨dm,rfl⟩,ne⟩)
  constructor
  · have eq := Finset.card_eq_sum_card_image (fun d : G.Dart => d.fst) T
    have rep := Finset.sum_congr (s₁ := T.image fun d => d.fst) rfl fiber
    rw [rep,Finset.sum_const,smul_eq_mul] at eq
    omega
  · let X := T \ S
    have xc : X.card + S.card = T.card := Finset.card_sdiff_add_card_eq_card ts
    have outside {f : G.Dart} (fm : f ∈ X) : f.symm ∉ T := by
      intro m
      obtain ⟨inT,out⟩ := Finset.mem_sdiff.mp fm
      rcases split inT with hh|hh|hh
      · exact out hh
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hh
        exact (other he).1 (tri m)
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hh
        exact (other he).2 (tri m)
    let edge := fun d : G.Dart => d.edge
    have inj : Set.InjOn edge X := by
      intro d dm e em h
      exact (G.dart_edge_eq_iff d e).mp h |>.resolve_right (fun eq => outside em (eq ▸ (Finset.mem_sdiff.mp dm).1))
    have separ : Disjoint (S.image edge) (X.image edge) := by
      apply Finset.disjoint_left.mpr
      intro w hm hm'
      obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨e,em,eq⟩ := Finset.mem_image.mp hm'
      rcases (G.dart_edge_eq_iff e d).mp eq with h|h
      · exact (Finset.mem_sdiff.mp em).2 (h ▸ dm)
      · exact (Finset.mem_sdiff.mp em).2 (h ▸ edgeClosed _ dm)
    have pair (w) (hw : w ∈ S.image edge) : (S.filter fun e => edge e = w).card = 2 := by
      obtain ⟨d,dm,rfl⟩ := Finset.mem_image.mp hw
      have eq : (S.filter fun e => edge e = edge d) = {d.symm,d} := by
        ext e
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,edge,G.dart_edge_eq_iff]
        constructor
        · exact fun h => h.2.symm
        · rintro (rfl|rfl)
          · exact ⟨edgeClosed _ dm,Or.inr rfl⟩
          · exact ⟨dm,Or.inl rfl⟩
      rw [eq]; simp [d.symm_ne]
    have twice := Finset.card_eq_sum_card_image edge S
    rw [Finset.sum_congr rfl pair,Finset.sum_const] at twice
    have union : S ∪ X = T := Finset.union_sdiff_of_subset ts
    have total : (T.image edge).card = (S.image edge).card + X.card := by
      calc
        _ = ((S ∪ X).image edge).card := congrArg _ (congrArg (Finset.image edge) union.symm)
        _ = _ := by rw [Finset.image_union,Finset.card_union_of_disjoint separ,Finset.card_image_of_injOn inj]
    change 2*(T.image edge).card = 5*S.card
    simp only [smul_eq_mul] at twice
    omega

open Classical in
theorem closed_chain_size (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (S : Finset G.Dart) (nonempty : S.Nonempty) (marked : ∀ d ∈ S, Marked r d)
    (edgeClosed : ∀ d ∈ S, d.symm ∈ S) (vertexClosed : ∀ d ∈ S, throughVertex r d ∈ S) :
    let p := faceSuccessor r
    let T := (S ∪ S.image p) ∪ S.image (fun d => p (p d))
    ∃ m : ℕ, 0 < m ∧ S.card = 4*m ∧
      (T.image fun d => d.fst).card = 6*m ∧ (T.image fun d => d.edge).card = 10*m := by
  classical
  intro p T
  obtain ⟨m,hm⟩ := four_dvd_closed_card r hr hf hd S marked edgeClosed vertexClosed
  obtain ⟨v,e⟩ := chain_counts r hr hf hd S marked edgeClosed vertexClosed
  change 2*(T.image fun d => d.fst).card = 3*S.card at v
  change 2*(T.image fun d => d.edge).card = 5*S.card at e
  have pos := nonempty.card_pos
  exact ⟨m,by omega,hm,by omega,by omega⟩

open Classical in
theorem doubled_vertex_bound {G : SimpleGraph (Fin 209)} (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d, 3 ≤ faceSize r d) (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (S : Finset G.Dart) (nonempty : S.Nonempty) (marked : ∀ d ∈ S, Marked r d)
    (edgeClosed : ∀ d ∈ S, d.symm ∈ S) (vertexClosed : ∀ d ∈ S, throughVertex r d ∈ S) :
    let p := faceSuccessor r
    let T := (S ∪ S.image p) ∪ S.image (fun d => p (p d))
    let C := T.image fun d => d.fst
    ∀ L R : Finset (Fin 209), Disjoint L R → L ∪ R = Cᶜ →
      210 ≤ C.card + 2 * max L.card R.card := by
  classical
  intro p T C L R dis cover
  obtain ⟨m,_,_,verts,_⟩ := closed_chain_size r hr hf hd S nonempty marked edgeClosed vertexClosed
  change C.card = 6*m at verts
  have total := Finset.card_compl_add_card C
  rw [←cover,Finset.card_union_of_disjoint dis,Fintype.card_fin] at total
  omega

end OMA.Ghidelli.Heart

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
noncomputable section
namespace OMA.Ghidelli.Surgery
open scoped Matrix
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
abbrev Face := Quot (faceSuccessor r).SameCycle

def face (x : G.Dart) : Face r := Quot.mk _ x

instance : Finite (Face r) := by classical exact Finite.of_surjective (face r) Quot.mk_surjective

private theorem has_dart (e : G.edgeSet) : ∃ x : G.Dart, x.edge = e.val := by
  obtain ⟨⟨v,w⟩,h⟩ := e
  exact ⟨⟨(v,w),h⟩,rfl⟩

noncomputable def orient (e : G.edgeSet) : G.Dart := (has_dart e).choose

theorem orient_edge (e : G.edgeSet) : (orient e).edge = e.val := (has_dart e).choose_spec

abbrev start (e : G.edgeSet) := (orient e).fst

abbrev finish (e : G.edgeSet) := (orient e).snd

abbrev leftFace (e : G.edgeSet) := face r (orient e)

abbrev rightFace (e : G.edgeSet) := face r (orient e).symm

private theorem eq_across {X : Type} (f : G.Dart → X)
    (h : ∀ e : G.edgeSet, f (orient e) = f (orient e).symm) (x : G.Dart) :
    f x = f x.symm := by
  let e : G.edgeSet := ⟨x.edge,x.edge_mem⟩
  rcases (G.dart_edge_eq_iff x (orient e)).mp (orient_edge e).symm with h'|h'
  · rw [h']; exact h e
  · rw [h',SimpleGraph.Dart.symm_symm]; exact (h e).symm

private theorem same_on_vertices {X : Type} (conn : G.Connected) (f : Fin n → X)
    (adj : ∀ x : G.Dart, f x.fst = f x.snd) (v w : Fin n) : f v = f w := by
  have path := (G.reachable_iff_reflTransGen _ _).mp (conn.preconnected v w)
  induction path with
  | refl => rfl
  | @tail u w _ h ih => exact ih.trans (adj ⟨(u,w),h⟩)

theorem primal_conn (conn : G.Connected) :
    Subsingleton (Regions (start (G := G)) finish) := by
  let q := region (start (G := G)) finish
  have adj := eq_across (fun x : G.Dart => q x.fst) (region_edge _ _)
  constructor
  rintro ⟨v⟩ ⟨w⟩
  exact same_on_vertices conn q adj v w

private theorem face_step (x : G.Dart) : face r ((faceSuccessor r) x) = face r x :=
  (Quot.sound Equiv.Perm.SameCycle.rfl.apply_right).symm

private theorem dual_conn (conn : G.Connected) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (darts : ∀ v, ∃ x : G.Dart, x.fst = v) :
    Subsingleton (Regions (leftFace r) (rightFace r)) := by
  classical
  let q := region (leftFace r) (rightFace r)
  let f := q ∘ face r
  have sym := eq_across f (region_edge (leftFace r) (rightFace r))
  have rot (x : G.Dart) : f (r x) = f x := by
    calc
      _ = f ((faceSuccessor r) x.symm) := by rw [show faceSuccessor r x.symm = r x from congrArg r x.symm_symm]
      _ = f x.symm := congrArg q (face_step r _)
      _ = _ := (sym x).symm
  have fiber {x y : G.Dart} (eq : x.fst = y.fst) : f x = f y := by
    obtain ⟨k,rfl⟩ := ((hr _ _).mpr eq).exists_nat_pow_eq
    clear eq
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,rot]; exact ih
  let g (v : Fin n) := f (darts v).choose
  have lift (x : G.Dart) : g x.fst = f x := fiber (darts _).choose_spec
  have adj (x : G.Dart) : g x.fst = g x.snd :=
    (lift x).trans ((sym x).trans (lift x.symm).symm)
  constructor
  rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩
  exact (lift x).symm.trans ((same_on_vertices conn g adj _ _).trans (lift y))

private theorem boundary_zero [Fintype (Face r)] [Fintype G.edgeSet]
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) :
    (incidence (start (G := G)) finish)ᵀ * incidence (leftFace r) (rightFace r) = 0 := by
  classical
  ext v j
  let X (x : G.Dart) : ℚ := if x.fst = v then 1 else 0
  let Y (x : G.Dart) : ℚ := if face r x = j then 1 else 0
  let H (x : G.Dart) := X x * (Y x - Y x.symm)
  have sumPair (e : G.edgeSet) :
      ∑ x ∈ Finset.univ.filter (fun x : G.Dart => (⟨x.edge,x.edge_mem⟩ : G.edgeSet) = e), H x =
      incidence start finish e v * incidence (leftFace r) (rightFace r) e j := by
    have same (x : G.Dart) : (⟨x.edge,x.edge_mem⟩ : G.edgeSet) = e ↔ x.edge = (orient e).edge := by
      rw [orient_edge,Subtype.ext_iff]
    simp_rw [same]
    rw [(orient e).edge_fiber,Finset.sum_pair (orient e).symm_ne.symm]
    simp only [incidence,H,X,Y,start,finish,leftFace,rightFace,show (orient e).symm.fst = (orient e).snd from rfl,
      SimpleGraph.Dart.symm_symm]
    by_cases u : (orient e).fst = v <;> by_cases w : (orient e).snd = v <;>
      simp [u,w]
  have total : ∑ x : G.Dart, H x = 0 := by
    have rot (x : G.Dart) : X (r x) = X x := by
      simp only [X, ((hr x (r x)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm]
    have faces (x : G.Dart) : Y (r x) = Y x.symm := by
      unfold Y
      rw [←face_step r x.symm,show faceSuccessor r x.symm = r x from congrArg r x.symm_symm]
    have eq := Equiv.sum_comp r (fun x => X x * Y x)
    simp only [rot,faces] at eq
    simpa only [H,mul_sub,Finset.sum_sub_distrib, sub_eq_zero] using eq.symm
  change ∑ e : G.edgeSet, incidence start finish e v * incidence (leftFace r) (rightFace r) e j = 0
  simp_rw [←sumPair]
  rwa [Finset.sum_fiberwise]

abbrev FaceRegions (S : Finset G.edgeSet) := Outside (leftFace r) (rightFace r) S

abbrev VertexRegions (S : Finset G.edgeSet) := Inside (start (G := G)) finish S

theorem spherical_region_count (conn : G.Connected)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (he : n + Nat.card (Face r) = Nat.card G.edgeSet + 2) (S : Finset G.edgeSet) :
    n + Nat.card (FaceRegions r S) = S.card + Nat.card (VertexRegions S) + 1 := by
  classical
  have darts (v : Fin n) : ∃ x : G.Dart, x.fst = v := by
    have hn : 0 < Nat.card (G.neighborSet v) := by have := hd v; omega
    obtain ⟨w⟩ := Nat.card_pos_iff.mp hn |>.1
    exact ⟨G.dartOfNeighborSet v w,rfl⟩
  have : Nonempty (Fin n) := conn.nonempty
  have : Nonempty (Face r) := ⟨face r (darts (Classical.arbitrary _)).choose⟩
  let _ : Fintype (Face r) := Fintype.ofFinite _
  have euler : Fintype.card (Fin n) + Fintype.card (Face r) = Fintype.card G.edgeSet + 2 := by
    simpa only [←Nat.card_eq_fintype_card,Nat.card_fin] using he
  simpa only [Fintype.card_fin] using region_count start finish (leftFace r) (rightFace r)
    (primal_conn conn) (dual_conn r conn hr darts) (boundary_zero r hr) euler S

end OMA.Ghidelli.Surgery

namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Surgery
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
def ChainMove (a b : G.Dart) : Prop := b = a.symm ∨ b = throughVertex r a

open Classical in
def chainMarks (x : G.Dart) : Finset G.Dart :=
  Finset.univ.filter (Relation.ReflTransGen (ChainMove r) x)

open Classical in
def chainDarts (S : Finset G.Dart) : Finset G.Dart :=
  let p := faceSuccessor r
  (S ∪ S.image p) ∪ S.image (fun x => p (p x))

def asEdge (x : G.Dart) : G.edgeSet := ⟨x.edge,x.edge_mem⟩

open Classical in
def barrier (S : Finset G.Dart) := (chainDarts r S).image asEdge

def regionOf (S : Finset G.Dart) : Face r → FaceRegions r (barrier r S) :=
  region _ _

open Classical in
def exterior (S : Finset G.Dart) :=
  {q : FaceRegions r (barrier r S) // q ∉ S.image (regionOf r S ∘ face r)}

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

private theorem tri_lap' (x : G.Dart) (h : faceSize r x = 3) :
    let p := faceSuccessor r
    p (p (p x)) = x := by
  classical
  have c := (Nonagon.orbit_cycle (faceSuccessor r) x _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,h] at c
  exact c

theorem in_chain (S : Finset G.Dart) (x : G.Dart) (hx : x ∈ S) :
    x ∈ chainDarts r S ∧ faceSuccessor r x ∈ chainDarts r S ∧
    faceSuccessor r (faceSuccessor r x) ∈ chainDarts r S := by
  classical
  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx),
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun d => faceSuccessor r (faceSuccessor r d)) hx)⟩

theorem split_chain {S : Finset G.Dart} {x : G.Dart} (h : x ∈ chainDarts r S) :
    ∃ d ∈ S, x = d ∨ x = faceSuccessor r d ∨ x = faceSuccessor r (faceSuccessor r d) := by
  classical
  rcases Finset.mem_union.mp h with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact ⟨x,h,Or.inl rfl⟩
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      exact ⟨d,hd,Or.inr (Or.inl rfl)⟩
  · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    exact ⟨d,hd,Or.inr (Or.inr rfl)⟩

open Classical in
theorem faces_blocked (S : Finset G.Dart) (hm : ∀ d ∈ S, Marked r d) (e : G.edgeSet)
    (h : e ∉ barrier r S) : leftFace r e ∉ S.image (face r) ∧ rightFace r e ∉ S.image (face r) := by
  classical
  let T := S.image (face r)
  have blocked (x : G.Dart) (h : face r x ∈ T) : asEdge x ∈ barrier r S := by
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    apply Finset.mem_image_of_mem
    rcases face_cases r a x (hm _ ha).1 eq with v|v|v <;> rw [v]
    · exact (in_chain r S a ha).1
    · exact (in_chain r S a ha).2.1
    · exact (in_chain r S a ha).2.2
  have eq : asEdge (orient e) = e := Subtype.ext (orient_edge e)
  have eq' : asEdge (orient e).symm = e := Subtype.ext ((orient e).edge_symm.trans (orient_edge e))
  exact ⟨fun m => h (eq ▸ blocked _ m),fun m => h (eq' ▸ blocked _ m)⟩

private theorem distinct_regions (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (S : Finset G.Dart)
    (hm : ∀ d ∈ S, Marked r d) :
    Set.InjOn (regionOf r S ∘ face r) S := by
  classical
  have inj := isolated_injective (leftFace r) (rightFace r) (barrier r S) (S.image (face r)) (faces_blocked r S hm)
  intro a ha b hb eq
  have same := inj (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) eq
  have sides := sides_order r hr hd a (hm _ ha)
  have close := (hm _ hb).2.1
  rcases face_cases r a b (hm _ ha).1 same with v|v|v
  · exact v.symm
  all_goals rw [v] at close
  all_goals change (_ ∧ _) ∨ (_ ∧ _) at sides
  all_goals omega

theorem connected_barrier (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (x : G.Dart) (hm : ∀ d ∈ chainMarks r x, Marked r d) :
    let S := chainMarks r x
    let W := (chainDarts r S).image fun d => d.fst
    let a := fun e : barrier r S => start e.val
    let b := fun e : barrier r S => finish e.val
    x.fst ∈ W ∧ (∀ e, a e ∈ W ∧ b e ∈ W) ∧ (∀ v ∈ W, region a b v = region a b x.fst) := by
  classical
  intro S W
  let p := faceSuccessor r
  let T := chainDarts r S
  let B := barrier r S
  let a (e : B) := start e.val
  let b (e : B) := finish e.val
  let q := region a b
  have init : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
  have all3 (d : G.Dart) (h : d ∈ S) := in_chain r S d h
  have rot (d : G.Dart) : (r d).fst = d.fst :=
    ((hr d (r d)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
  have next (d : G.Dart) : (p d).fst = d.snd := rot d.symm
  have cycle (z : G.Dart) (hz : z ∈ T) : p z ∈ T := by
    obtain ⟨d,hd,v|v|v⟩ := split_chain r hz
    · exact v ▸ (all3 d hd).2.1
    · exact v ▸ (all3 d hd).2.2
    · rw [v]; rw [show p (faceSuccessor r (faceSuccessor r d)) = d from tri_lap' r d (hm _ hd).1]
      exact (all3 d hd).1
  have ends (z : G.Dart) (hz : z ∈ T) : z.fst ∈ W ∧ z.snd ∈ W :=
    ⟨Finset.mem_image_of_mem _ hz,next z ▸ Finset.mem_image_of_mem _ (cycle z hz)⟩
  have ep (z : G.Dart) (h : z ∈ T) : q z.fst = q z.snd := by
    let e := asEdge z
    have he : e ∈ B := Finset.mem_image_of_mem _ h
    have rel := region_edge a b ⟨e,he⟩
    rcases (G.dart_edge_eq_iff z (orient e)).mp (orient_edge e).symm with hh|hh
    · exact hh ▸ rel
    · exact hh ▸ rel.symm
  have step (z : G.Dart) (hz : z ∈ T) : q z.fst = q (p z).fst := next z ▸ ep z hz
  have joined (d : G.Dart) (h : Relation.ReflTransGen (ChainMove r) x d) : q d.fst = q x.fst := by
    induction h with
    | refl => rfl
    | @tail u v path mv ih =>
      have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,path⟩
      have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,path.tail mv⟩
      rcases mv with eq|eq
      · exact eq ▸ (ep u (all3 _ hu).1).symm.trans ih
      · let tip := p (p u)
        let opp := r (r tip)
        have vopp : v = p opp := eq
        have sz : faceSize r opp = 3 :=
          (faceSize_eq_of_sameCycle r (a := opp) Equiv.Perm.SameCycle.rfl.apply_right).trans (vopp ▸ (hm _ hv).1)
        have back : p (p v) = opp := by rw [vopp]; exact tri_lap' r opp sz
        calc
          q v.fst = q (p (p v)).fst := (step v (all3 _ hv).1).trans (step _ (all3 _ hv).2.1)
          _ = q tip.fst := by rw [back]; exact congrArg q ((rot _).trans (rot _))
          _ = q u.fst := ((step u (all3 _ hu).1).trans (step _ (all3 _ hu).2.1)).symm
          _ = _ := ih
  refine ⟨(ends x (all3 _ init).1).1,?_,?_⟩
  · rintro ⟨e,he⟩
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp he
    have heq : (orient e).edge = z.edge := (orient_edge e).trans (congrArg Subtype.val eq).symm
    rcases (G.dart_edge_eq_iff _ _).mp heq with h|h
    · simpa [a,b,start,finish,h] using ends z hz
    · change a ⟨e,he⟩ ∈ W ∧ b ⟨e,he⟩ ∈ W
      rw [show a ⟨e,he⟩ = z.snd from congrArg (fun z : G.Dart => z.fst) h,
          show b ⟨e,he⟩ = z.fst from congrArg (fun z : G.Dart => z.snd) h]
      exact (ends z hz).symm
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨d,hd,e|e|e⟩ := split_chain r hz
    all_goals have hh := joined _ (Finset.mem_filter.mp hd).2
    · exact e ▸ hh
    · exact e ▸ (step _ (all3 _ hd).1).symm.trans hh
    · exact e ▸ ((step d (all3 _ hd).1).trans (step _ (all3 _ hd).2.1)).symm.trans hh

theorem two_exterior_regions (conn : G.Connected) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hf : ∀ d, 3 ≤ faceSize r d)
    (he : n + Nat.card (Face r) = Nat.card G.edgeSet + 2)
    (x : G.Dart) (hm : ∀ d ∈ chainMarks r x, Marked r d) :
    Nat.card (exterior r (chainMarks r x)) = 2 := by
  classical
  let S := chainMarks r x
  have init : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
  have extend (d : G.Dart) (h : d ∈ S) {e} (m : ChainMove r d e) : e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.tail m⟩
  obtain ⟨m,_,sc,vc,ec⟩ := closed_chain_size r hr hf hd S ⟨x,init⟩ hm
    (fun d h => extend d h (Or.inl rfl)) (fun d h => extend d h (Or.inr rfl))
  let T := chainDarts r S
  change (T.image fun d => d.fst).card = 6*m at vc
  change (T.image fun d => d.edge).card = 10*m at ec
  have bc : (barrier r S).card = 10*m := by
    have eq := Finset.card_image_of_injective (barrier r S) Subtype.val_injective
    rw [←eq]; unfold barrier; rw [Finset.image_image]; exact ec
  obtain ⟨root,ends,anchor⟩ := connected_barrier r hr x hm
  have comp := barrier_components _ _ _ _ root ends anchor
  rw [Fintype.card_fin] at comp
  change Nat.card (VertexRegions (barrier r S)) + (T.image fun d => d.fst).card = n+1 at comp
  have cnt := spherical_region_count r conn hr hd he (barrier r S)
  let I := S.image (regionOf r S ∘ face r)
  have ic : I.card = S.card := Finset.card_image_of_injOn (distinct_regions r hr hd S hm)
  let _ := Fintype.ofFinite (FaceRegions r (barrier r S))
  have rest : Nat.card (exterior r S) + I.card = Nat.card (FaceRegions r (barrier r S)) := by
    change Nat.card {q // q ∉ I} + I.card = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_coe,Nat.card_eq_fintype_card]
    have := Finset.card_le_univ I
    omega
  change Nat.card (exterior r S) = 2
  omega

end
end OMA.Ghidelli.Heart

namespace OMA.Ghidelli.Heart
open Surgery
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
private theorem face_region_across {S : Finset G.Dart} (x : G.Dart) (h : asEdge x ∉ barrier r S) :
    regionOf r S (face r x) = regionOf r S (face r x.symm) := by
  let e := asEdge x
  let c (i : {i // i ∉ barrier r S}) := leftFace r i.val
  let d (i : {i // i ∉ barrier r S}) := rightFace r i.val
  have eq := region_edge c d ⟨e,h⟩
  rcases (G.dart_edge_eq_iff x (orient e)).mp (orient_edge e).symm with u|u
  · rw [u]; exact eq
  · rw [u,SimpleGraph.Dart.symm_symm]; exact eq.symm

open Classical in
def vertices (S : Finset G.Dart) := (chainDarts r S).image fun d => d.fst

private theorem unblocked {S : Finset G.Dart} (hm : ∀ d ∈ S, Marked r d)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
    (outside : d.fst ∉ vertices r S) : asEdge d ∉ barrier r S := by
  classical
  rintro h
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
  have same := (G.dart_edge_eq_iff z d).mp (congrArg Subtype.val eq)
  apply outside
  rcases same with u|u
  · exact Finset.mem_image.mpr ⟨z,hz,congrArg (fun a : G.Dart => a.fst) u⟩
  · let p := faceSuccessor r
    have nxt (a : G.Dart) : (p a).fst = a.snd := ((hr a.symm (r a.symm)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
    obtain ⟨a,ha,i|i|i⟩ := split_chain r hz
    all_goals have vs := in_chain r S a ha
    · exact Finset.mem_image.mpr ⟨p a,vs.2.1,(nxt a).trans (congrArg (fun z : G.Dart => z.snd) (i.symm.trans u))⟩
    · exact Finset.mem_image.mpr ⟨p (p a),vs.2.2,(nxt (p a)).trans (congrArg (fun z : G.Dart => z.snd) (i.symm.trans u))⟩
    · have lap := (Nonagon.orbit_cycle p a _ (fun _ => mem_boundaryDarts r)).pow_card_apply
          ((mem_boundaryDarts r).2 Equiv.Perm.SameCycle.rfl)
      rw [card_boundaryDarts,(hm a ha).1] at lap
      have loop : p (p (p a)) = a := lap
      exact Finset.mem_image.mpr ⟨a,vs.1,((congrArg (fun z : G.Dart => z.fst) loop).symm.trans
        (nxt (p (p a)))).trans (congrArg (fun z : G.Dart => z.snd) (i.symm.trans u))⟩

open Classical in
private theorem in_exterior {S : Finset G.Dart} (hm : ∀ d ∈ S, Marked r d) (d : G.Dart)
    (outside : d.fst ∉ vertices r S) :
    regionOf r S (face r d) ∉ S.image (regionOf r S ∘ face r) := by
  classical
  rintro h
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
  have same := isolated_face (leftFace r) (rightFace r) (barrier r S) (S.image (face r))
    (faces_blocked r S hm) (Finset.mem_image_of_mem _ ha) eq
  apply outside
  have vs := in_chain r S a ha
  rcases face_cases r a d (hm _ ha).1 same with u|u|u <;> rw [u]
  · exact Finset.mem_image_of_mem _ vs.1
  · exact Finset.mem_image_of_mem _ vs.2.1
  · exact Finset.mem_image_of_mem _ vs.2.2

theorem vertex_region (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (S : Finset G.Dart)
    (hm : ∀ d ∈ S, Marked r d) :
    ∃ side : {v // v ∉ vertices r S} → exterior r S,
      (∀ (v) (d : G.Dart), d.fst = v.val → (side v).val = regionOf r S (face r d)) ∧
      ∀ (v w), G.Adj v.val w.val → side v = side w := by
  classical
  have dart (v : Fin n) : ∃ d : G.Dart, d.fst = v := by
    have pos : 0 < Nat.card (G.neighborSet v) := by have := hd v; omega
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨G.dartOfNeighborSet v w,rfl⟩
  let f (x : G.Dart) := regionOf r S (face r x)
  have rot (x : G.Dart) (h : x.fst ∉ vertices r S) : f (r x) = f x := by
    have eq : face r x.symm = face r (r x) := by
      have step : face r x.symm = face r ((faceSuccessor r) x.symm) := Quot.sound Equiv.Perm.SameCycle.rfl.apply_right
      simpa only [show faceSuccessor r x.symm = r x from congrArg r x.symm_symm] using step
    exact (congrArg (regionOf r S) eq).symm.trans (face_region_across r x (unblocked r hm hr x h)).symm
  have fiber {a b : G.Dart} (u : a.fst = b.fst) (h : a.fst ∉ vertices r S) : f a = f b := by
    obtain ⟨k,rfl⟩ := ((hr _ _).mpr u).exists_nat_pow_eq
    clear u
    induction k with
    | zero => simp
    | succ k ih =>
      have same := (hr _ _).mp (Equiv.Perm.SameCycle.rfl.pow_right (f := r) (x := a) (n := k))
      rw [pow_succ',Equiv.Perm.mul_apply,rot _ (same ▸ h)]; exact ih
  let side (v : {v // v ∉ vertices r S}) : exterior r S :=
    ⟨f (dart v).choose,in_exterior r hm _ (by rw [(dart _).choose_spec]; exact v.property)⟩
  have atCorner (v : {v // v ∉ vertices r S}) (d : G.Dart) (eq : d.fst = v.val) :
      (side v).val = f d :=
    fiber ((dart _).choose_spec.trans eq.symm) (by rw [(dart _).choose_spec]; exact v.property)
  refine ⟨side,atCorner,?_⟩
  intro v w h
  let d : G.Dart := ⟨(v.val,w.val),h⟩
  exact Subtype.ext ((atCorner v d rfl).trans ((face_region_across r d
    (unblocked r hm hr d v.property)).trans (atCorner w d.symm rfl).symm))

end OMA.Ghidelli.Heart

namespace OMA.Ghidelli.Heart
open Surgery
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)
theorem side_euler (conn : G.Connected) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (he : n + Nat.card (Face r) = Nat.card G.edgeSet + 2)
    (x : G.Dart) (hm : ∀ d ∈ chainMarks r x, Marked r d) :
    let S := chainMarks r x
    let W := vertices r S
    ∃ side : {v // v ∉ W} → exterior r S,
      (∀ v (d : G.Dart), d.fst = v.val → (side v).val = regionOf r S (face r d)) ∧
      ∀ j : exterior r S,
        let L := Wᶜ.filter (fun v => ∃ h : v ∉ W, side ⟨v,h⟩ = j)
        L.card + Nat.card {f // regionOf r S f = j.val} =
          (diskEdges (leftFace r) (rightFace r) (barrier r S) j.val).card + 1 := by
  intro S W
  obtain ⟨s,atCorner,_⟩ := vertex_region r hr hd S hm
  refine ⟨s,atCorner,?_⟩
  intro j L
  let B := barrier r S
  let A := diskEdges (leftFace r) (rightFace r) B j.val
  obtain ⟨root,ends,anchor⟩ := connected_barrier r hr x hm
  let _ : Fintype (Face r) := Fintype.ofFinite _
  have reg (D : Finset G.edgeSet) := spherical_region_count r conn hr hd he D
  have dis : Disjoint W L := Finset.disjoint_left.mpr (fun v hv hl =>
    (Finset.mem_compl.mp (Finset.mem_filter.mp hl).1) hv)
  have inDisk (e : G.edgeSet) (he : e ∉ B) :
      e ∈ A ↔ regionOf r S (face r (orient e)) = j.val := by simp [A,diskEdges,he,B,regionOf,Surgery.loc]
  have across (e : G.edgeSet) (he : e ∉ B) :
      regionOf r S (face r (orient e)) = regionOf r S (face r (orient e).symm) :=
    region_edge (fun i : {e // e ∉ B} => leftFace r i) (fun i => rightFace r i) ⟨e,he⟩
  have get {v} (h : v ∈ L) : ∃ hv : v ∉ W, s ⟨v,hv⟩ = j := (Finset.mem_filter.mp h).2
  have includeEnd (d : G.Dart) (h : regionOf r S (face r d) = j.val) : d.fst ∈ W ∪ L := by
    by_cases hw : d.fst ∈ W
    · exact Finset.mem_union_left _ hw
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,hw,Subtype.ext ((atCorner ⟨d.fst,hw⟩ d rfl).trans h)⟩
  apply disk_euler start finish (leftFace r) (rightFace r) (primal_conn conn)
    (fun D => by simpa only [Fintype.card_fin] using reg D) B j.val W L x.fst root dis
    (fun e h => ends ⟨e,h⟩) anchor
  · intro e h
    by_cases hb : e ∈ B
    · exact Finset.mem_union_left _ hb
    apply Finset.mem_union_right
    apply (inDisk _ hb).2
    rcases h with hv|hw
    · obtain ⟨hv,eq⟩ := get hv
      exact (atCorner ⟨start e,hv⟩ (orient e) rfl).symm.trans (congrArg Subtype.val eq)
    · obtain ⟨hw,eq⟩ := get hw
      exact (across _ hb).trans ((atCorner ⟨finish e,hw⟩ (orient e).symm rfl).symm.trans (congrArg Subtype.val eq))
  · intro e h
    have hb : e ∉ B := Finset.mem_compl.mp (Finset.mem_filter.mp h).1
    have selected := (inDisk e hb).1 h
    exact ⟨includeEnd _ selected,includeEnd (orient e).symm ((across e hb).symm.trans selected)⟩

end OMA.Ghidelli.Heart

namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Surgery
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart) (S : Finset G.Dart)
    (j : exterior r S)
abbrev DiskFace := {f : Face r // regionOf r S f = j.val}

abbrev DoubleFace := S ⊕ (Bool × DiskFace r S j)

def sourceFace : DoubleFace r S j → Face r
  | .inl x => face r x
  | .inr (_,f) => f.val

abbrev DoubleDart := (f : DoubleFace r S j) × {d : G.Dart // face r d = sourceFace r S j f}

private theorem stay (d : G.Dart) : face r ((faceSuccessor r) d) = face r d :=
  (Quot.sound Equiv.Perm.SameCycle.rfl.apply_right).symm

private def circuit (f : DoubleFace r S j) : Equiv.Perm {d : G.Dart // face r d = sourceFace r S j f} :=
  (faceSuccessor r).subtypePerm (fun d => by rw [stay])

private def orientedCircuit (f : DoubleFace r S j) : Equiv.Perm {d : G.Dart // face r d = sourceFace r S j f} :=
  if f.elim (fun _ => false) Prod.fst then (circuit r S j f)⁻¹ else circuit r S j f

def doubleSuccessor : Equiv.Perm (DoubleDart r S j) :=
  Equiv.sigmaCongrRight (orientedCircuit r S j)

private theorem cycleInside (f : DoubleFace r S j)
    (a b : {d : G.Dart // face r d = sourceFace r S j f}) :
    (orientedCircuit r S j f).SameCycle a b := by
  have base : (circuit r S j f).SameCycle a b :=
    Equiv.Perm.sameCycle_subtypePerm.mpr
      (Quotient.exact (s := Equiv.Perm.SameCycle.setoid (faceSuccessor r)) (a.property.trans b.property.symm))
  unfold orientedCircuit
  split
  · exact Equiv.Perm.sameCycle_inv.mpr base
  · exact base

private theorem stepPow (f : DoubleFace r S j) (a) (k : ℕ) :
    (doubleSuccessor r S j ^ k) ⟨f,a⟩ = ⟨f,(orientedCircuit r S j f ^ k) a⟩ := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ',Equiv.Perm.mul_apply,ih]; rfl

private instance : Finite (DoubleDart r S j) := by classical unfold DoubleDart DoubleFace; infer_instance

theorem double_cycles (d e : DoubleDart r S j) :
    (doubleSuccessor r S j).SameCycle d e ↔ d.1 = e.1 := by
  classical
  obtain ⟨f,x⟩ := d
  obtain ⟨g,y⟩ := e
  constructor
  · intro h
    obtain ⟨k,eq⟩ := h.exists_nat_pow_eq
    rw [stepPow] at eq
    change f = g
    exact congrArg (fun v : DoubleDart r S j => v.1) eq
  · intro eq
    change f = g at eq
    subst g
    obtain ⟨k,ret⟩ := (cycleInside r S j f x y).exists_nat_pow_eq
    exact ⟨(k : ℤ),by rw [zpow_natCast,stepPow,ret]⟩

theorem double_face_count :
    Nat.card (Quot (doubleSuccessor r S j).SameCycle) = S.card + 2 * Nat.card (DiskFace r S j) := by
  classical
  let faceOf : Quot (doubleSuccessor r S j).SameCycle → DoubleFace r S j :=
    Quot.lift Sigma.fst (fun a b h => (double_cycles r S j a b).1 h)
  have inj : Function.Injective faceOf := by
    rintro ⟨a⟩ ⟨b⟩ eq
    exact Quot.sound ((double_cycles r S j a b).2 eq)
  have onto : Function.Surjective faceOf := by
    intro f
    obtain ⟨d,eq⟩ := Quot.mk_surjective (sourceFace r S j f)
    exact ⟨Quot.mk _ ⟨f,⟨d,eq⟩⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective faceOf ⟨inj,onto⟩)]
  unfold DoubleFace
  simp [Nat.card_sum,Nat.card_prod]

theorem double_face_size (a : DoubleDart r S j) :
    Nat.card {e // (doubleSuccessor r S j).SameCycle a e} = faceSize r a.2.val := by
  let b := a.2.val
  let extract : {e // (doubleSuccessor r S j).SameCycle a e} →
      {z // (faceSuccessor r).SameCycle b z} := fun e =>
    ⟨e.val.2.val,Quotient.exact (s := Equiv.Perm.SameCycle.setoid (faceSuccessor r))
      (a.2.property.trans ((congrArg (sourceFace r S j) ((double_cycles r S j _ _).1 e.property)).trans
        e.val.2.property.symm))⟩
  apply Nat.card_congr (Equiv.ofBijective extract ⟨?_,?_⟩)
  · rintro ⟨⟨f,u⟩,hu⟩ ⟨⟨g,v⟩,hv⟩ eq
    have same : f = g := ((double_cycles r S j _ _).1 hu).symm.trans ((double_cycles r S j _ _).1 hv)
    subst g
    have hv' : u.val = v.val := congrArg (fun z : {z // (faceSuccessor r).SameCycle b z} => z.val) eq
    exact Subtype.ext (congrArg (Sigma.mk f) (Subtype.ext hv'))
  · rintro ⟨z,h⟩
    have val : face r z = sourceFace r S j a.1 := (Quot.sound h).symm.trans a.2.property
    exact ⟨⟨⟨a.1,⟨z,val⟩⟩,(double_cycles r S j _ _).2 rfl⟩,rfl⟩

open Classical in
theorem double_euler (conn : G.Connected) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hf : ∀ d, 3 ≤ faceSize r d)
    (he : n + Nat.card (Face r) = Nat.card G.edgeSet + 2)
    (x : G.Dart) (hm : ∀ d ∈ chainMarks r x, Marked r d) :
    let T := chainMarks r x
    let W := vertices r T
    ∃ side : {v // v ∉ W} → exterior r T,
      (∀ v (d : G.Dart), d.fst = v.val → (side v).val = regionOf r T (face r d)) ∧
      ∀ k : exterior r T,
        let L := (Finset.univ.filter fun v => ∃ h : v ∉ W, side ⟨v,h⟩ = k)
        (W.card + 2*L.card) + Nat.card (Quot (doubleSuccessor r T k).SameCycle) =
          (barrier r T).card + 2*(diskEdges (leftFace r) (rightFace r) (barrier r T) k.val).card + 2 := by
  classical
  intro T W
  obtain ⟨side,corner,counts⟩ := side_euler r conn hr hd he x hm
  refine ⟨side,corner,?_⟩
  intro k L
  have disk := counts k
  let L' := Wᶜ.filter (fun v => ∃ h : v ∉ W, side ⟨v,h⟩ = k)
  have eq : L = L' := by
    ext v
    constructor
    · intro h
      obtain ⟨hw,hs⟩ := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,hw,hs⟩
    · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  change L'.card + Nat.card (DiskFace r T k) = (diskEdges (leftFace r) (rightFace r) (barrier r T) k.val).card + 1 at disk
  have init : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
  have extend (d : G.Dart) (h : d ∈ T) {e} (m : ChainMove r d e) : e ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.tail m⟩
  obtain ⟨m,_,sc,vc,ec⟩ := closed_chain_size r hr hf hd T ⟨x,init⟩ hm
    (fun d h => extend d h (Or.inl rfl)) (fun d h => extend d h (Or.inr rfl))
  change W.card = 6*m at vc
  have bc : (barrier r T).card = 10*m := by
    have h := Finset.card_image_of_injective (barrier r T) Subtype.val_injective
    rw [←h]; unfold barrier; rw [Finset.image_image]; exact ec
  rw [eq,double_face_count,vc,bc,sc]
  omega

end
end OMA.Ghidelli.Heart

namespace OMA.Ghidelli.Surgery
abbrev CopiedCorners {D : Type} (C A : D → Prop) :=
  {d // C d} ⊕ (Bool × {d // A d})

end OMA.Ghidelli.Surgery
namespace OMA.Ghidelli.Heart
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Surgery
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart) (S : Finset G.Dart)
    (j : exterior r S)
def stripCorner (d : G.Dart) := face r d ∈ S.image (face r)

def diskCorner (d : G.Dart) := regionOf r S (face r d) = j.val

private theorem marked_face_inj (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hm : ∀ d ∈ S, Marked r d) :
    Set.InjOn (face r) S := by
  intro a ha b hb eq
  have s := sides_order r hr hd a (hm _ ha)
  have h := (hm _ hb).2.1
  rcases face_cases r a b (hm _ ha).1 eq with v|v|v
  · exact v.symm
  all_goals rw [v] at h
  all_goals change (_ ∧ _) ∨ (_ ∧ _) at s
  all_goals omega

def copiedView (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hd : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (hm : ∀ d ∈ S, Marked r d) :
    DoubleDart r S j ≃ CopiedCorners (stripCorner r S) (diskCorner r S j) := by
  let f : DoubleDart r S j → CopiedCorners (stripCorner r S) (diskCorner r S j)
    | ⟨.inl a,d⟩ => .inl ⟨d.val,Finset.mem_image.mpr ⟨a,a.property,d.property.symm⟩⟩
    | ⟨.inr (m,a),d⟩ => .inr (m,⟨d.val,(congrArg (regionOf r S) d.property).trans a.property⟩)
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    rcases a with a|⟨m,a⟩ <;> rcases b with b|⟨k,b⟩
    · have val : u.val = v.val := by simpa [f,Subtype.ext_iff] using h
      have eq : a = b := Subtype.ext (marked_face_inj r S hr hd hm a.property b.property
        (u.property.symm.trans ((congrArg (face r) val).trans v.property)))
      subst b
      exact congrArg (Sigma.mk _) (Subtype.ext val)
    · simp [f] at h
    · simp [f] at h
    · have pair : m = k ∧ u.val = v.val := by simpa [f,Subtype.ext_iff] using h
      have eq : a = b := Subtype.ext (u.property.symm.trans ((congrArg (face r) pair.2).trans v.property))
      subst b; obtain ⟨rfl,val⟩ := pair
      exact congrArg (Sigma.mk _) (Subtype.ext val)
  · rintro (⟨d,h⟩|⟨m,d,h⟩)
    · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
      exact ⟨⟨.inl ⟨a,ha⟩,⟨d,eq.symm⟩⟩,rfl⟩
    · exact ⟨⟨.inr (m,⟨face r d,h⟩),⟨d,rfl⟩⟩,rfl⟩

abbrev Seam := {d : G.Dart // stripCorner r S d ∧ ¬ stripCorner r S d.symm ∧ ¬ diskCorner r S j d.symm} ≃
  {d : G.Dart // diskCorner r S j d ∧ stripCorner r S d.symm}

end
end OMA.Ghidelli.Heart

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
structure Strip (r : Equiv.Perm G.Dart) (x : G.Dart) : Prop where
  conn : G.Connected
  rot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst
  degree : ∀ v, 3 ≤ Nat.card (G.neighborSet v)
  size : ∀ d, 3 ≤ faceSize r d
  euler : n + Nat.card (Face r) = Nat.card G.edgeSet + 2
  marked : ∀ d ∈ chainMarks r x, Marked r d

abbrev Marks (r : Equiv.Perm G.Dart) (x : G.Dart) := ↥(chainMarks r x)

variable (K : Strip r x)
abbrev p := faceSuccessor (G := G) r

abbrev b (a : G.Dart) := p (r := r) a

abbrev c (a : G.Dart) := p (r := r) (p (r := r) a)

def edgeMate (a : Marks r x) : Marks r x :=
  ⟨a.val.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a.property).2.tail (Or.inl rfl)⟩⟩

def tipMate (a : Marks r x) : Marks r x :=
  ⟨throughVertex r a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a.property).2.tail (Or.inr rfl)⟩⟩

theorem mate_edge (a : Marks r x) : edgeMate (edgeMate a) = a := Subtype.ext a.val.symm_symm

theorem lap (a : G.Dart) (h : faceSize r a = 3) : p (r := r) (c (r := r) a) = a := by
  have eq := (Nonagon.orbit_cycle (faceSuccessor r) a _ (fun _ => mem_boundaryDarts r)).pow_card_apply
    ((mem_boundaryDarts r).mpr Equiv.Perm.SameCycle.rfl)
  rw [card_boundaryDarts,h] at eq
  exact eq

theorem face_step (a : G.Dart) : face r (p (r := r) a) = face r a :=
  (Quot.sound Equiv.Perm.SameCycle.rfl.apply_right).symm

theorem size_step (a : G.Dart) : faceSize r (p (r := r) a) = faceSize r a :=
  (faceSize_eq_of_sameCycle r Equiv.Perm.SameCycle.rfl.apply_right).symm

theorem step_symm (a : G.Dart) : p (r := r) a.symm = r a := congrArg r a.symm_symm

theorem face_turn (a : G.Dart) : face r (r a) = face r a.symm := by rw [←step_symm,face_step]

theorem size_turn (a : G.Dart) : faceSize r (r a) = faceSize r a.symm := by rw [←step_symm,size_step]

include K
theorem vec (a : Marks r x) (d : G.Dart) (h : (faceSuccessor r).SameCycle a d) :
    faceVector r d.fst = [3,3,5,7] := by
  have m := K.marked _ a.property
  have diamond := m.2.2 d ((mem_boundaryDarts r).mpr h)
  have inc := (mem_faceVector_iff r d.fst 3).mpr ⟨d,rfl,(faceSize_eq_of_sameCycle r h).symm.trans m.1⟩
  exact diamond.resolve_left (fun hh => by simp [hh] at inc)

theorem rot_four (a : Marks r x) (d : G.Dart) (h : (faceSuccessor r).SameCycle a d) :
    r (r (r (r d))) = d := by
  let F := Finset.univ.filter fun e : G.Dart => e.fst = d.fst
  have eq := (Nonagon.orbit_cycle r d F (fun e => by simp [F,K.rot,eq_comm])).pow_card_apply (by simp [F] : d ∈ F)
  have len := (faceVector_spec r d.fst K.size).2.2.1
  rw [vec K a d h] at len
  change 4 = Nat.card (G.neighborSet d.fst) at len
  have card : F.card = 4 := by
    simpa only [F,G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] using len.symm
  rw [card] at eq
  exact eq

theorem tip_turn (a : Marks r x) : c (r := r) (tipMate a).val = r (r (c (r := r) a.val)) := by
  let d := r (r (c (r := r) a.val))
  have h := (K.marked _ (tipMate a).property).1
  change faceSize r (p (r := r) d) = 3 at h
  exact lap d ((size_step d).symm.trans h)

theorem mate_tip (a : Marks r x) : tipMate (tipMate a) = a := by
  apply Subtype.ext
  change p (r := r) (r (r (c (r := r) (tipMate a).val))) = a.val
  rw [tip_turn K,rot_four K a _ Equiv.Perm.SameCycle.rfl.apply_right.apply_right]
  exact lap _ (K.marked _ a.property).1

abbrev locD (a : G.Dart) := regionOf r (chainMarks r x) (face r a)

abbrev leftLoc (a : Marks r x) := locD (r := r) (x := x) (b (r := r) a.val).symm

abbrev rightLoc (a : Marks r x) := locD (r := r) (x := x) (c (r := r) a.val).symm

theorem across_tip_face (a : Marks r x) : face r (c (r := r) (tipMate a).val).symm =
    face r (b (r := r) a.val).symm := by
  rw [←face_turn,tip_turn K]
  have q := rot_four K a _ Equiv.Perm.SameCycle.rfl.apply_right.apply_right
  have e : r (r (r (c (r := r) a.val))) = (b (r := r) a.val).symm := r.injective q
  rw [e]

theorem strip_three (d : G.Dart) (h : stripCorner r (chainMarks r x) d) : faceSize r d = 3 := by
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
  have rel := Quotient.exact (s := Equiv.Perm.SameCycle.setoid (faceSuccessor r)) eq
  exact (faceSize_eq_of_sameCycle r rel).symm.trans (K.marked _ ha).1

theorem unblocked (d : G.Dart) (h : faceSize r d ≠ 3) (h' : faceSize r d.symm ≠ 3) :
    asEdge d ∉ barrier r (chainMarks r x) := by
  rintro hh
  obtain ⟨z,m,eq⟩ := Finset.mem_image.mp hh
  obtain ⟨a,ha,u|u|u⟩ := split_chain r m
  all_goals
    have sz : faceSize r z = 3 := by simpa only [u,size_step] using (K.marked _ ha).1
    rcases (G.dart_edge_eq_iff z d).mp (congrArg Subtype.val eq) with v|v
    · exact h (v ▸ sz)
    · exact h' (v ▸ sz)

omit K in
theorem loc_flip (d : G.Dart) (h : asEdge d ∉ barrier r (chainMarks r x)) :
    locD (r := r) (x := x) d = locD (r := r) (x := x) d.symm := by
  let e := asEdge d
  have rel := region_edge (fun i : {i // i ∉ barrier r (chainMarks r x)} => leftFace r i.val)
    (fun i => rightFace r i.val) ⟨e,h⟩
  rcases (G.dart_edge_eq_iff d (orient e)).mp (orient_edge e).symm with u|u
  · rw [u]; exact rel
  · rw [u,SimpleGraph.Dart.symm_symm]; exact rel.symm

theorem lengths (a : Marks r x) :
    (faceSize r (b (r := r) a.val).symm = 5 ∧ faceSize r (c (r := r) a.val).symm = 7) ∨
    (faceSize r (b (r := r) a.val).symm = 7 ∧ faceSize r (c (r := r) a.val).symm = 5) :=
  sides_order r K.rot K.degree a.val (K.marked _ a.property)

theorem outer_sizes (a : Marks r x) : faceSize r (b (r := r) a.val).symm ≠ 3 ∧
    faceSize r (c (r := r) a.val).symm ≠ 3 := by rcases lengths K a with h|h <;> omega

theorem across_edge_region (a : Marks r x) : rightLoc (edgeMate a) = leftLoc a := by
  let d := a.val.symm
  let t := r (r d)
  have q := rot_four K (edgeMate a) d Equiv.Perm.SameCycle.rfl
  have endLap := lap _ (K.marked _ (edgeMate a).property).1
  have eq : (c (r := r) (edgeMate a).val).symm = r (r (r d)) :=
    r.injective (endLap.trans q.symm)
  have other : face r t.symm = face r (c (r := r) (edgeMate a).val).symm := by rw [eq,←face_turn]
  have one : faceSize r t ≠ 3 := (size_turn (r d)) ▸ (outer_sizes K a).1
  have two : faceSize r t.symm ≠ 3 := by rw [←size_turn,←eq]; exact (outer_sizes K (edgeMate a)).2
  calc
    _ = locD (r := r) (x := x) t.symm := congrArg (regionOf r (chainMarks r x)) other.symm
    _ = locD (r := r) (x := x) t := (loc_flip t (unblocked K t one two)).symm
    _ = _ := congrArg (regionOf r (chainMarks r x)) (face_turn (r d))

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x)
theorem mark_strip (a : Marks r x) : stripCorner r (chainMarks r x) a.val :=
  Finset.mem_image_of_mem _ a.property

theorem b_strip (a : Marks r x) : stripCorner r (chainMarks r x) (b (r := r) a.val) :=
  Finset.mem_image.mpr ⟨a.val,a.property,(face_step _).symm⟩

theorem c_strip (a : Marks r x) : stripCorner r (chainMarks r x) (c (r := r) a.val) :=
  Finset.mem_image.mpr ⟨a.val,a.property,((face_step _).trans (face_step _)).symm⟩

include K
theorem nonstrip_exterior (d : G.Dart) (out : ¬ stripCorner r (chainMarks r x) d) :
    locD (r := r) (x := x) d ∉ (chainMarks r x).image (regionOf r (chainMarks r x) ∘ face r) := by
  rintro h
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
  have hf := Finset.mem_image_of_mem (face r) ha
  exact out (Finset.mem_image.mpr ⟨a,ha,isolated_face _ _ _ _ (faces_blocked r _ K.marked) hf eq⟩)

def leftSide (a : Marks r x) : exterior r (chainMarks r x) :=
  ⟨leftLoc a, nonstrip_exterior K _ (fun h => (outer_sizes K a).1 (strip_three K _ h))⟩

def rightSide (a : Marks r x) : exterior r (chainMarks r x) :=
  ⟨rightLoc a, nonstrip_exterior K _ (fun h => (outer_sizes K a).2 (strip_three K _ h))⟩

theorem edge_sides (a : Marks r x) :
    leftSide K (edgeMate a) = rightSide K a ∧ rightSide K (edgeMate a) = leftSide K a := by
  constructor
  · apply Subtype.ext
    change leftLoc (edgeMate a) = rightLoc a
    simpa only [mate_edge] using (across_edge_region K (edgeMate a)).symm
  · exact Subtype.ext (across_edge_region K a)

theorem tip_sides (a : Marks r x) :
    leftSide K (tipMate a) = rightSide K a ∧ rightSide K (tipMate a) = leftSide K a := by
  have sw (z : Marks r x) : rightSide K (tipMate z) = leftSide K z :=
    Subtype.ext (congrArg (regionOf r (chainMarks r x)) (across_tip_face K z))
  exact ⟨by simpa only [mate_tip K] using (sw (tipMate a)).symm,sw a⟩

theorem all_sides (a : Marks r x) :
    let root : Marks r x := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩⟩
    ({leftSide K a,rightSide K a} : Finset _) = {leftSide K root,rightSide K root} := by
  intro root
  obtain ⟨a,ha⟩ := a
  have path := (Finset.mem_filter.mp ha).2
  induction path with
  | refl => rfl
  | @tail u v h mv ih =>
    let z : Marks r x := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have atU := ih z.property
    rcases mv with hv|hv
    · subst v
      change insert (leftSide K (edgeMate z)) {rightSide K (edgeMate z)} = _
      rw [(edge_sides K z).1,(edge_sides K z).2,Finset.pair_comm]
      exact atU
    · subst v
      change insert (leftSide K (tipMate z)) {rightSide K (tipMate z)} = _
      rw [(tip_sides K z).1,(tip_sides K z).2,Finset.pair_comm]
      exact atU

theorem constant_faces (P : Face r → Prop) (flip : ∀ d : G.Dart, P (face r d) ↔ P (face r d.symm))
    (d e : G.Dart) : P (face r d) ↔ P (face r e) := by
  let f := fun z : G.Dart => P (face r z)
  have turn (a : G.Dart) : f (r a) = f a := by
    change P (face r (r a)) = P (face r a)
    rw [face_turn]; exact propext (flip a).symm
  have fiber {u v : G.Dart} (hh : u.fst = v.fst) : f u = f v := by
    obtain ⟨k,rfl⟩ := ((K.rot _ _).2 hh).exists_nat_pow_eq
    clear hh
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,turn]; exact ih
  have dart (v) : ∃ z : G.Dart, z.fst = v := by
    have pos : 0 < Nat.card (G.neighborSet v) := by have := K.degree v; omega
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨G.dartOfNeighborSet v w,rfl⟩
  let g := fun v => f (dart v).choose
  have eq (u : G.Dart) : g u.fst = f u := fiber (dart _).choose_spec
  have adj {v w} (h : G.Adj v w) : g v = g w :=
    (eq ⟨(v,w),h⟩).trans ((propext (flip ⟨(v,w),h⟩)).trans (eq (⟨(v,w),h⟩ : G.Dart).symm).symm)
  apply Iff.of_eq
  change f d = f e
  rw [←eq,←eq]
  have path := (G.reachable_iff_reflTransGen _ _).mp (K.conn.preconnected d.fst e.fst)
  generalize d.fst = v at path ⊢
  generalize e.fst = w at path ⊢
  induction path with
  | refl => rfl
  | tail _ h ih => exact ih.trans (adj h)

theorem every_side (j : exterior r (chainMarks r x)) :
    ∃ a : Marks r x, j = leftSide K a ∨ j = rightSide K a := by
  by_contra! none
  let S := chainMarks r x
  let P := fun f => regionOf r S f = j.val
  have offStrip (a : Marks r x) : ¬ P (face r a.val) := fun h =>
    j.property (Finset.mem_image.mpr ⟨a.val,a.property,h⟩)
  have outside (z : G.Dart) (hz : z ∈ chainDarts r S) : ¬ P (face r z) ∧ ¬ P (face r z.symm) := by
    obtain ⟨a,ha,u|u|u⟩ := split_chain r hz
    · subst z; exact ⟨offStrip ⟨a,ha⟩,offStrip (edgeMate ⟨a,ha⟩)⟩
    · subst z; rw [face_step]
      exact ⟨offStrip ⟨a,ha⟩,fun h => (none ⟨a,ha⟩).1 (Subtype.ext h.symm)⟩
    · subst z; rw [face_step,face_step]
      exact ⟨offStrip ⟨a,ha⟩,fun h => (none ⟨a,ha⟩).2 (Subtype.ext h.symm)⟩
  have flips (u : G.Dart) : P (face r u) ↔ P (face r u.symm) := by
    by_cases hu : asEdge u ∈ barrier r S
    · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hu
      have h := outside z hz
      rcases (G.dart_edge_eq_iff z u).mp (congrArg Subtype.val eq) with eq|eq
      · subst z; simp only [h.1,h.2]
      · subst z; rw [SimpleGraph.Dart.symm_symm] at h; simp only [h.1,h.2]
    · exact iff_of_eq (congrArg (· = j.val) (loc_flip u hu))
  obtain ⟨f,hf⟩ := Quot.mk_surjective j.val
  obtain ⟨d,hd⟩ := Quot.mk_surjective f
  exact offStrip ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩⟩
    ((constant_faces K P flips d x).mp ((congrArg (regionOf r S) hd).trans hf))

theorem opposite_sides (a : Marks r x) (j : exterior r (chainMarks r x)) :
    (leftSide K a = j ↔ rightSide K a ≠ j) := by
  have cover (s : exterior r (chainMarks r x)) : s ∈ ({leftSide K a,rightSide K a} : Finset _) := by
    obtain ⟨d,h|h⟩ := every_side K s
    all_goals rw [all_sides K a,←all_sides K d,h]; simp
  let : Finite (exterior r (chainMarks r x)) := by unfold exterior; infer_instance
  let := Fintype.ofFinite (exterior r (chainMarks r x))
  have pair : ({leftSide K a,rightSide K a} : Finset _) = Finset.univ := Finset.eq_univ_iff_forall.mpr cover
  have cnt := two_exterior_regions r K.conn K.rot K.degree K.size K.euler x K.marked
  have ne : leftSide K a ≠ rightSide K a := by
    intro eq
    rw [eq,Finset.pair_eq_singleton] at pair
    have size := congrArg Finset.card pair
    simp only [Finset.card_singleton,Finset.card_univ,←Nat.card_eq_fintype_card,cnt] at size
    omega
  have hj := cover j
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  grind

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x)
abbrev Rim (r : Equiv.Perm G.Dart) (x : G.Dart) :=
  {d : G.Dart // stripCorner r (chainMarks r x) d ∧ ¬stripCorner r (chainMarks r x) d.symm}

def rimDart : Bool × Marks r x → Rim r x
  | (false,a) => ⟨b (r := r) a.val,b_strip a,fun h => (outer_sizes K a).1 (strip_three K _ h)⟩
  | (true,a) => ⟨c (r := r) a.val,c_strip a,fun h => (outer_sizes K a).2 (strip_three K _ h)⟩

def rimCoords : (Bool × Marks r x) ≃ Rim r x := by
  apply Equiv.ofBijective (rimDart K)
  constructor
  · rintro ⟨i,a⟩ ⟨j,d⟩ eq
    have val := congrArg Subtype.val eq
    have sep (u v : Marks r x) : b (r := r) u.val ≠ c (r := r) v.val := by
      intro hh
      have id := (faceSuccessor r).injective hh
      exact (outer_sizes K v).1 ((congrArg (fun d : G.Dart => faceSize r d.symm) id).symm.trans (K.marked _ u.property).2.1)
    cases i <;> cases j
    · exact Prod.ext rfl (Subtype.ext ((faceSuccessor r).injective val))
    · exact (sep a d val).elim
    · exact (sep d a val.symm).elim
    · exact Prod.ext rfl (Subtype.ext ((faceSuccessor r).injective ((faceSuccessor r).injective val)))
  · rintro ⟨u,hu,ext⟩
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hu
    rcases face_cases r a u (K.marked _ ha).1 eq with v|v|v
    · exact (ext (v ▸ mark_strip (edgeMate (⟨a,ha⟩ : Marks r x)))).elim
    · exact ⟨(false,⟨a,ha⟩),Subtype.ext v.symm⟩
    · exact ⟨(true,⟨a,ha⟩),Subtype.ext v.symm⟩

def glideCoords : Bool × Marks r x → Bool × Marks r x
  | (false,a) => (true,tipMate (edgeMate a))
  | (true,a) => (false,edgeMate (tipMate a))

def glide : Equiv.Perm (Rim r x) :=
  let i : Function.Involutive (glideCoords (r := r) (x := x)) := by
    rintro ⟨t,a⟩; cases t <;> simp [glideCoords,mate_tip K,mate_edge]
  (rimCoords K).symm.trans (((⟨glideCoords,glideCoords,i,i⟩ : Equiv.Perm (Bool × Marks r x))).trans (rimCoords K))

theorem glide_rim (q : Bool × Marks r x) :
    glide K (rimDart K q) = rimDart K (glideCoords q) := by
  change ((rimCoords K) (glideCoords ((rimCoords K).symm ((rimCoords K) q)))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem glide_involutive : Function.Involutive (glide K) := by
  intro z
  obtain ⟨⟨t,a⟩,rfl⟩ := (rimCoords K).surjective z
  change glide K (glide K (rimDart K (t,a))) = rimDart K (t,a)
  rw [glide_rim,glide_rim]
  cases t <;> simp [glideCoords,mate_tip K,mate_edge]

theorem glide_sides (j : exterior r (chainMarks r x)) (z : Rim r x) :
    diskCorner r (chainMarks r x) j (glide K z).val.symm ↔ ¬diskCorner r (chainMarks r x) j z.val.symm := by
  obtain ⟨⟨t,a⟩,rfl⟩ := (rimCoords K).surjective z
  change diskCorner _ _ _ (glide K (rimDart K (t,a))).val.symm ↔ _
  rw [glide_rim]
  cases t
  · change (rightSide K (tipMate (edgeMate a))).val = j.val ↔ (leftSide K a).val ≠ j.val
    simp only [(tip_sides K _).2,(edge_sides K _).1]
    have h := opposite_sides K a j
    constructor
    · intro hr hl; exact h.mp (Subtype.ext hl) (Subtype.ext hr)
    · intro hl; apply congrArg Subtype.val; by_contra hr; exact hl (congrArg Subtype.val (h.mpr hr))
  · change (leftSide K (edgeMate (tipMate a))).val = j.val ↔ (rightSide K a).val ≠ j.val
    simp only [(edge_sides K _).1,(tip_sides K _).2]
    constructor
    · intro hl hr; exact (opposite_sides K a j).mp (Subtype.ext hl) (Subtype.ext hr)
    · intro hr; exact congrArg Subtype.val ((opposite_sides K a j).mpr (fun h => hr (congrArg Subtype.val h)))

theorem disk_not_strip (j : exterior r (chainMarks r x)) (d : G.Dart)
    (hd : diskCorner r (chainMarks r x) j d) : ¬stripCorner r (chainMarks r x) d := by
  rintro h
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
  exact j.property (Finset.mem_image.mpr ⟨a,ha,(congrArg (regionOf r _) eq).trans hd⟩)

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x)
abbrev outerB (a : Marks r x) := faceSize r (b (r := r) a.val).symm

abbrev outerC (a : Marks r x) := faceSize r (c (r := r) a.val).symm

include K
theorem tip_length (a : Marks r x) : outerC (tipMate a) = outerB a := by
  have eq := across_tip_face K a
  exact faceSize_eq_of_sameCycle r (Quotient.exact (s := Equiv.Perm.SameCycle.setoid (faceSuccessor r)) eq)

theorem edge_length (a : Marks r x) : outerB (edgeMate a) = outerB a := by
  let d := a.val
  have q := rot_four K a d Equiv.Perm.SameCycle.rfl
  have lapA := lap _ (K.marked _ a.property).1
  have back : (c (r := r) d).symm = r (r (r d)) := r.injective (lapA.trans q.symm)
  have h := (Nonagon.corner r K.rot K.degree (r (r (r d)))).1
  have start (z : G.Dart) : (r z).fst = z.fst :=
    ((K.rot z (r z)).1 Equiv.Perm.SameCycle.rfl.apply_right).symm
  have eq : b (r := r) (edgeMate a).val = r d := step_symm d
  have l : outerB (edgeMate a) = faceSize r (r (r d)) := by
    change faceSize r (b (r := r) (edgeMate a).val).symm = _
    rw [eq,size_turn (r d)]
  rw [r.symm_apply_apply,start,start,start,vec K a d Equiv.Perm.SameCycle.rfl,←l,←back] at h
  change outerB (edgeMate a) ∈ [3,3,5,7].erase (outerC a) at h
  rcases lengths K a with ⟨u,w⟩|⟨u,w⟩ <;> rcases lengths K (edgeMate a) with ⟨s,_⟩|⟨s,_⟩
  all_goals change outerB a = _ at u; change outerC a = _ at w; change outerB (edgeMate a) = _ at s
  all_goals rw [s,w] at h; simp at h <;> omega

theorem glide_length (z : Rim r x) : faceSize r (glide K z).val.symm = faceSize r z.val.symm := by
  obtain ⟨⟨t,a⟩,rfl⟩ := (rimCoords K).surjective z
  change faceSize r (glide K (rimDart K (t,a))).val.symm = _
  rw [glide_rim]
  cases t
  · exact (tip_length K (edgeMate a)).trans (edge_length K a)
  · change outerB (edgeMate (tipMate a)) = outerC a
    exact (edge_length K (tipMate a)).trans (by simpa only [mate_tip K] using (tip_length K (tipMate a)).symm)

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x)
include K
theorem star_cases (a : Marks r x) (d e : G.Dart) (h : (faceSuccessor r).SameCycle a.val d)
    (src : e.fst = d.fst) : e = d ∨ e = r d ∨ e = r (r d) ∨ e = r (r (r d)) := by
  let F := Finset.univ.filter fun t : G.Dart => t.fst = d.fst
  let cy := Nonagon.orbit_cycle r d F (fun z => by simp [F,K.rot,eq_comm])
  obtain ⟨k,hk,eq⟩ := cy.exists_pow_eq (by simp [F] : d ∈ F) (by simp [F,src] : e ∈ F)
  have len := (faceVector_spec r d.fst K.size).2.2.1
  rw [vec K a d h] at len
  change 4 = Nat.card (G.neighborSet d.fst) at len
  have card : F.card = 4 := by
    simpa only [F,G.dart_fst_fiber_card_eq_degree,←G.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] using len.symm
  rw [card] at hk
  interval_cases k <;> simp_all [pow_succ']

theorem start_turn (d : G.Dart) : (r d).fst = d.fst :=
  ((K.rot d (r d)).1 Equiv.Perm.SameCycle.rfl.apply_right).symm

theorem lateral_star (a : Marks r x) (e : G.Dart) (src : e.fst = a.val.fst) :
    e = a.val ∨ e = b (r := r) (edgeMate a).val ∨ e = r (r a.val) ∨ e = (c (r := r) a.val).symm := by
  have rev : (c (r := r) a.val).symm = r (r (r a.val)) := r.injective
    ((lap _ (K.marked _ a.property).1).trans (rot_four K a _ Equiv.Perm.SameCycle.rfl).symm)
  simpa only [rev,show b (r := r) (edgeMate a).val = r a.val from step_symm a.val] using
    star_cases K a a.val e Equiv.Perm.SameCycle.rfl src

theorem tip_star (a : Marks r x) (e : G.Dart) (src : e.fst = (c (r := r) a.val).fst) :
    e = c (r := r) a.val ∨ e = (b (r := r) (tipMate a).val).symm ∨
    e = c (r := r) (tipMate a).val ∨ e = (b (r := r) a.val).symm := by
  have two := tip_turn K a
  have one : (b (r := r) (tipMate a).val).symm = r (c (r := r) a.val) := r.injective two
  have three : (b (r := r) a.val).symm = r (r (r (c (r := r) a.val))) :=
    r.injective (rot_four K a _ Equiv.Perm.SameCycle.rfl.apply_right.apply_right).symm
  rw [one,two,three]
  exact star_cases K a _ e Equiv.Perm.SameCycle.rfl.apply_right.apply_right src

theorem barrier_strip (d : G.Dart) (h : stripCorner r (chainMarks r x) d) :
    asEdge d ∈ barrier r (chainMarks r x) := by
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
  apply Finset.mem_image_of_mem
  rcases face_cases r _ _ (K.marked _ ha).1 eq with z|z|z <;> rw [z]
  · exact (in_chain r _ _ ha).1
  · exact (in_chain r _ _ ha).2.1
  · exact (in_chain r _ _ ha).2.2

omit K in
theorem barrier_symm (d : G.Dart) : asEdge d.symm = asEdge d := Subtype.ext d.edge_symm

theorem pinch_closed (a : Marks r x) (e : G.Dart) (src : e.fst = (c (r := r) a.val).fst) :
    asEdge e ∈ barrier r (chainMarks r x) := by
  rcases tip_star K a e src with h|h|h|h <;> rw [h]
  · exact barrier_strip K _ (c_strip a)
  · rw [barrier_symm]; exact barrier_strip K _ (b_strip (tipMate a))
  · exact barrier_strip K _ (c_strip (tipMate a))
  · rw [barrier_symm]; exact barrier_strip K _ (b_strip a)

theorem lateral_exit (a : Marks r x) (e : G.Dart) (src : e.fst = a.val.fst)
    (outside : asEdge e ∉ barrier r (chainMarks r x)) :
    e = r (r a.val) ∧ locD (r := r) (x := x) e = rightLoc a := by
  have eq : e = r (r a.val) := by
    rcases lateral_star K a e src with h|h|h|h
    · exact (outside (h ▸ barrier_strip K _ (mark_strip a))).elim
    · exact (outside (h ▸ barrier_strip K _ (b_strip (edgeMate a)))).elim
    · exact h
    · apply False.elim; apply outside; rw [h,barrier_symm]; exact barrier_strip K _ (c_strip a)
  refine ⟨eq,?_⟩
  rw [eq]
  exact (congrArg (regionOf r (chainMarks r x)) (face_turn (r a.val))).trans
    ((show locD (r := r) (x := x) (r a.val).symm = leftLoc (edgeMate a) by
      rw [show leftLoc (edgeMate a) = locD (r := r) (x := x) (b (r := r) a.val.symm).symm from rfl]
      exact congrArg (fun d : G.Dart => locD (r := r) (x := x) d.symm) (step_symm a.val).symm).trans
      (congrArg Subtype.val (edge_sides K a).1))

theorem strip_vertex_cases (v : Fin n) (hv : v ∈ vertices r (chainMarks r x)) :
    ∃ a : Marks r x, v = a.val.fst ∨ v = (c (r := r) a.val).fst := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨a,ha,h|h|h⟩ := split_chain r hd
  · exact ⟨⟨a,ha⟩,Or.inl (congrArg (fun d : G.Dart => d.fst) h)⟩
  · exact ⟨edgeMate ⟨a,ha⟩,Or.inl ((congrArg (fun d : G.Dart => d.fst) h).trans (start_turn K a.symm))⟩
  · exact ⟨⟨a,ha⟩,Or.inr (congrArg (fun d : G.Dart => d.fst) h)⟩

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x)
include K
theorem markAt_inj : Function.Injective (fun a : Marks r x => a.val.fst) := by
  intro a z eq
  have m := K.marked _ a.property
  have q : faceSize r (r (r z.val)) ≠ 3 := by
    rw [size_turn,←step_symm z.val]
    exact (outer_sizes K (edgeMate z)).1
  rcases lateral_star K z a.val eq with h|h|h|h
  · exact Subtype.ext h
  · exact ((outer_sizes K (edgeMate z)).1 ((congrArg (fun t : G.Dart => faceSize r t.symm) h).symm.trans m.2.1)).elim
  · exact (q ((congrArg (faceSize r) h).symm.trans m.1)).elim
  · exact ((outer_sizes K z).2 ((congrArg (faceSize r) h).symm.trans m.1)).elim

theorem lateral_ne_tip (a z : Marks r x) : a.val.fst ≠ (c (r := r) z.val).fst := by
  intro eq
  have m := K.marked _ a.property
  rcases tip_star K z a.val eq with h|h|h|h
  · exact (outer_sizes K z).2 ((congrArg (fun t : G.Dart => faceSize r t.symm) h).symm.trans m.2.1)
  · exact (outer_sizes K (tipMate z)).1 ((congrArg (faceSize r) h).symm.trans m.1)
  · exact (outer_sizes K (tipMate z)).2 ((congrArg (fun t : G.Dart => faceSize r t.symm) h).symm.trans m.2.1)
  · exact (outer_sizes K z).1 ((congrArg (faceSize r) h).symm.trans m.1)

def lateralSwap (v : Fin n) : Fin n :=
  if h : ∃ a : Marks r x, a.val.fst = v then (tipMate h.choose).val.fst else v

theorem swap_mark (a : Marks r x) : lateralSwap (r := r) (x := x) a.val.fst = (tipMate a).val.fst := by
  have h : ∃ z : Marks r x, z.val.fst = a.val.fst := ⟨a,rfl⟩
  rw [lateralSwap,dif_pos h,markAt_inj K h.choose_spec]

theorem swap_involutive : Function.Involutive (lateralSwap (r := r) (x := x)) := by
  intro v
  by_cases h : ∃ z : Marks r x, z.val.fst = v
  · obtain ⟨z,rfl⟩ := h; rw [swap_mark K,swap_mark K,mate_tip K]
  · simp [lateralSwap,h]

omit K in
theorem mark_vertex (a : Marks r x) : a.val.fst ∈ vertices r (chainMarks r x) :=
  Finset.mem_image_of_mem _ (in_chain r _ _ a.property).1

theorem swap_mem (v : Fin n) :
    lateralSwap (r := r) (x := x) v ∈ vertices r (chainMarks r x) ↔ v ∈ vertices r (chainMarks r x) := by
  by_cases h : ∃ z : Marks r x, z.val.fst = v
  · obtain ⟨z,rfl⟩ := h
    simp only [swap_mark K,mark_vertex,iff_self]
  · simp [lateralSwap,h]

theorem swap_side (a : Marks r x) (j : exterior r (chainMarks r x)) :
    (rightSide K (tipMate a) = j ↔ rightSide K a ≠ j) := by
  rw [(tip_sides K a).2]; exact opposite_sides K a j

theorem lateral_strip_edge (a z : Marks r x) (e : G.Dart) (hs : e.fst = a.val.fst)
    (ht : e.snd = z.val.fst) (he : asEdge e ∈ barrier r (chainMarks r x)) :
    z = edgeMate a := by
  have endAt (t : G.Dart) : (p (r := r) t).fst = t.snd := start_turn K t.symm
  rcases lateral_star K a e hs with h|h|h|h
  · exact markAt_inj K (ht.symm.trans (congrArg (fun t : G.Dart => t.snd) h))
  · apply False.elim
    exact lateral_ne_tip K z (edgeMate a) (ht.symm.trans ((congrArg (fun t : G.Dart => t.snd) h).trans (endAt _).symm))
  · have m := K.marked _ a.property
    have no : faceSize r (r (r a.val)) ≠ 3 := by
      rw [size_turn,←step_symm a.val]; exact (outer_sizes K (edgeMate a)).1
    have no' : faceSize r (r (r a.val)).symm ≠ 3 := by
      rw [←size_turn]
      have back : r (r (r a.val)) = (c (r := r) a.val).symm :=
        r.injective ((rot_four K a _ Equiv.Perm.SameCycle.rfl).trans (lap _ m.1).symm)
      rw [back]; exact (outer_sizes K a).2
    exact (unblocked K _ no no' (h ▸ he)).elim
  · exact (lateral_ne_tip K z a (ht.symm.trans (congrArg (fun t : G.Dart => t.snd) h))).elim

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
abbrev blocked (d : G.Dart) := asEdge d ∈ barrier r (chainMarks r x)

abbrev inside (v : Fin n) := v ∈ vertices r (chainMarks r x)

abbrev kept (d : G.Dart) := diskCorner r (chainMarks r x) j d

abbrev Raw := {q : Bool × G.Dart // if blocked (r := r) (x := x) q.2 then q.1 = false else kept j q.2}

abbrev Vertex := {q : Bool × Fin n // if inside (r := r) (x := x) q.2 then q.1 = false
    else ∃ d : G.Dart, d.fst = q.2 ∧ kept j d}

theorem blocked_flip (d : G.Dart) : blocked (r := r) (x := x) d.symm ↔ blocked (r := r) (x := x) d := by
  unfold blocked; rw [barrier_symm]

theorem kept_flip (d : G.Dart) (h : ¬ blocked (r := r) (x := x) d) : kept j d.symm ↔ kept j d :=
  iff_of_eq (congrArg (· = j.val) (loc_flip d h).symm)

def rawRev (z : Raw j) : Raw j := ⟨(z.val.1,z.val.2.symm),by
  have h := z.property
  change (if blocked (r := r) (x := x) z.val.2.symm then z.val.1 = false else kept j z.val.2.symm)
  by_cases b : blocked (r := r) (x := x) z.val.2
  · simpa only [if_pos ((blocked_flip _).2 b)] using (show z.val.1 = false from by simpa only [if_pos b] using h)
  · simpa only [if_neg (b ∘ (blocked_flip _).1)] using ((kept_flip j _ b).2 (by simpa only [if_neg b] using h))⟩

theorem rawRev_rev (z : Raw j) : rawRev j (rawRev j z) = z :=
  Subtype.ext (Prod.ext rfl z.val.2.symm_symm)

include K in
theorem blocked_ends (d : G.Dart) (h : blocked (r := r) (x := x) d) : inside (r := r) (x := x) d.fst := by
  obtain ⟨_,ends,_⟩ := connected_barrier r K.rot x K.marked
  have en := ends ⟨asEdge d,h⟩
  rcases (G.dart_edge_eq_iff d (orient (asEdge d))).mp (orient_edge (asEdge d)).symm with u|u
  · exact (congrArg (fun z : G.Dart => z.fst) u).symm ▸ en.1
  · exact (congrArg (fun z : G.Dart => z.fst) u).symm ▸ en.2

def vLabel (tag : Bool) (v : Fin n) : Bool × Fin n :=
  (if inside (r := r) (x := x) v then false else tag,if tag then lateralSwap (r := r) (x := x) v else v)

include K
omit K in
theorem swap_off (v : Fin n) (h : ¬inside (r := r) (x := x) v) : lateralSwap (r := r) (x := x) v = v := by
  have miss : ¬∃ a : Marks r x, a.val.fst = v := by rintro ⟨a,rfl⟩; exact h (mark_vertex a)
  simp [lateralSwap,miss]

theorem vLabel_inj (tag : Bool) : Function.Injective (vLabel (r := r) (x := x) tag) := by
  intro v w eq; have val := congrArg Prod.snd eq
  cases tag
  · exact val
  · exact (swap_involutive K).injective val

def origin (z : Raw j) : Vertex j := ⟨vLabel (r := r) (x := x) z.val.1 z.val.2.fst,by
  rcases z with ⟨⟨tag,d⟩,hd⟩
  change (if inside (r := r) (x := x) (if tag then lateralSwap (r := r) (x := x) d.fst else d.fst) then
    (if inside (r := r) (x := x) d.fst then false else tag) = false else ∃ e : G.Dart,
    e.fst = (if tag then lateralSwap (r := r) (x := x) d.fst else d.fst) ∧ kept j e)
  by_cases hw : inside (r := r) (x := x) d.fst
  · cases tag <;> simp [hw,inside,swap_mem K] at *
  · have nb : ¬blocked (r := r) (x := x) d := fun hb => hw (blocked_ends K d hb)
    have good : kept j d := by simpa only [if_neg nb] using hd
    cases tag <;> simpa only [Bool.false_eq_true,if_false,if_true,swap_off _ hw,if_neg hw] using
      (show ∃ e : G.Dart, e.fst = d.fst ∧ kept j e from ⟨d,rfl,good⟩)⟩

theorem exit_mark (d : G.Dart) (hw : inside (r := r) (x := x) d.fst)
    (hb : ¬ blocked (r := r) (x := x) d) (hd : kept j d) :
    ∃ a : Marks r x, d.fst = a.val.fst ∧ rightSide K a = j := by
  obtain ⟨a,h|h⟩ := strip_vertex_cases K _ hw
  · exact ⟨a,h,Subtype.ext ((lateral_exit K a d h hb).2.symm.trans hd)⟩
  · exact (hb (pinch_closed K a d h)).elim

theorem no_mixed_edges (d e : G.Dart) (hf : if blocked (r := r) (x := x) d then false = false else kept j d)
    (nb : ¬blocked (r := r) (x := x) e) (he : kept j e)
    (hs : vLabel (r := r) (x := x) false d.fst = vLabel (r := r) (x := x) true e.fst)
    (ht : vLabel (r := r) (x := x) false d.snd = vLabel (r := r) (x := x) true e.snd) : False := by
  have matchEnd {v w : Fin n} (eq : vLabel (r := r) (x := x) false v = vLabel (r := r) (x := x) true w) :
      inside (r := r) (x := x) w ∧ v = lateralSwap (r := r) (x := x) w := by
    refine ⟨?_,congrArg Prod.snd eq⟩
    by_contra hw
    have left := congrArg Prod.fst eq
    simp [vLabel,hw] at left
  obtain ⟨sw,sval⟩ := matchEnd hs
  obtain ⟨tw,tval⟩ := matchEnd ht
  obtain ⟨a,sa,aj⟩ := exit_mark K j e sw nb he
  obtain ⟨z,sz,zj⟩ := exit_mark K j e.symm tw (nb ∘ (blocked_flip _).1) ((kept_flip j e nb).2 he)
  have start : d.fst = (tipMate a).val.fst := sval.trans ((congrArg lateralSwap sa).trans (swap_mark K a))
  have finish : d.snd = (tipMate z).val.fst := tval.trans ((congrArg lateralSwap sz).trans (swap_mark K z))
  have na := (swap_side K a j).not.mpr (not_not.mpr aj)
  have nz := (swap_side K z j).not.mpr (not_not.mpr zj)
  by_cases hb : blocked (r := r) (x := x) d
  · have hz := lateral_strip_edge K _ _ d start finish hb
    rw [hz,(edge_sides K _).2] at nz
    exact nz ((opposite_sides K _ j).2 na)
  · have eq := (lateral_exit K (tipMate a) d start hb).2
    have hh : kept j d := by simpa only [if_neg hb] using hf
    exact na (Subtype.ext (eq.symm.trans hh))

theorem raw_ends_inj (d e : Raw j) (hs : origin K j d = origin K j e)
    (ht : origin K j (rawRev j d) = origin K j (rawRev j e)) : d = e := by
  obtain ⟨⟨m,d⟩,hd⟩ := d
  obtain ⟨⟨l,e⟩,he⟩ := e
  have s := congrArg Subtype.val hs
  have t := congrArg Subtype.val ht
  change vLabel (r := r) (x := x) m d.fst = vLabel (r := r) (x := x) l e.fst at s
  change vLabel (r := r) (x := x) m d.snd = vLabel (r := r) (x := x) l e.snd at t
  by_cases ml : m = l
  · subst l
    exact Subtype.ext (Prod.ext rfl (SimpleGraph.Dart.ext _ _ (Prod.ext (vLabel_inj K _ s) (vLabel_inj K _ t))))
  have mixed (u v : G.Dart) (hu : if blocked (r := r) (x := x) u then false = false else kept j u)
      (hv : if blocked (r := r) (x := x) v then true = false else kept j v) :=
    fun hs ht => no_mixed_edges K j u v hu
      (fun h => by rw [if_pos h] at hv; contradiction) (by split at hv <;> simp_all) hs ht
  cases m <;> cases l
  · exact (ml rfl).elim
  · exact (mixed d e hd he s t).elim
  · exact (mixed e d he hd s.symm t.symm).elim
  · exact (ml rfl).elim

def graph : SimpleGraph (Vertex j) where
  Adj a b := ∃ d : Raw j, origin K j d = a ∧ origin K j (rawRev j d) = b
  symm := ⟨by rintro _ _ ⟨d,rfl,rfl⟩; exact ⟨rawRev j d,rfl,congrArg _ (rawRev_rev j d)⟩⟩
  loopless := ⟨by
    rintro _ ⟨d,rfl,h⟩
    exact d.val.2.adj.ne ((vLabel_inj K d.val.1 (congrArg Subtype.val h)).symm)⟩

def rawDartEquiv : Raw j ≃ (graph K j).Dart := by
  let f (d : Raw j) : (graph K j).Dart := ⟨(origin K j d,origin K j (rawRev j d)),d,rfl,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro d e eq
    exact raw_ends_inj K j d e (congrArg (fun z : (graph K j).Dart => z.fst) eq)
      (congrArg (fun z : (graph K j).Dart => z.snd) eq)
  · intro d
    obtain ⟨a,h,t⟩ := d.adj
    exact ⟨a,SimpleGraph.Dart.ext _ _ (Prod.ext h t)⟩

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
abbrev exitD (a : Marks r x) := r (r a.val)

include K
theorem exit_src (a : Marks r x) : (exitD a).fst = a.val.fst := (start_turn K _).trans (start_turn K _)

theorem exit_free (a : Marks r x) : ¬blocked (r := r) (x := x) (exitD a) := by
  have m := K.marked _ a.property
  apply unblocked K
  · rw [show faceSize r (exitD a) = outerB (edgeMate a) by
          change faceSize r (r (r a.val)) = faceSize r (b (r := r) a.val.symm).symm
          rw [size_turn,show b (r := r) a.val.symm = r a.val from step_symm a.val]]
    exact (outer_sizes K (edgeMate a)).1
  · rw [←size_turn]
    have back : r (exitD a) = (c (r := r) a.val).symm :=
      r.injective ((rot_four K a _ Equiv.Perm.SameCycle.rfl).trans (lap _ m.1).symm)
    rw [back]; exact (outer_sizes K a).2

theorem exit_good (a : Marks r x) : kept j (exitD a) ↔ rightSide K a = j := by
  have eq := (lateral_exit K a (exitD a) (exit_src K a) (exit_free K a)).2
  exact ⟨fun h => Subtype.ext (eq.symm.trans h),fun h => eq.trans (congrArg Subtype.val h)⟩

def exchange (d : G.Dart) : G.Dart :=
  if h : ∃ a : Marks r x, exitD a = d then exitD (tipMate h.choose) else d

omit K in
theorem exchange_exit (a : Marks r x) : exchange (r := r) (x := x) (exitD a) = exitD (tipMate a) := by
  have h : ∃ z : Marks r x, exitD z = exitD a := ⟨a,rfl⟩
  have id : h.choose = a := Subtype.ext (r.injective (r.injective h.choose_spec))
  rw [exchange,dif_pos h,id]

theorem source_exit (d : G.Dart) (hw : inside (r := r) (x := x) d.fst) (hb : ¬blocked (r := r) (x := x) d) :
    ∃ a : Marks r x, exitD a = d := by
  obtain ⟨a,h|h⟩ := strip_vertex_cases K _ hw
  · exact ⟨a,(lateral_exit K a d h hb).1.symm⟩
  · exact (hb (pinch_closed K a d h)).elim

theorem exchange_spec (d : G.Dart) (hb : ¬blocked (r := r) (x := x) d) :
    (exchange (r := r) (x := x) d).fst = lateralSwap (r := r) (x := x) d.fst ∧
    ¬blocked (r := r) (x := x) (exchange (r := r) (x := x) d) := by
  by_cases hw : inside (r := r) (x := x) d.fst
  · obtain ⟨a,rfl⟩ := source_exit K d hw hb
    rw [exchange_exit,exit_src K,exit_src K,swap_mark K]
    exact ⟨rfl,exit_free K _⟩
  · have miss : ¬∃ a : Marks r x, exitD a = d := by
      rintro ⟨a,rfl⟩; exact hw ((exit_src K a).symm ▸ mark_vertex a)
    rw [exchange,dif_neg miss,swap_off _ hw]
    exact ⟨rfl,hb⟩

theorem exchange_twice (d : G.Dart) : exchange (r := r) (x := x) (exchange (r := r) (x := x) d) = d := by
  by_cases h : ∃ a : Marks r x, exitD a = d
  · obtain ⟨a,rfl⟩ := h; rw [exchange_exit,exchange_exit,mate_tip K]
  · simp [exchange,h]

theorem exchange_side (d : G.Dart) (hw : inside (r := r) (x := x) d.fst) (hb : ¬blocked (r := r) (x := x) d) :
    kept j (exchange (r := r) (x := x) d) ↔ ¬kept j d := by
  obtain ⟨a,rfl⟩ := source_exit K d hw hb
  rw [exchange_exit,exit_good K,exit_good K,swap_side K]

theorem interior_good (v : Fin n) (hw : ¬inside (r := r) (x := x) v)
    (h : ∃ d : G.Dart, d.fst = v ∧ kept j d) (d : G.Dart) (hs : d.fst = v) : kept j d := by
  obtain ⟨s,atCorner,_⟩ := vertex_region r K.rot K.degree (chainMarks r x) K.marked
  obtain ⟨e,he,hh⟩ := h
  exact (atCorner ⟨v,hw⟩ d hs).symm.trans ((atCorner ⟨v,hw⟩ e he).trans hh)

abbrev Chart := (v : Vertex j) × {d : G.Dart // d.fst = v.val.2}

def chartDart (z : Raw j) : Chart j := by
  let d := z.val.2
  refine ⟨origin K j z,⟨if z.val.1 then exchange (r := r) (x := x) d else d,?_⟩⟩
  change _ = (if z.val.1 then lateralSwap (r := r) (x := x) d.fst else d.fst)
  split
  · rename_i ht
    have hb : ¬blocked (r := r) (x := x) d := by
      intro h
      have hm : z.val.1 = false := by simpa only [d,if_pos h] using (show if blocked (r := r) (x := x) d then z.val.1 = false else kept j d from z.property)
      simp [hm] at ht
    exact (exchange_spec K d hb).1
  · rfl

set_option maxHeartbeats 1200000 in
theorem chart_bij : Function.Bijective (chartDart K j) := by
  constructor
  · intro u v eq
    have src := congrArg Sigma.fst eq
    have ray := congrArg (fun c : Chart j => c.2.val) eq
    obtain ⟨⟨i,d⟩,hd⟩ := u; obtain ⟨⟨k,e⟩,he⟩ := v
    change (if i then exchange (r := r) (x := x) d else d) = (if k then exchange (r := r) (x := x) e else e) at ray
    have orig := congrArg (fun v : Vertex j => v.val.1) src
    change (if inside (r := r) (x := x) d.fst then false else i) = (if inside (r := r) (x := x) e.fst then false else k) at orig
    have mixed (u v : G.Dart) (hu : if blocked (r := r) (x := x) u then false = false else kept j u)
        (hv : if blocked (r := r) (x := x) v then true = false else kept j v)
        (hh : u = exchange (r := r) (x := x) v) (hs : (if inside (r := r) (x := x) u.fst then false else false) =
          (if inside (r := r) (x := x) v.fst then false else true)) : False := by
      subst u
      have nb : ¬blocked (r := r) (x := x) v := by intro h; rw [if_pos h] at hv; contradiction
      have w : inside (r := r) (x := x) v.fst := by by_contra h; simp [h] at hs
      exact ((exchange_side K j v w nb).1 (by simpa only [if_neg (exchange_spec K v nb).2] using hu))
        (by simpa only [if_neg nb] using hv)
    cases i <;> cases k
    · exact Subtype.ext (Prod.ext rfl ray)
    · exact (mixed d e hd he ray orig).elim
    · exact (mixed e d he hd ray.symm orig.symm).elim
    · exact Subtype.ext (Prod.ext rfl (Function.Involutive.injective (exchange_twice K) ray))
  · rintro ⟨⟨⟨tag,v⟩,hv⟩,⟨d,hs⟩⟩
    change d.fst = v at hs
    subst v
    have extChart {u v : Chart j} (h : u.1.val = v.1.val) (eq : u.2.val = v.2.val) : u = v := by
      obtain ⟨a,i⟩ := u; obtain ⟨b,k⟩ := v
      have ab : a = b := Subtype.ext h
      subst b; exact congrArg (Sigma.mk a) (Subtype.ext eq)
    by_cases hw : inside (r := r) (x := x) d.fst
    · have ht : tag = false := by simpa only [if_pos hw] using hv
      subst tag
      by_cases use : blocked (r := r) (x := x) d ∨ kept j d
      · have ok : if blocked (r := r) (x := x) d then false = false else kept j d := by split <;> tauto
        exact ⟨⟨(false,d),ok⟩,extChart (Prod.ext (if_pos hw) rfl) rfl⟩
      · let e := exchange (r := r) (x := x) d
        have nb : ¬blocked (r := r) (x := x) d := fun h => use (Or.inl h)
        have spec := exchange_spec K d nb
        have good := (exchange_side K j d hw nb).2 (fun h => use (Or.inr h))
        have ok : if blocked (r := r) (x := x) e then true = false else kept j e := by rw [if_neg spec.2]; exact good
        have w : inside (r := r) (x := x) e.fst := spec.1 ▸ (swap_mem K _).2 hw
        refine ⟨⟨(true,e),ok⟩,extChart (Prod.ext (if_pos w) ?_) (exchange_twice K d)⟩
        exact (congrArg lateralSwap spec.1).trans (swap_involutive K _)
    · have hd : kept j d := interior_good K j _ hw (by simpa only [if_neg hw] using hv) d rfl
      have nb : ¬blocked (r := r) (x := x) d := hw ∘ blocked_ends K d
      have ok : if blocked (r := r) (x := x) d then tag = false else kept j d := by rw [if_neg nb]; exact hd
      have fixed : exchange (r := r) (x := x) d = d := by
        apply dif_neg; rintro ⟨a,rfl⟩; exact hw ((exit_src K a).symm ▸ mark_vertex a)
      refine ⟨⟨(tag,d),ok⟩,extChart (Prod.ext (if_neg hw) ?_) ?_⟩
      · cases tag <;> first | exact swap_off _ hw | rfl
      · cases tag <;> first | exact fixed | rfl

def chartEquiv := Equiv.ofBijective (chartDart K j) (chart_bij K j)

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
abbrev triangle (d : G.Dart) := stripCorner r (chainMarks r x) d

include K in
theorem blocked_iff (d : G.Dart) : blocked (r := r) (x := x) d ↔ triangle (r := r) (x := x) d ∨ triangle (r := r) (x := x) d.symm := by
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
    have star : triangle (r := r) (x := x) z := by
      obtain ⟨a,ha,u|u|u⟩ := split_chain r hz <;> rw [u]
      · exact mark_strip ⟨a,ha⟩
      · exact b_strip ⟨a,ha⟩
      · exact c_strip ⟨a,ha⟩
    rcases (G.dart_edge_eq_iff z d).mp (congrArg Subtype.val eq) with u|u
    · exact Or.inl (u ▸ star)
    · exact Or.inr (u ▸ star)
  · rintro (h|h)
    · exact barrier_strip K d h
    · exact (blocked_flip d).1 (barrier_strip K _ h)

def baseDart (d : G.Dart) (h : blocked (r := r) (x := x) d ∨ kept j d) : Raw j :=
  ⟨(false,d),by split <;> tauto⟩

def mirrorDart (d : G.Dart) (h : kept j d) : Raw j :=
  if hb : blocked (r := r) (x := x) d then
    let z : Rim r x := ⟨d.symm,((blocked_iff K d).1 hb).resolve_left (disk_not_strip j d h),
      by rw [SimpleGraph.Dart.symm_symm]; exact disk_not_strip j d h⟩
    let g := glide K z
    baseDart j g.val.symm (Or.inl ((blocked_flip g.val).2 (barrier_strip K _ g.property.1)))
  else ⟨(true,d.symm),by rw [if_neg (hb ∘ (blocked_flip _).1)]; exact (kept_flip j _ hb).2 h⟩

theorem mirror_free (d : G.Dart) (h : kept j d) (nb : ¬ blocked (r := r) (x := x) d) :
    (mirrorDart K j d h).val = (true,d.symm) := by simp [mirrorDart,nb]

theorem mirror_rim (z : Rim r x) (h : kept j z.val.symm) :
    (mirrorDart K j z.val.symm h).val = (false,(glide K z).val.symm) := by
  have hb := (blocked_flip z.val).2 (barrier_strip K _ z.property.1)
  simp only [mirrorDart,dif_pos hb,baseDart]
  apply Prod.ext rfl
  apply congrArg SimpleGraph.Dart.symm
  apply congrArg (fun z : Rim r x => (glide K z).val)
  exact Subtype.ext z.val.symm_symm

def fromCorner : CopiedCorners (triangle (r := r) (x := x)) (kept j) → Raw j
  | .inl d => baseDart j d.val (Or.inl (barrier_strip K _ d.property))
  | .inr (false,d) => baseDart j d.val (Or.inr d.property)
  | .inr (true,d) => mirrorDart K j d.val d.property

def toCorner (z : Raw j) : CopiedCorners (triangle (r := r) (x := x)) (kept j) := by
  obtain ⟨⟨mirror,d⟩,hd⟩ := z
  cases mirror
  · by_cases t : triangle (r := r) (x := x) d
    · exact .inl ⟨d,t⟩
    · by_cases good : kept j d
      · exact .inr (false,⟨d,good⟩)
      · have hb : blocked (r := r) (x := x) d := by by_contra h; exact good (by simpa only [if_neg h] using hd)
        let u : Rim r x := ⟨d.symm,((blocked_iff K d).1 hb).resolve_left t,by rwa [SimpleGraph.Dart.symm_symm]⟩
        exact .inr (true,⟨(glide K u).val.symm,(glide_sides K j u).2 (by simpa [u] using good)⟩)
  · have hb : ¬ blocked (r := r) (x := x) d := by intro h; change (if _ then true = false else _) at hd; rw [if_pos h] at hd; contradiction
    exact .inr (true,⟨d.symm,(kept_flip j _ hb).2 (by simpa only [if_neg hb] using hd)⟩)

theorem corner_bij : Function.Bijective (fromCorner K j) := by
  have left : Function.LeftInverse (toCorner K j) (fromCorner K j) := by
    rintro (⟨d,t⟩|⟨m,d,gd⟩)
    · simp [toCorner,fromCorner,baseDart,t]
    · cases m
      · simp [toCorner,fromCorner,baseDart,gd,disk_not_strip j _ gd]
      · by_cases hb : blocked (r := r) (x := x) d
        · let u : Rim r x := ⟨d.symm,((blocked_iff K d).1 hb).resolve_left (disk_not_strip j _ gd),
            by rw [SimpleGraph.Dart.symm_symm]; exact disk_not_strip j _ gd⟩
          let g := glide K u
          have ug : kept j u.val.symm := by simpa only [u,SimpleGraph.Dart.symm_symm] using gd
          have ng : ¬ kept j g.val.symm := fun h => (glide_sides K j u).1 h ug
          have raw : fromCorner K j (.inr (true,⟨d,gd⟩)) =
              baseDart j g.val.symm (Or.inl ((blocked_flip _).2 (barrier_strip K _ g.property.1))) := by
            apply Subtype.ext
            change (mirrorDart K j d gd).val = (false,(glide K u).val.symm)
            simpa only [u,SimpleGraph.Dart.symm_symm] using mirror_rim K j u ug
          rw [raw]
          change toCorner K j ⟨(false,g.val.symm),_⟩ = _
          unfold toCorner
          dsimp only
          split
          · rename_i h; exact (g.property.2 h).elim
          apply congrArg Sum.inr
          refine Prod.ext (by rfl) (Subtype.ext ?_)
          change (glide K ⟨g.val.symm.symm,_⟩).val.symm = d
          calc
            _ = (glide K g).val.symm := congrArg (fun t : Rim r x => (glide K t).val.symm) (Subtype.ext g.val.symm_symm)
            _ = u.val.symm := congrArg (fun t : Rim r x => t.val.symm) (glide_involutive K u)
            _ = d := d.symm_symm
        · have h := (kept_flip j _ hb).2 gd
          let z : Raw j := ⟨(true,d.symm),by rw [if_neg (hb ∘ (blocked_flip _).1)]; exact h⟩
          have eq : fromCorner K j (.inr (true,⟨d,gd⟩)) = z := Subtype.ext (mirror_free K j d gd hb)
          rw [eq]; apply congrArg Sum.inr; apply Prod.ext rfl; exact Subtype.ext d.symm_symm
  have right : Function.RightInverse (toCorner K j) (fromCorner K j) := by
    rintro ⟨⟨m,d⟩,hd⟩
    apply Subtype.ext
    cases m
    · by_cases t : triangle (r := r) (x := x) d
      · simp [toCorner,t,fromCorner,baseDart]
      · by_cases gd : kept j d
        · simp [toCorner,t,gd,fromCorner,baseDart]
        · have hb : blocked (r := r) (x := x) d := by by_contra no; exact gd (by simpa only [if_neg no] using hd)
          let u : Rim r x := ⟨d.symm,((blocked_iff K d).1 hb).resolve_left t,by rwa [SimpleGraph.Dart.symm_symm]⟩
          let g := glide K u
          have gg : kept j g.val.symm := (glide_sides K j u).2 (by simpa only [u,SimpleGraph.Dart.symm_symm] using gd)
          change (fromCorner K j (toCorner K j _)).val = _
          simp only [toCorner,dif_neg t,dif_neg gd,fromCorner]
          exact (mirror_rim K j g gg).trans (Prod.ext rfl
            ((congrArg (fun z : Rim r x => z.val.symm) (glide_involutive K u)).trans d.symm_symm))
    · have hb : ¬blocked (r := r) (x := x) d := by
        intro h; change (if _ then true = false else _) at hd; rw [if_pos h] at hd; contradiction
      simp [toCorner,fromCorner,mirrorDart,mt (blocked_flip d).1 hb]
  exact ⟨left.injective,right.surjective⟩

def doubleToRaw : DoubleDart r (chainMarks r x) j ≃ Raw j :=
  (copiedView r _ j K.rot K.degree K.marked).trans (Equiv.ofBijective _ (corner_bij K j))

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
def code (u : Bool × G.Dart) : Bool × G.Dart :=
  (if inside (r := r) (x := x) u.2.fst then false else u.1, if u.1 then exchange (r := r) (x := x) u.2 else u.2)

def turn (u : Bool × G.Dart) : Bool × G.Dart := (u.1,if u.1 then r.symm u.2 else r u.2)

def flipD (u : Bool × G.Dart) := (u.1,u.2.symm)

theorem code_base (d : G.Dart) : code (r := r) (x := x) (false,d) = (false,d) := by simp [code]

include K
theorem code_exit (a : Marks r x) : code (r := r) (x := x) (true,exitD a) = (false,exitD (tipMate a)) := by
  have h : inside (r := r) (x := x) (exitD a).fst := (exit_src K a).symm ▸ mark_vertex a
  simp only [code,if_pos h,if_true,exchange_exit]

theorem code_off (d : G.Dart) (hw : ¬inside (r := r) (x := x) d.fst) :
    code (r := r) (x := x) (true,d) = (true,d) := by
  have no : ¬∃ a : Marks r x, exitD a = d := by
    rintro ⟨a,rfl⟩; exact hw ((exit_src K a).symm ▸ mark_vertex a)
  simp only [code,if_neg hw,if_true,exchange,dif_neg no]

theorem rev_c (a : Marks r x) : (c (r := r) a.val).symm = r (exitD a) :=
  r.injective ((lap _ (K.marked _ a.property).1).trans (rot_four K a _ Equiv.Perm.SameCycle.rfl).symm)

theorem turn_c (a : Marks r x) : r (c (r := r) a.val) = (b (r := r) (tipMate a).val).symm :=
  (r.injective (tip_turn K a)).symm

theorem mirror_out_rim (q : Bool × Marks r x) (h : kept j (rimDart K q).val.symm) :
    code (r := r) (x := x) (mirrorDart K j (rimDart K q).val.symm h).val =
    (false,(rimDart K (glideCoords q)).val.symm) := by rw [mirror_rim,code_base,glide_rim]

theorem mirror_in_rim (q : Bool × Marks r x) (h : kept j (rimDart K q).val.symm) :
    code (r := r) (x := x) (flipD (mirrorDart K j (rimDart K q).val.symm h).val) =
    (false,(rimDart K (glideCoords q)).val) := by
  rw [mirror_rim,glide_rim]; simp only [flipD,SimpleGraph.Dart.symm_symm,code_base]

omit K in
theorem kept_turn (d : G.Dart) : kept j (r d) ↔ kept j d.symm :=
  iff_of_eq (congrArg (fun f => regionOf r (chainMarks r x) f = j.val) (face_turn d))

theorem mirror_turn (a : G.Dart) (h : kept j a.symm) :
    code (r := r) (x := x) (mirrorDart K j a.symm h).val =
      turn (r := r) (code (r := r) (x := x) (flipD (mirrorDart K j (r a) ((kept_turn j a).2 h)).val)) := by
  let P (a : G.Dart) := ∀ h : kept j a.symm, code (r := r) (x := x) (mirrorDart K j a.symm h).val =
      turn (r := r) (code (r := r) (x := x) (flipD (mirrorDart K j (r a) ((kept_turn j a).2 h)).val))
  have bc (z : Marks r x) : P (b (r := r) z.val) := by
    intro good
    let w := edgeMate z
    let t := tipMate w
    have id : b (r := r) z.val = r w.val := rfl
    have ho := mirror_out_rim K j (false,z) good
    have hi : kept j (exitD w) := (kept_turn j _).2 good
    change _ = turn (r := r) (code (r := r) (x := x) (flipD (mirrorDart K j (exitD w) hi).val))
    erw [ho,mirror_free K j _ _ (exit_free K w)]
    simp only [flipD,SimpleGraph.Dart.symm_symm,code_exit K,turn,Bool.false_eq_true,if_false,Prod.mk.injEq,true_and]
    exact rev_c K t
  have cc (z : Marks r x) : P (c (r := r) z.val) := by
    intro good
    have ho := mirror_out_rim K j (true,z) good
    let w := tipMate z
    have eq := turn_c K z
    change _ = turn (r := r) (code (r := r) (x := x) (flipD (mirrorDart K j (r (c (r := r) z.val)) _).val))
    erw [ho]
    generalize_proofs h'
    revert h'; rw [eq]; intro h'
    have hi := mirror_in_rim K j (false,w) h'
    erw [hi]
    change (false,(b (r := r) (edgeMate w).val).symm) = (false,r (c (r := r) (tipMate (edgeMate w)).val))
    rw [turn_c K,mate_tip K]
  have ec (z : Marks r x) : P (exitD z) := by
    intro good
    have nb := mt (blocked_flip _).1 (exit_free K z)
    rw [mirror_free K j _ _ nb]
    simp only [SimpleGraph.Dart.symm_symm,code_exit K]
    generalize_proofs h'
    revert h'; rw [←rev_c K z]; intro h'
    erw [mirror_in_rim K j (true,z) h']
    change (false,exitD (tipMate z)) = (false,r (b (r := r) (edgeMate (tipMate z)).val))
    exact congrArg (fun d : G.Dart => (false,r d)) (step_symm (tipMate z).val).symm
  by_cases hw : inside (r := r) (x := x) a.fst
  · obtain ⟨z,atZ|atZ⟩ := strip_vertex_cases K _ hw
    · rcases lateral_star K z a atZ with eq|eq|eq|eq
      · subst a; exact (disk_not_strip j _ h (mark_strip (edgeMate z))).elim
      · subst a; exact bc (edgeMate z) h
      · subst a; exact ec z h
      · subst a; rw [SimpleGraph.Dart.symm_symm] at h
        exact (disk_not_strip j _ h (c_strip z)).elim
    · rcases tip_star K z a atZ with eq|eq|eq|eq
      · subst a; exact cc z h
      · subst a; rw [SimpleGraph.Dart.symm_symm] at h; exact (disk_not_strip j _ h (b_strip (tipMate z))).elim
      · subst a; exact cc (tipMate z) h
      · subst a; rw [SimpleGraph.Dart.symm_symm] at h; exact (disk_not_strip j _ h (b_strip z)).elim
  · have wa : ¬inside (r := r) (x := x) (r a).fst := start_turn K a ▸ hw
    have na : ¬blocked (r := r) (x := x) a := hw ∘ blocked_ends K a
    rw [mirror_free K j _ _ (na ∘ (blocked_flip _).1),mirror_free K j _ _ (wa ∘ blocked_ends K (r a))]
    simp only [SimpleGraph.Dart.symm_symm,flipD,code_off K _ hw,code_off K _ wa,turn,if_true,r.symm_apply_apply]

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
theorem step_code (d : DoubleDart r (chainMarks r x) j) :
    code (r := r) (x := x) (doubleToRaw K j (doubleSuccessor r _ j d)).val =
    turn (r := r) (code (r := r) (x := x) (flipD (doubleToRaw K j d).val)) := by
  obtain ⟨u|⟨tag,u⟩,⟨d,hd⟩⟩ := d
  · change code (r := r) (x := x) (false,p (r := r) d) = turn (r := r) (code (r := r) (x := x) (false,d.symm))
    rw [code_base,code_base]; rfl
  · cases tag
    · change code (r := r) (x := x) (false,p (r := r) d) = turn (r := r) (code (r := r) (x := x) (false,d.symm))
      rw [code_base,code_base]; rfl
    · have good : kept j d := (congrArg (regionOf r _) hd).trans u.property
      have good' := (kept_turn j (r.symm d)).1 (by rwa [r.apply_symm_apply])
      have h := mirror_turn K j (r.symm d) good'
      simp only [r.apply_symm_apply] at h
      exact h

def lens (u : Bool × G.Dart) := if u.1 then faceSize r u.2.symm else faceSize r u.2

theorem mirror_length (d : G.Dart) (gd : kept j d) :
    lens (r := r) (code (r := r) (x := x) (mirrorDart K j d gd).val) = faceSize r d := by
  by_cases hb : blocked (r := r) (x := x) d
  · let z : Rim r x := ⟨d.symm,((blocked_iff K d).1 hb).resolve_left (disk_not_strip j _ gd),
        by rw [SimpleGraph.Dart.symm_symm]; exact disk_not_strip j _ gd⟩
    have h : kept j z.val.symm := by simpa only [z,SimpleGraph.Dart.symm_symm] using gd
    have eq := mirror_rim K j z h
    have zz : z.val.symm = d := d.symm_symm
    have eq' : (mirrorDart K j d gd).val = (false,(glide K z).val.symm) := by simpa only [z,SimpleGraph.Dart.symm_symm] using eq
    rw [eq',code_base]
    exact (glide_length K z).trans (congrArg (faceSize r) zz)
  · rw [mirror_free K j _ _ hb]
    by_cases hw : inside (r := r) (x := x) d.symm.fst
    · obtain ⟨a,eq⟩ := source_exit K d.symm hw (hb ∘ (blocked_flip _).1)
      have repr : d = (exitD a).symm := d.symm_symm.symm.trans (congrArg SimpleGraph.Dart.symm eq.symm)
      rw [←eq,code_exit K,repr]
      change faceSize r (r (r (tipMate a).val)) = faceSize r (exitD a).symm
      have one : faceSize r (r (r (tipMate a).val)) = outerB (edgeMate (tipMate a)) := by
        rw [size_turn]; exact congrArg (fun d : G.Dart => faceSize r d.symm) (step_symm (tipMate a).val).symm
      have two : faceSize r (exitD a).symm = outerC a := (size_turn (exitD a)).symm.trans (congrArg (faceSize r) (rev_c K a).symm)
      rw [one,two,edge_length K,←tip_length K (tipMate a),mate_tip K]
    · rw [code_off K _ hw]
      exact congrArg (faceSize r) d.symm_symm

theorem source_length (d : DoubleDart r (chainMarks r x) j) :
    lens (r := r) (code (r := r) (x := x) (doubleToRaw K j d).val) = faceSize r d.2.val := by
  obtain ⟨u|⟨tag,u⟩,⟨d,hd⟩⟩ := d
  · change lens (r := r) (code (r := r) (x := x) (false,d)) = _
    rw [code_base]; rfl
  · cases tag
    · change lens (r := r) (code (r := r) (x := x) (false,d)) = _
      rw [code_base]; rfl
    · exact mirror_length K j d ((congrArg (regionOf r _) hd).trans u.property)

def chartKey (v : Chart j) : Bool × G.Dart := (v.1.val.1,v.2.val)

theorem chartKey_inj : Function.Injective (chartKey j) := by
  rintro ⟨v,d⟩ ⟨w,e⟩ eq
  have ray : d.val = e.val := congrArg Prod.snd eq
  have vw : v = w := Subtype.ext (Prod.ext (congrArg (fun t : Bool × G.Dart => t.1) eq) (d.property.symm.trans
    ((congrArg (fun z : G.Dart => z.fst) ray).trans e.property)))
  subst w; exact congrArg (Sigma.mk v) (Subtype.ext ray)

def baseTurn (v : Vertex j) : Equiv.Perm {d : G.Dart // d.fst = v.val.2} :=
  r.subtypePerm (fun _ => by rw [start_turn K])

def vertexTurn (v : Vertex j) := if v.val.1 then (baseTurn K j v)⁻¹ else baseTurn K j v

def chartTurn : Equiv.Perm (Chart j) := Equiv.sigmaCongrRight (vertexTurn K j)

theorem chart_turn_key (z : Chart j) : chartKey j (chartTurn K j z) = turn (r := r) (chartKey j z) := by
  obtain ⟨⟨⟨m,v⟩,hv⟩,d⟩ := z
  cases m <;> rfl

theorem chart_cycles (a b : Chart j) : (chartTurn K j).SameCycle a b ↔ a.1 = b.1 := by
  have step (v : Vertex j) (d : {d : G.Dart // d.fst = v.val.2}) (m : ℕ) :
      (chartTurn K j ^ m) ⟨v,d⟩ = ⟨v,(vertexTurn K j v ^ m) d⟩ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,ih]; rfl
  obtain ⟨v,d⟩ := a; obtain ⟨w,e⟩ := b
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h.exists_nat_pow_eq
    rw [step] at hm; change v = w; exact congrArg (fun z : Chart j => z.1) hm
  · intro h; change v = w at h; subst w
    have base : (baseTurn K j v).SameCycle d e := Equiv.Perm.sameCycle_subtypePerm.2 ((K.rot _ _).2 (d.property.trans e.property.symm))
    have same : (vertexTurn K j v).SameCycle d e := by unfold vertexTurn; split; exact Equiv.Perm.sameCycle_inv.2 base; exact base
    obtain ⟨m,hm⟩ := same.exists_nat_pow_eq
    exact ⟨(m : ℤ),by rw [zpow_natCast,step,hm]⟩

theorem chart_step (d : DoubleDart r (chainMarks r x) j) :
    chartEquiv K j (doubleToRaw K j (doubleSuccessor r _ j d)) =
      chartTurn K j (chartEquiv K j (rawRev j (doubleToRaw K j d))) :=
  chartKey_inj j ((step_code K j d).trans (chart_turn_key K j (chartEquiv K j (rawRev j (doubleToRaw K j d)))).symm)

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
def interiorSet := (vertices r (chainMarks r x))ᶜ.filter fun v => ∃ d : G.Dart, d.fst = v ∧ kept j d

theorem num_vertices : Nat.card (Vertex j) = (vertices r (chainMarks r x)).card + 2*(interiorSet j).card := by
  let W := vertices r (chainMarks r x)
  let f : W ⊕ (Bool × ↥(interiorSet j)) → Vertex j
    | .inl v => ⟨(false,v.val),if_pos v.property ▸ rfl⟩
    | .inr (tag,v) => ⟨(tag,v.val),by
      have h := Finset.mem_filter.mp v.property
      simpa only [if_neg (Finset.mem_compl.mp h.1)] using h.2⟩
  have inj : Function.Injective f := by
    rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h
    all_goals have v := congrArg (fun z : Vertex _ => z.val.2) h
    · exact congrArg Sum.inl (Subtype.ext v)
    · change a.val = b.val at v
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp b.property).1 (v ▸ a.property)).elim
    · change a.val = b.val at v
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp a.property).1 (v.symm ▸ b.property)).elim
    · exact congrArg Sum.inr (Prod.ext (congrArg (fun z : Vertex _ => z.val.1) h) (Subtype.ext v))
  have surj : Function.Surjective f := by
    rintro ⟨⟨tag,v⟩,hv⟩
    change (if v ∈ W then tag = false else ∃ d : G.Dart, d.fst = v ∧ kept j d) at hv
    by_cases hw : v ∈ W
    · have ht : tag = false := by simpa only [if_pos hw] using hv
      subst tag; exact ⟨.inl ⟨v,hw⟩,rfl⟩
    · exact ⟨.inr (tag,⟨v,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,by simpa only [if_neg hw] using hv⟩⟩),rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)]
  simp [W]

set_option maxRecDepth 4096 in
theorem choose_large {G : SimpleGraph (Fin 209)} {r : Equiv.Perm G.Dart} {x : G.Dart} (K : Strip r x) :
    ∃ j : exterior r (chainMarks r x), 210 ≤ Nat.card (Vertex j) := by
  let S := chainMarks r x
  let W := vertices r S
  have : Finite (exterior r S) := by unfold exterior; infer_instance
  let _ := Fintype.ofFinite (exterior r S)
  have two : (Finset.univ : Finset (exterior r S)).card = 2 := by
    rw [Finset.card_univ,←Nat.card_eq_fintype_card]; exact two_exterior_regions r K.conn K.rot K.degree K.size K.euler x K.marked
  obtain ⟨a,b,ab,all⟩ := Finset.card_eq_two.mp two
  obtain ⟨side,atCorner,_⟩ := vertex_region r K.rot K.degree S K.marked
  have dart (v) : ∃ d : G.Dart, d.fst = v := by
    have pos : 0 < Nat.card (G.neighborSet v) := by have := K.degree v; omega
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨G.dartOfNeighborSet v w,rfl⟩
  have mem (j : exterior r S) (v : Fin 209) : v ∈ interiorSet j ↔ ∃ h : v ∉ W, side ⟨v,h⟩ = j := by
    constructor
    · intro h
      obtain ⟨hw,d,hd,good⟩ := Finset.mem_filter.mp h
      exact ⟨Finset.mem_compl.mp hw,Subtype.ext ((atCorner _ d hd).trans good)⟩
    · rintro ⟨hw,eq⟩
      obtain ⟨d,hd⟩ := dart v
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,d,hd,(atCorner ⟨v,hw⟩ d hd).symm.trans (congrArg Subtype.val eq)⟩
  have dis : Disjoint (interiorSet a) (interiorSet b) := by
    apply Finset.disjoint_left.mpr
    intro v va vb
    obtain ⟨_,ha⟩ := (mem _ _).1 va
    obtain ⟨_,hb⟩ := (mem _ _).1 vb
    exact ab (ha.symm.trans hb)
  have cover : interiorSet a ∪ interiorSet b = Wᶜ := by
    ext v
    rw [Finset.mem_union,mem,mem,Finset.mem_compl]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hw
      have h := Finset.mem_univ (side ⟨v,hw⟩)
      rw [all,Finset.mem_insert,Finset.mem_singleton] at h
      exact h.imp (⟨hw,·⟩) (⟨hw,·⟩)
  have init : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
  have bound := doubled_vertex_bound r K.rot K.size K.degree S ⟨x,init⟩ K.marked
    (fun d h => (edgeMate (⟨d,h⟩ : Marks r x)).property) (fun d h => (tipMate (⟨d,h⟩ : Marks r x)).property)
    _ _ dis cover
  change 210 ≤ W.card + 2 * max (interiorSet a).card (interiorSet b).card at bound
  by_cases le : (interiorSet a).card ≤ (interiorSet b).card
  · exact ⟨b,by rw [num_vertices]; simpa only [max_eq_right le] using bound⟩
  · exact ⟨a,by rw [num_vertices]; simpa only [max_eq_left (le_of_not_ge le)] using bound⟩

include K in
theorem disk_count : Nat.card (Vertex j) + Nat.card (Quot (doubleSuccessor r (chainMarks r x) j).SameCycle) =
    (barrier r (chainMarks r x)).card + 2*(diskEdges (leftFace r) (rightFace r) (barrier r (chainMarks r x)) j.val).card + 2 := by
  let S := chainMarks r x
  obtain ⟨s,atCorner,h⟩ := double_euler r K.conn K.rot K.degree K.size K.euler x K.marked
  have eq : (Finset.univ.filter fun v => ∃ h : v ∉ vertices r S, s ⟨v,h⟩ = j) = interiorSet j := by
    ext v
    constructor
    · intro hv
      obtain ⟨hw,eq⟩ := (Finset.mem_filter.mp hv).2
      have pos : 0 < Nat.card (G.neighborSet v) := by have := K.degree v; omega
      obtain ⟨w⟩ := (Nat.card_pos_iff.mp pos).1
      let d := G.dartOfNeighborSet v w
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,d,rfl,(atCorner ⟨v,hw⟩ d rfl).symm.trans (congrArg Subtype.val eq)⟩
    · intro hv
      obtain ⟨hw,d,hd,eq⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp hw,Subtype.ext ((atCorner _ d hd).trans eq)⟩
  rw [num_vertices,←eq]; exact h j

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
abbrev retainedEdges := diskEdges (leftFace r) (rightFace r) (barrier r (chainMarks r x)) j.val

theorem retained_iff (d : G.Dart) : asEdge d ∈ retainedEdges j ↔ ¬blocked (r := r) (x := x) d ∧ kept j d := by
  let e := asEdge d
  have heq : asEdge (orient e) = e := Subtype.ext (orient_edge _)
  have eq := (G.dart_edge_eq_iff d (orient e)).mp (orient_edge e).symm
  change e ∈ _ ↔ _
  simp only [retainedEdges,diskEdges,Finset.mem_filter,Finset.mem_compl]
  refine and_congr_right fun hn => ?_
  change kept j (orient e) ↔ kept j d
  rcases eq with same|same
  · exact iff_of_eq (congrArg (kept j) same.symm)
  · have nb : ¬blocked (r := r) (x := x) (orient e) := fun h => hn (heq ▸ h)
    exact (kept_flip j _ nb).symm.trans (iff_of_eq (congrArg (kept j) same.symm))

def oldDir (i : Bool) (e : G.edgeSet) : G.Dart := if i then (orient e).symm else orient e

theorem old_edge (i : Bool) (e : G.edgeSet) : asEdge (oldDir i e) = e := by
  cases i
  · exact Subtype.ext (orient_edge _)
  · exact Subtype.ext ((orient e).edge_symm.trans (orient_edge e))

theorem old_inj {u v : Bool} {e f : G.edgeSet} (h : oldDir u e = oldDir v f) : u = v ∧ e = f := by
  have edges : e = f := (old_edge u e).symm.trans ((congrArg asEdge h).trans (old_edge v f))
  subst f
  cases u <;> cases v <;> first | exact ⟨rfl,rfl⟩ | exact ((orient e).symm_ne h).elim | exact ((orient e).symm_ne h.symm).elim

theorem raw_card : Nat.card (Raw j) = 2*((barrier r (chainMarks r x)).card + 2*(retainedEdges j).card) := by
  let B := barrier r (chainMarks r x)
  let A := retainedEdges j
  let f : Bool × (↥B ⊕ (Bool × ↥A)) → Raw j
    | (i,.inl e) => ⟨(false,oldDir i e),by
        have h : blocked (r := r) (x := x) (oldDir i e) := by unfold blocked; rw [old_edge]; exact e.property
        exact if_pos h ▸ rfl⟩
    | (i,.inr (tag,e)) => ⟨(tag,oldDir i e),by
        have h := (retained_iff j (oldDir i e)).1 (by rw [old_edge i e.val]; exact e.property)
        exact if_neg h.1 ▸ h.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,e|⟨k,e⟩⟩ ⟨j,f'|⟨l,f'⟩⟩ eq
    all_goals obtain ⟨ij,ef⟩ := old_inj (show oldDir i e.val = oldDir j f'.val from congrArg (fun z : Raw _ => z.val.2) eq)
    · exact Prod.ext ij (congrArg Sum.inl (Subtype.ext ef))
    · exact (Finset.mem_compl.mp (Finset.mem_filter.mp f'.property).1 (ef ▸ e.property)).elim
    · exact (Finset.mem_compl.mp (Finset.mem_filter.mp e.property).1 (ef.symm ▸ f'.property)).elim
    · exact Prod.ext ij (congrArg Sum.inr (Prod.ext (congrArg (fun z : Raw _ => z.val.1) eq) (Subtype.ext ef)))
  have onto : Function.Surjective f := by
    rintro ⟨⟨tag,d⟩,hd⟩
    let e := asEdge d
    have dir : ∃ i, oldDir i e = d := by
      rcases (G.dart_edge_eq_iff d (orient e)).mp (orient_edge e).symm with h|h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
    obtain ⟨i,hi⟩ := dir
    by_cases hb : blocked (r := r) (x := x) d
    · have ht : tag = false := by simpa only [if_pos hb] using hd
      exact ⟨(i,.inl ⟨e,hb⟩),Subtype.ext (Prod.ext ht.symm hi)⟩
    · have good : kept j d := by simpa only [if_neg hb] using hd
      exact ⟨(i,.inr (tag,⟨e,(retained_iff j _).2 ⟨hb,good⟩⟩)),Subtype.ext (Prod.ext rfl hi)⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)]
  simp [A,B]

theorem num_edges : Nat.card (graph K j).edgeSet = (barrier r (chainMarks r x)).card + 2*(retainedEdges j).card := by
  let H := graph K j
  have hh := H.dart_card_eq_twice_card_edges
  rw [H.edgeFinset_card,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,←Nat.card_congr (rawDartEquiv K j),raw_card] at hh
  change Nat.card H.edgeSet = _
  omega

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
def dartIso {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W} (i : A ≃g B) : A.Dart ≃ B.Dart where
  toFun d := ⟨(i d.fst,i d.snd),i.map_rel_iff.2 d.adj⟩
  invFun d := ⟨(i.symm d.fst,i.symm d.snd),i.symm.map_rel_iff.2 d.adj⟩
  left_inv _ := SimpleGraph.Dart.ext _ _ (Prod.ext (i.symm_apply_apply _) (i.symm_apply_apply _))
  right_inv _ := SimpleGraph.Dart.ext _ _ (Prod.ext (i.apply_symm_apply _) (i.apply_symm_apply _))

theorem cycle_transfer {A B : Type} [Finite A] [Finite B] (e : A ≃ B) (p : Equiv.Perm A) (q : Equiv.Perm B)
    (step : ∀ x, q (e x) = e (p x)) (a b : A) : q.SameCycle (e a) (e b) ↔ p.SameCycle a b := by
  have power (k : ℕ) : (q ^ k) (e a) = e ((p ^ k) a) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,ih,step]; rfl
  constructor
  · intro h; obtain ⟨k,eq⟩ := h.exists_nat_pow_eq
    exact ⟨(k : ℤ),by rw [zpow_natCast]; exact e.injective ((power _).symm.trans eq)⟩
  · intro h; obtain ⟨k,eq⟩ := h.exists_nat_pow_eq
    exact ⟨(k : ℤ),by rw [zpow_natCast,power,eq]⟩

theorem class_count {A B : Type} (e : A ≃ B) (p : Equiv.Perm A) (q : Equiv.Perm B)
    (h : ∀ a b, q.SameCycle (e a) (e b) ↔ p.SameCycle a b) :
    Nat.card (Quot q.SameCycle) = Nat.card (Quot p.SameCycle) := by
  let f : Quot p.SameCycle → Quot q.SameCycle := Quot.map e (fun _ _ hh => (h _ _).2 hh)
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · rintro ⟨a⟩ ⟨b⟩ eq
    exact Quot.sound ((h _ _).1 (Quotient.exact (s := Equiv.Perm.SameCycle.setoid q) eq))
  · rintro ⟨b⟩; exact ⟨Quot.mk _ (e.symm b),congrArg (Quot.mk _) (e.apply_symm_apply _)⟩

def starNeighbor {V : Type} (H : SimpleGraph V) (v : V) : {d : H.Dart // d.fst = v} ≃ H.neighborSet v where
  toFun d := ⟨d.val.snd,(congrArg (fun u => H.Adj u d.val.snd) d.property).mp d.val.adj⟩
  invFun w := ⟨H.dartOfNeighborSet v w,rfl⟩
  left_inv d := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.property.symm rfl))
  right_inv _ := rfl

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
variable {m : ℕ} {H : SimpleGraph (Fin m)} (I : graph K j ≃g H)
def net : Raw j ≃ H.Dart := (rawDartEquiv K j).trans (dartIso I)

def atlas : Chart j ≃ H.Dart := (chartEquiv K j).symm.trans (net K j I)

def field : Equiv.Perm H.Dart := (atlas K j I).symm.trans ((chartTurn K j).trans (atlas K j I))

def boundaryAtlas := (doubleToRaw K j).trans (net K j I)

theorem net_sym (d : Raw j) : net K j I (rawRev j d) = (net K j I d).symm := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (congrArg (fun e => I (origin K j e)) (rawRev_rev j d))

theorem atlas_at (v : Chart j) : (atlas K j I v).fst = I v.1 := by
  have eq := congrArg Sigma.fst ((chartEquiv K j).apply_symm_apply v)
  exact congrArg I eq

theorem field_at (v : Chart j) : field K j I (atlas K j I v) = atlas K j I (chartTurn K j v) := by
  simp [field]

theorem real_cycles (d e : H.Dart) : (field K j I).SameCycle d e ↔ d.fst = e.fst := by
  obtain ⟨v,rfl⟩ := (atlas K j I).surjective d
  obtain ⟨w,rfl⟩ := (atlas K j I).surjective e
  rw [cycle_transfer _ _ _ (field_at K j I),chart_cycles,atlas_at,atlas_at,I.injective.eq_iff]

theorem field_step (d : DoubleDart r (chainMarks r x) j) :
    faceSuccessor (field K j I) (boundaryAtlas K j I d) = boundaryAtlas K j I (doubleSuccessor r _ j d) := by
  change field K j I (net K j I (doubleToRaw K j d)).symm = _
  rw [←net_sym]
  have cancel (u : Raw j) : atlas K j I (chartEquiv K j u) = net K j I u :=
    congrArg (net K j I) ((chartEquiv K j).symm_apply_apply u)
  rw [←cancel,field_at,←chart_step,cancel]; rfl

theorem real_size (d : DoubleDart r (chainMarks r x) j) :
    faceSize (field K j I) (boundaryAtlas K j I d) = faceSize r d.2.val := by
  let f := boundaryAtlas K j I
  let p := doubleSuccessor r (chainMarks r x) j
  let q := faceSuccessor (field K j I)
  have cyc := cycle_transfer f p q (field_step K j I) d
  let e := f.subtypeEquiv (p := fun z => p.SameCycle d z) (q := fun z => q.SameCycle (f d) z) (fun z => (cyc z).symm)
  exact (Nat.card_congr e).symm.trans (double_face_size r _ j d)

theorem real_euler (hm : m = Nat.card (Vertex j)) :
    m + Nat.card (Quot (faceSuccessor (field K j I)).SameCycle) = Nat.card H.edgeSet + 2 := by
  conv_lhs => lhs; rw [hm]
  rw [class_count (boundaryAtlas K j I) (doubleSuccessor r _ j) _ (cycle_transfer _ _ _ (field_step K j I)),
      ←Nat.card_congr I.mapEdgeSet,num_edges]; exact disk_count K j

theorem net_length (v : Chart j) : faceSize (field K j I) (atlas K j I v) = lens (r := r) (chartKey j v) := by
  obtain ⟨z,rfl⟩ := (chartEquiv K j).surjective v
  obtain ⟨w,rfl⟩ := (doubleToRaw K j).surjective z
  have eq : atlas K j I ((chartEquiv K j) ((doubleToRaw K j) w)) = (boundaryAtlas K j I) w :=
    congrArg (net K j I) ((chartEquiv K j).symm_apply_apply _)
  rw [eq]; exact (real_size K j I w).trans (source_length K j w).symm

def fiberEquiv (v : Vertex j) : {d : G.Dart // d.fst = v.val.2} ≃ {d : H.Dart // d.fst = I v} := by
  let F (u : {d : G.Dart // d.fst = v.val.2}) : {d : H.Dart // d.fst = I v} :=
    ⟨atlas K j I ⟨v,u⟩,atlas_at K j I _⟩
  apply Equiv.ofBijective F
  constructor
  · intro a b hh
    exact (Sigma.mk.inj_iff.mp ((atlas K j I).injective (congrArg Subtype.val hh))).2.eq
  · rintro ⟨d,hd⟩
    obtain ⟨⟨w,e⟩,rfl⟩ := (atlas K j I).surjective d
    have eq : w = v := I.injective ((atlas_at K j I ⟨w,e⟩).symm.trans hd)
    subst w; exact ⟨e,rfl⟩

theorem degree_eq (v : Vertex j) : Nat.card (H.neighborSet (I v)) = Nat.card (G.neighborSet v.val.2) :=
  Nat.card_congr (((starNeighbor H _).symm.trans (fiberEquiv K j I v).symm).trans (starNeighbor G _))

theorem curvature_eq (v : Vertex j) : curvature (field K j I) (I v) = curvature r v.val.2 := by
  unfold curvature
  rw [degree_eq K j I]
  congr 1
  let fiber := fiberEquiv K j I v
  let f (u : H.Dart) := (faceSize (field K j I) u : ℚ)⁻¹
  let g (u : G.Dart) := (faceSize r u : ℚ)⁻¹
  have sum {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P] (s : A → ℚ) :
      (∑ a ∈ Finset.univ.filter P, s a) = ∑ a : {a // P a}, s a.val := by
    rw [←Finset.sum_subtype_eq_sum_filter]; simp
  change (∑ d ∈ Finset.univ.filter (fun d : H.Dart => d.fst = I v), f d) = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v.val.2), g d
  refine (sum (fun d : H.Dart => d.fst = I v) f).trans (?_ : _ = _)
  refine Eq.trans ?_ (sum (fun d : G.Dart => d.fst = v.val.2) g).symm
  rw [←Equiv.sum_comp fiber (fun d => f d.val)]
  let move := baseTurn K j v
  have lensAt (d : {d : G.Dart // d.fst = v.val.2}) :
      f (fiber d).val = if v.val.1 then g (move d).val else g d.val := by
    change (faceSize (field K j I) (atlas K j I ⟨v,d⟩) : ℚ)⁻¹ = _
    rw [net_length]
    change ((if v.val.1 then faceSize r d.val.symm else faceSize r d.val : ℕ) : ℚ)⁻¹ = _
    split
    · exact congrArg (fun k : ℕ => (k : ℚ)⁻¹) (size_turn d.val).symm
    · rfl
  simp_rw [lensAt]
  cases h : v.val.1
  · simp
  · simpa only [if_true] using (Equiv.sum_comp move (fun d => g d.val))

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
theorem connected : (graph K j).Connected := by
  let H := graph K j
  let S := chainMarks r x
  let W := vertices r S
  have hw : x.fst ∈ W := (connected_barrier r K.rot x K.marked).1
  let on (v : Fin n) (h : v ∈ W) : Vertex j := ⟨(false,v),by change if v ∈ W then _ else _; rw [if_pos h]⟩
  let root := H.connectedComponentMk (on x.fst hw)
  let colorW (v : Fin n) := if h : v ∈ W then H.connectedComponentMk (on v h) else root
  let a (e : barrier r S) := start e.val
  let b (e : barrier r S) := finish e.val
  have edge (z : Raw j) : H.connectedComponentMk (origin K j z) = H.connectedComponentMk (origin K j (rawRev j z)) :=
    SimpleGraph.ConnectedComponent.sound ((show H.Adj _ _ from ⟨z,rfl,rfl⟩).reachable)
  have eqW (e : barrier r S) : colorW (a e) = colorW (b e) := by
    let d := orient e.val
    have hb : blocked (r := r) (x := x) d := by
      change asEdge d ∈ barrier r S; rw [show asEdge d = e.val from Subtype.ext (orient_edge e.val)]; exact e.property
    have hs := blocked_ends K d hb
    have ht := blocked_ends K d.symm ((blocked_flip _).2 hb)
    let z : Raw j := ⟨(false,d),if_pos hb ▸ rfl⟩
    change colorW d.fst = colorW d.snd
    rw [show colorW d.fst = H.connectedComponentMk (on _ hs) from dif_pos hs,
        show colorW d.snd = H.connectedComponentMk (on _ ht) from dif_pos ht]
    convert edge z using 1 <;> apply congrArg H.connectedComponentMk <;> apply Subtype.ext
    · exact Prod.ext (if_pos hs).symm rfl
    · exact Prod.ext (if_pos ht).symm rfl
  let lift : Regions a b → H.ConnectedComponent := Quot.lift colorW (by rintro _ _ ⟨e,rfl,rfl⟩; exact eqW e)
  have allW (v) (h : v ∈ W) : H.connectedComponentMk (on v h) = root := by
    have eq := congrArg lift ((connected_barrier r K.rot x K.marked).2.2 v h)
    change colorW v = colorW x.fst at eq
    simpa only [colorW,dif_pos h,dif_pos hw,root] using eq
  let extV (tag : Bool) (v : Fin n) (h : v ∈ interiorSet j) : Vertex j :=
    ⟨(tag,v),by
      obtain ⟨hw,hd⟩ := Finset.mem_filter.mp h
      change if v ∈ W then _ else _
      rw [if_neg (Finset.mem_compl.mp hw)]; exact hd⟩
  let color (tag : Bool) (v : Fin n) := if h : v ∈ interiorSet j then H.connectedComponentMk (extV tag v h) else root
  have colorAt (tag : Bool) (d : G.Dart) (nb : ¬blocked (r := r) (x := x) d) (good : kept j d) :
      let z : Raw j := ⟨(tag,d),by rw [if_neg nb]; exact good⟩
      color tag d.fst = H.connectedComponentMk (origin K j z) := by
    intro z
    by_cases hv : inside (r := r) (x := x) d.fst
    · have no : d.fst ∉ interiorSet j := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hv
      rw [show color tag d.fst = root from dif_neg no]
      let w := if tag then lateralSwap (r := r) (x := x) d.fst else d.fst
      have wh : w ∈ W := by cases tag; exact hv; exact (swap_mem K _).2 hv
      apply (allW w wh).symm.trans
      exact congrArg H.connectedComponentMk (Subtype.ext (Prod.ext (if_pos hv).symm rfl))
    · have h : d.fst ∈ interiorSet j := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hv,d,rfl,good⟩
      rw [show color tag d.fst = _ from dif_pos h]
      apply congrArg H.connectedComponentMk
      apply Subtype.ext; apply Prod.ext (if_neg hv).symm
      cases tag; rfl; exact (swap_off _ hv).symm
  have allColor (tag : Bool) (v : Fin n) : color tag v = root := by
    have adj1 (d : G.Dart) (h : d.fst ∈ interiorSet j) : color tag d.fst = color tag d.snd := by
      obtain ⟨cw,hd⟩ := Finset.mem_filter.mp h
      have nw := Finset.mem_compl.mp cw
      have nb : ¬blocked (r := r) (x := x) d := nw ∘ blocked_ends K d
      have good := interior_good K j _ nw hd d rfl
      exact (colorAt tag d nb good).trans ((edge _).trans (colorAt tag d.symm (nb ∘ (blocked_flip _).1) ((kept_flip j _ nb).2 good)).symm)
    have adj (d : G.Dart) : color tag d.fst = color tag d.snd := by
      by_cases h : d.fst ∈ interiorSet j
      · exact adj1 d h
      by_cases h' : d.snd ∈ interiorSet j
      · exact (adj1 d.symm h').symm
      simp [color,h,h']
    have path := (G.reachable_iff_reflTransGen _ _).mp (K.conn.preconnected x.fst v)
    induction path with
    | refl => exact dif_neg (fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hw)
    | tail _ h ih => exact (adj ⟨(_,_),h⟩).symm.trans ih
  have all (v : Vertex j) : H.connectedComponentMk v = root := by
    obtain ⟨⟨tag,w⟩,hv⟩ := v
    by_cases hw : inside (r := r) (x := x) w
    · have ht : tag = false := by simpa only [if_pos hw] using hv
      subst tag; exact allW _ hw
    · have h : w ∈ interiorSet j := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,by simpa only [if_neg hw] using hv⟩
      have eq := allColor tag w
      rw [show color tag w = _ from dif_pos h] at eq; exact eq
  have : Nonempty (Vertex j) := ⟨on _ hw⟩
  exact ⟨fun v w => SimpleGraph.ConnectedComponent.exact ((all v).trans (all w).symm)⟩

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart.Glue
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Equiv.Perm G.Dart} {x : G.Dart}
variable (K : Strip r x) (j : exterior r (chainMarks r x))
include K in
theorem interface_edge (inter : (interiorSet j).Nonempty) :
    ∃ d : G.Dart, inside (r := r) (x := x) d.fst ∧ d.snd ∈ interiorSet j := by
  by_contra! no
  have closed (d : G.Dart) (hd : d.snd ∈ interiorSet j) : d.fst ∈ interiorSet j := by
    have hw : ¬inside (r := r) (x := x) d.fst := fun h => no d h hd
    obtain ⟨out,gd⟩ := Finset.mem_filter.mp hd
    have ne := Finset.mem_compl.mp out
    have good := interior_good K j d.snd ne gd d.symm rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,d,rfl,(kept_flip j _ (hw ∘ blocked_ends K _)).1 good⟩
  obtain ⟨v,hv⟩ := inter
  have path := (G.reachable_iff_reflTransGen _ _).mp (K.conn.preconnected v x.fst)
  have prop {w : Fin n} (p : Relation.ReflTransGen G.Adj v w) : w ∈ interiorSet j := by
    induction p with
    | refl => exact hv
    | tail _ h ih => exact closed ⟨(_,_),h.symm⟩ ih
  exact Finset.mem_compl.mp (Finset.mem_filter.mp (prop path)).1 (connected_barrier r K.rot x K.marked).1

theorem pinch_neighbors (a : Marks r x) (u w : Vertex j) (hu : u.val.2 = (c (r := r) a.val).fst)
    (h : (graph K j).Adj u w) : ∃ z : Marks r x, w.val.2 = z.val.fst := by
  obtain ⟨⟨⟨tag,d⟩,hd⟩,hs,ht⟩ := h
  have start := (congrArg (fun u : Vertex j => u.val.2) hs).trans hu
  have finish := (congrArg (fun u : Vertex j => u.val.2) ht).symm
  have pin : inside (r := r) (x := x) (c (r := r) a.val).fst :=
    Finset.mem_image_of_mem _ (in_chain r _ _ a.property).2.2
  cases tag
  · change d.fst = _ at start
    change w.val.2 = d.snd at finish
    rcases tip_star K a d start with eq|eq|eq|eq
    · exact ⟨a,finish.trans ((congrArg (fun d : G.Dart => d.snd) eq).trans
        ((start_turn K (c (r := r) a.val).symm).symm.trans (congrArg (fun d : G.Dart => d.fst) (lap _ (K.marked _ a.property).1))))⟩
    · exact ⟨edgeMate (tipMate a),finish.trans ((congrArg (fun d : G.Dart => d.snd) eq).trans (start_turn K (tipMate a).val.symm))⟩
    · exact ⟨tipMate a,finish.trans ((congrArg (fun d : G.Dart => d.snd) eq).trans
        ((start_turn K (c (r := r) (tipMate a).val).symm).symm.trans (congrArg (fun d : G.Dart => d.fst) (lap _ (K.marked _ (tipMate a).property).1))))⟩
    · exact ⟨edgeMate a,finish.trans ((congrArg (fun d : G.Dart => d.snd) eq).trans (start_turn K a.val.symm))⟩
  · change lateralSwap (r := r) (x := x) d.fst = _ at start
    have hw := (swap_mem K _).1 (start.symm ▸ pin)
    have nb : ¬blocked (r := r) (x := x) d := by
      intro hb; change (if _ then true = false else _) at hd; rw [if_pos hb] at hd; contradiction
    obtain ⟨z,eq⟩ := source_exit K d hw nb
    exact (lateral_ne_tip K (tipMate z) a ((swap_mark K z).symm.trans
      ((congrArg lateralSwap ((exit_src K z).symm.trans (congrArg (fun t : G.Dart => t.fst) eq))).trans start))).elim

theorem claw (inter : (interiorSet j).Nonempty) :
    ∃ u a b c : Vertex j, (graph K j).Adj u a ∧ (graph K j).Adj u b ∧ (graph K j).Adj u c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬(graph K j).Adj a b ∧ ¬(graph K j).Adj a c ∧ ¬(graph K j).Adj b c := by
  obtain ⟨d,hw,hd⟩ := interface_edge K j inter
  obtain ⟨outside,good⟩ := Finset.mem_filter.mp hd
  have off := Finset.mem_compl.mp outside
  have nb : ¬blocked (r := r) (x := x) d := fun h => off (blocked_ends K d.symm ((blocked_flip _).2 h))
  have gd := (kept_flip j d nb).1 (interior_good K j _ off good d.symm rfl)
  obtain ⟨z,sz,_⟩ := exit_mark K j d hw nb gd
  let e := b (r := r) (edgeMate z).val
  let f := (c (r := r) z.val).symm
  have es : e.fst = z.val.fst := (congrArg (fun t : G.Dart => t.fst) (step_symm z.val)).trans (start_turn K z.val)
  have fs : f.fst = z.val.fst := (start_turn K f).symm.trans (congrArg (fun t : G.Dart => t.fst) (lap _ (K.marked _ z.property).1))
  have et : e.snd = (c (r := r) (edgeMate z).val).fst := (start_turn K e.symm).symm
  have ft : f.snd = (c (r := r) z.val).fst := rfl
  let base (d : G.Dart) (h : blocked (r := r) (x := x) d ∨ kept j d) : Raw j := ⟨(false,d),by split <;> tauto⟩
  let D := base d (Or.inr gd)
  let E := base e (Or.inl (barrier_strip K _ (b_strip (edgeMate z))))
  let F := base f (Or.inl ((blocked_flip _).2 (barrier_strip K _ (c_strip z))))
  let tail := origin K j
  let head (d : Raw j) := tail (rawRev j d)
  have src (v w : Raw j) (fv : v.val.1 = false) (fw : w.val.1 = false) (hs : v.val.2.fst = w.val.2.fst) :
      tail v = tail w := by apply Subtype.ext; change vLabel _ _ = vLabel _ _; rw [fv,fw,hs]
  have ee : tail E = tail D := src _ _ rfl rfl (es.trans sz.symm)
  have ff : tail F = tail D := src _ _ rfl rfl (fs.trans sz.symm)
  have ne : e.snd ≠ f.snd := by
    intro ht
    have eq : e = f := SimpleGraph.Dart.ext _ _ (Prod.ext (es.trans fs.symm) ht)
    have tri := strip_three K e (b_strip (edgeMate z))
    exact (outer_sizes K z).2 ((congrArg (faceSize r) eq).symm.trans tri)
  have noL (p : Marks r x) : d.snd ≠ p.val.fst := fun h => off (h.symm ▸ mark_vertex p)
  have noP (p : Marks r x) : d.snd ≠ (c (r := r) p.val).fst := fun h =>
    off (h.symm ▸ Finset.mem_image_of_mem _ (in_chain r _ _ p.property).2.2)
  refine ⟨tail D,head E,head F,head D,⟨E,ee,rfl⟩,⟨F,ff,rfl⟩,⟨D,rfl,rfl⟩,?_,?_,?_,?_,?_,?_⟩
  · exact fun h => ne (congrArg (fun u : Vertex j => u.val.2) h)
  · exact fun h => noP (edgeMate z) ((congrArg (fun u : Vertex j => u.val.2) h).symm.trans et)
  · exact fun h => noP z ((congrArg (fun u : Vertex j => u.val.2) h).symm.trans ft)
  · intro h; obtain ⟨w,hw⟩ := pinch_neighbors K j (edgeMate z) _ _ et h; exact lateral_ne_tip K w z (hw.symm.trans ft)
  · intro h; obtain ⟨w,hw⟩ := pinch_neighbors K j (edgeMate z) _ _ et h; exact noL w hw
  · intro h; obtain ⟨w,hw⟩ := pinch_neighbors K j z _ _ ft h; exact noL w hw

theorem antiprism_claw_free (k : ℕ) (hk : 3 ≤ k) (u a b c : Fin (2*k)) (ha : (antiprismGraph k).Adj u a)
    (hb : (antiprismGraph k).Adj u b) (hc : (antiprismGraph k).Adj u c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (antiprismGraph k).Adj a b ∨ (antiprismGraph k).Adj a c ∨ (antiprismGraph k).Adj b c := by
  let N := 2*k
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  have valSub (v w : Fin N) : (v-w).val = if w.val ≤ v.val then v.val-w.val else N+v.val-w.val := by
    split_ifs with h
    · exact Fin.sub_val_of_le h
    · exact Fin.coe_sub_iff_lt.mpr (by omega)
  let near (v : Fin N) := (v-u).val ≤ 2
  have side (v : Fin N) (h : (antiprismGraph k).Adj u v) :
      (0 < (v-u).val ∧ (v-u).val ≤ 2) ∨ (N-2 ≤ (v-u).val ∧ (v-u).val < N) := by
    change (u ≠ v ∧ ((v-u).val ≤ 2 ∨ (u-v).val ≤ 2)) at h
    rw [←Fin.val_ne_iff] at h
    simp only [valSub] at h ⊢
    have := v.isLt; have := u.isLt
    split_ifs at * <;> omega
  have same (v w : Fin N) (ne : v ≠ w) (hv : (antiprismGraph k).Adj u v) (hw : (antiprismGraph k).Adj u w)
      (eq : near v ↔ near w) : (antiprismGraph k).Adj v w := by
    change v ≠ w ∧ ((w-v).val ≤ 2 ∨ (v-w).val ≤ 2)
    refine ⟨ne,?_⟩
    have v1 := side _ hv; have w1 := side _ hw
    have dv : (w-v).val = ((w-u)-(v-u)).val := by congr 1; abel
    have dw : (v-w).val = ((v-u)-(w-u)).val := by congr 1; abel
    rw [dv,dw,valSub (w-u) (v-u),valSub (v-u) (w-u)]
    change (v-u).val ≤ 2 ↔ (w-u).val ≤ 2 at eq
    have hn : 6 ≤ N := by dsimp [N]; omega
    split_ifs <;> omega
  by_cases e : near a ↔ near b
  · exact Or.inl (same _ _ ab ha hb e)
  by_cases f : near a ↔ near c
  · exact Or.inr (Or.inl (same _ _ ac ha hc f))
  exact Or.inr (Or.inr (same _ _ bc hb hc (by tauto)))

end
end OMA.Ghidelli.Heart.Glue

namespace OMA.Ghidelli.Heart
open Surgery OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical
noncomputable section
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem doubled_pcc_of_closed_chain
    {G : SimpleGraph (Fin 209)} (hp : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : 209 + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (x : G.Dart) (hchain : ∀ d ∈ chainMarks r x, Marked r d) :
    ∃ m ≥ 210, ∃ G' : SimpleGraph (Fin m), IsPCC G' := by
  let K : Glue.Strip r x := ⟨hp.1,hr,hp.2.1,hf,he,hchain⟩
  obtain ⟨j,large⟩ := Glue.choose_large K
  let m := Nat.card (Glue.Vertex j)
  let e : Glue.Vertex j ≃ Fin m := Nat.equivFinOfCardPos (by omega)
  let H := (Glue.graph K j).comap e.symm
  let I : Glue.graph K j ≃g H := (SimpleGraph.Iso.comap e.symm (Glue.graph K j)).symm
  let R := Glue.field K j I
  refine ⟨m,large,H,I.connected_iff.1 (Glue.connected K j),?_,?_,R,Glue.real_cycles K j I,
    Glue.real_euler K j I rfl,?_,?_⟩
  · intro v; obtain ⟨u,rfl⟩ := I.surjective v
    rw [Glue.degree_eq K j I]; exact hp.2.1 _
  · intro k h
    constructor
    · rintro ⟨f⟩
      have root : x ∈ chainMarks r x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
      let w : Glue.Vertex j := ⟨(false,x.fst),if_pos (Glue.mark_vertex (⟨x,root⟩ : Glue.Marks r x)) ▸ rfl⟩
      have d := (faceVector_spec r x.fst hf).2.2.1
      rw [Glue.vec K ⟨x,root⟩ x Equiv.Perm.SameCycle.rfl] at d
      change 4 = Nat.card (G.neighborSet x.fst) at d
      have eq := Nat.card_congr (f.mapNeighborSet (I w))
      rw [Glue.degree_eq K j I] at eq
      have hh : 4 = Nat.card (((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))).neighborSet (f (I w))) := d.trans eq
      obtain ⟨l,rfl⟩ : ∃ l, k = l + 3 := ⟨k-3,by omega⟩
      rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.degree_boxProd,
        SimpleGraph.cycleGraph_degree_three_le] at hh
      simp at hh
    · rintro ⟨f⟩
      have inter : (Glue.interiorSet j).Nonempty := by
        apply Finset.card_pos.mp
        have bound := Finset.card_le_univ (vertices r (chainMarks r x))
        rw [Fintype.card_fin] at bound
        rw [Glue.num_vertices] at large
        omega
      obtain ⟨u,a,b,c,ua,ub,uc,ab,ac,bc,nab,nac,nbc⟩ := Glue.claw K j inter
      let g : Glue.graph K j ≃g antiprismGraph k := I.trans f
      rcases Glue.antiprism_claw_free k h (g u) (g a) (g b) (g c) (g.map_rel_iff.2 ua)
        (g.map_rel_iff.2 ub) (g.map_rel_iff.2 uc) (g.injective.ne ab) (g.injective.ne ac) (g.injective.ne bc) with h|h|h
      · exact nab (g.map_rel_iff.1 h)
      · exact nac (g.map_rel_iff.1 h)
      · exact nbc (g.map_rel_iff.1 h)
  · intro d; obtain ⟨w,rfl⟩ := (Glue.boundaryAtlas K j I).surjective d
    rw [show R = Glue.field K j I from rfl,Glue.real_size]; exact hf _
  · intro w; obtain ⟨v,rfl⟩ := I.surjective w
    rw [show R = Glue.field K j I from rfl,Glue.curvature_eq]; exact hk _

end
end OMA.Ghidelli.Heart

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H4_R1.H3 := by
  rintro G hp r hr he hf hk vec p move marked ⟨x,hx⟩
  exact OMA.Ghidelli.Heart.doubled_pcc_of_closed_chain hp r hr he hf hk x hx

end
