import Cubic.Support

/-!
# Ears

An ear of an edge set `C` is a walk of `m + 1` darts off `C`, with distinct edges, that starts and ends at vertices of `C`. Step D of
`README.md`: a good closed walk has no ear of at most `t` darts, every other good closed walk that meets it contains an ear, and the ears
have small total weight.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

namespace DartGraph

variable {V D E : Type*} {G : DartGraph V D E} {Y : Finset D} [Fintype D] [DecidableEq D] [DecidableEq E]

variable (G) in
/-- `v` is an end of an edge of `C`. -/
def Touch (C : Finset E) (v : V) : Prop := ∃ x, G.edge x ∈ C ∧ G.src x = v

open Classical in
variable (G Y) in
/-- The edge sets of the ears of `C` with more than `t` and at most `L` darts. -/
noncomputable def earSet (t L : ℕ) (C : Finset E) : Finset (Finset E) :=
  ((range L).filter fun m => t ≤ m).biUnion fun m =>
    ((univ.filter fun d => G.Touch C (G.src d)) ×ˢ (univ.filter fun d => G.Touch C (G.tgt d))).biUnion fun q =>
      ((chains G Y m q.1 q.2).filter fun p => (Function.Injective fun l => G.edge (p l)) ∧ ∀ l, G.edge (p l) ∉ C).image
        fun p => univ.image fun l => G.edge (p l)

theorem disjoint_of_mem_earSet {t L : ℕ} {C P : Finset E} (h : P ∈ earSet G Y t L C) : Disjoint P C := by
  classical
  simp only [earSet, mem_biUnion, mem_image, mem_filter] at h
  obtain ⟨m, -, q, -, p, ⟨-, -, h1⟩, rfl⟩ := h
  refine disjoint_left.2 fun e he => ?_
  obtain ⟨l, -, rfl⟩ := mem_image.1 he
  exact h1 l

/-! ### The total weight of the ears -/

theorem sum_biUnion_le' {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion f, g b ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    have h2 : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b := sum_nonneg fun b _ => hg b
    linarith

theorem sum_image_le' {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  have h : s.image f = s.biUnion fun a => {f a} := by ext; simp [eq_comm]
  rw [h]
  refine (sum_biUnion_le' _ _ _ hg).trans (le_of_eq ?_)
  simp

variable [DecidableEq V]

open Classical in
theorem card_touch_le (hG : G.IsCubic) (C : Finset E) : (univ.filter fun d => G.Touch C (G.src d)).card ≤ 6 * C.card := by
  have h : (univ.filter fun d => G.Touch C (G.src d)) ⊆
      (univ.filter fun x => G.edge x ∈ C).biUnion fun x => univ.filter fun d => G.src d = G.src x := by
    intro d hd
    obtain ⟨-, x, h1, h2⟩ := mem_filter.1 hd
    exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2.symm⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun x _ => hG (G.src x), sum_const, smul_eq_mul]
  have := card_darts_over_le (G := G) C
  omega

open Classical in
theorem card_touch_tgt_le (hG : G.IsCubic) (C : Finset E) : (univ.filter fun d => G.Touch C (G.tgt d)).card ≤ 6 * C.card := by
  refine le_trans (card_le_card_of_injOn G.rev ?_ fun a _ b _ h => G.rev_inj h) (card_touch_le hG C)
  intro d hd
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hd)).2⟩)

theorem pow_mul_half_le {s t m : ℕ} (hG : G.IsCubic) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (hts : t ≤ s) (hm : t ≤ m)
    (d d' : D) : ((G.B Y ^ m) d d' : ℝ) * (1 / 2) ^ (m + 1) ≤ (1 / 2) ^ (t + 1) := by
  rcases Nat.le_total m s with h | h
  · have h1 : ((G.B Y ^ m) d d' : ℝ) ≤ 1 := by exact_mod_cast pow_le_one hY hs m (by omega) d d'
    calc ((G.B Y ^ m) d d' : ℝ) * (1 / 2) ^ (m + 1) ≤ 1 * (1 / 2) ^ (m + 1) := by gcongr
      _ = (1 / 2) ^ (m + 1) := one_mul _
      _ ≤ (1 / 2) ^ (t + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + s := ⟨m - s, by omega⟩
    have h1 : ((G.B Y ^ (k + s)) d d' : ℝ) ≤ 2 ^ k := by exact_mod_cast pow_le hG hY hs k d d'
    calc ((G.B Y ^ (k + s)) d d' : ℝ) * (1 / 2) ^ (k + s + 1) ≤ 2 ^ k * (1 / 2) ^ (k + s + 1) := by gcongr
      _ = (2 * (1 / 2)) ^ k * (1 / 2) ^ (s + 1) := by rw [mul_pow, add_assoc, pow_add]; ring
      _ = (1 / 2) ^ (s + 1) := by norm_num
      _ ≤ (1 / 2) ^ (t + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- **Step D, first half**: the ears of a set of at most `L` edges have weight at most `1/2`. -/
theorem sum_earSet_le {s t L : ℕ} (hG : G.IsCubic) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (hts : t ≤ s)
    (hL : 36 * L ^ 3 ≤ 2 ^ t) (C : Finset E) (hC : C.card ≤ L) :
    ∑ P ∈ earSet G Y t L C, (1 / 2 : ℝ) ^ P.card ≤ 1 / 2 := by
  classical
  have hnn : ∀ P : Finset E, (0 : ℝ) ≤ (1 / 2) ^ P.card := fun P => by positivity
  have h1 : ∀ m ∈ (range L).filter fun m => t ≤ m, ∀ q : D × D,
      ∑ P ∈ ((chains G Y m q.1 q.2).filter fun p => (Function.Injective fun l => G.edge (p l)) ∧
        ∀ l, G.edge (p l) ∉ C).image (fun p => univ.image fun l => G.edge (p l)), (1 / 2 : ℝ) ^ P.card ≤ (1 / 2) ^ (t + 1) := by
    intro m hm q
    refine (sum_image_le' _ _ _ hnn).trans ?_
    have h2 : ∀ p ∈ (chains G Y m q.1 q.2).filter fun p => (Function.Injective fun l => G.edge (p l)) ∧ ∀ l, G.edge (p l) ∉ C,
        (1 / 2 : ℝ) ^ (univ.image fun l => G.edge (p l)).card = (1 / 2) ^ (m + 1) := by
      intro p hp
      rw [card_image_of_injective _ (mem_filter.1 hp).2.1, card_univ, Fintype.card_fin]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
    refine le_trans ?_ (pow_mul_half_le hG hY hs hts (mem_filter.1 hm).2 q.1 q.2)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← card_chains]
    exact_mod_cast card_filter_le _ _
  unfold earSet
  refine (sum_biUnion_le' _ _ _ hnn).trans ?_
  refine (sum_le_sum fun m hm => (sum_biUnion_le' _ _ _ hnn).trans (sum_le_sum fun q _ => h1 m hm q)).trans ?_
  rw [sum_const, sum_const, smul_smul, nsmul_eq_mul, card_product]
  have h3 : ((range L).filter fun m => t ≤ m).card ≤ L := (card_filter_le _ _).trans (le_of_eq (card_range L))
  have h4 := (card_touch_le hG C).trans (Nat.mul_le_mul_left 6 hC)
  have h5 := (card_touch_tgt_le hG C).trans (Nat.mul_le_mul_left 6 hC)
  have h6 := (Nat.mul_le_mul h3 (Nat.mul_le_mul h4 h5)).trans (le_of_eq (by ring : L * (6 * L * (6 * L)) = 36 * L ^ 3)) |>.trans hL
  have h7 := (Nat.cast_le (α := ℝ)).2 h6
  push_cast at h7 ⊢
  calc _ ≤ (2 : ℝ) ^ t * (1 / 2) ^ (t + 1) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = (2 * (1 / 2)) ^ t * (1 / 2) := by rw [mul_pow, pow_succ]; ring
    _ = 1 / 2 := by norm_num

/-! ### Good closed walks have no short ear -/

section

variable {N : ℕ} [NeZero N] {w : ZMod N → D}

theorem touch_iff (hw : G.IsClosedWalk Y w) (v : V) : G.Touch (G.supp w) v ↔ ∃ j, v = G.src (w j) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨l, hl⟩ := mem_supp.1 hx
    rcases (G.edge_eq_iff _ _).1 hl.symm with h | h
    · exact ⟨l, by rw [h]⟩
    · exact ⟨l + 1, by rw [h, src_rev, hw.src_succ]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨w j, edge_mem_supp j, rfl⟩

theorem no_short_ear {s t m : ℕ} (hw : G.IsClosedWalk Y w) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s))
    (hgood : ¬ G.Bad Y s t w) (hts : t < s) (hm : m + 1 ≤ t) {d d' : D} (hd : d ∉ Y) (h : (G.B Y ^ m) d d' ≠ 0)
    (hdC : G.edge d ∉ G.supp w) (hdC' : G.edge d' ∉ G.supp w) (h1 : G.Touch (G.supp w) (G.src d))
    (h2 : G.Touch (G.supp w) (G.tgt d')) : False := by
  obtain ⟨j₀, hj₀⟩ := (touch_iff hw _).1 h1
  obtain ⟨j₁, hj₁⟩ := (touch_iff hw _).1 h2
  have hd' : d' ∉ Y := notMem_of_pow h hd
  have hne : ∀ (x : D) (i : ZMod N), G.edge x ∉ G.supp w → x ≠ w i ∧ x ≠ G.rev (w i) := by
    intro x i hx
    refine ⟨fun h => hx ?_, fun h => hx ?_⟩
    · rw [h]; exact edge_mem_supp i
    · rw [h, edge_rev]; exact edge_mem_supp i
  have hsucc : ∀ j, G.src (w j) = G.tgt (w (j - 1)) := fun j => by rw [← hw.src_succ, sub_add_cancel]
  have s1 : G.step Y (w (j₀ - 1)) d := ⟨by rw [hj₀, hsucc], (hne d _ hdC).2, hw.notMem _, hd⟩
  have s2 : G.step Y d' (w j₁) :=
    ⟨hj₁.symm, fun h => (hne d' j₁ hdC').2 (by rw [h, G.rev_rev]), hd', hw.notMem _⟩
  have h3 : (G.B Y ^ (m + 1 + 1)) (w (j₀ - 1)) (w j₁) ≠ 0 := by
    have := pow_ne_zero_trans (pow_ne_zero_trans s1.pow_ne_zero h) s2.pow_ne_zero
    rwa [Nat.add_comm 1 m] at this
  obtain ⟨ρ, hρ, hρ'⟩ := exists_natCast j₁ (j₀ - 1)
  rcases Nat.lt_or_ge N (ρ + s) with h4 | h4
  · rcases Nat.lt_or_ge (ρ + 1) N with h5 | h5
    · -- the short side of the closed walk and the ear make a short closed walk
      have hk : j₀ + ((N - ρ - 2 : ℕ) : ZMod N) = j₁ - 1 := by
        have h6 : ((N - ρ - 2 : ℕ) : ZMod N) + ((ρ + 2 : ℕ) : ZMod N) = 0 := by
          rw [← Nat.cast_add, show N - ρ - 2 + (ρ + 2) = N by omega, ZMod.natCast_self]
        push_cast at h6
        linear_combination h6 + hρ'
      have h7 := hw.pow_ne_zero j₀ (N - ρ - 2)
      rw [hk] at h7
      have s3 : G.step Y (w (j₁ - 1)) (G.rev d') :=
        ⟨by rw [src_rev, hj₁, hsucc], fun h => (hne d' _ hdC').1 (G.rev_inj h), hw.notMem _, by rwa [hY.iff]⟩
      have s4 : G.step Y (G.rev d) (w j₀) :=
        ⟨by rw [tgt_rev, hj₀], fun h => (hne d j₀ hdC).1 (by rw [h, G.rev_rev]), by rwa [hY.iff], hw.notMem _⟩
      have h8 : (G.B Y ^ m) (G.rev d') (G.rev d) ≠ 0 := by rwa [pow_rev hY]
      exact pow_ne_zero_trans (pow_ne_zero_trans (pow_ne_zero_trans h7 s3.pow_ne_zero) h8) s4.pow_ne_zero
        (hs _ (by omega) (by omega) _)
    · -- the ear starts and ends at the same vertex
      have h6 : ((ρ + 1 : ℕ) : ZMod N) = 0 := by rw [show ρ + 1 = N by omega, ZMod.natCast_self]
      have h7 : j₀ = j₁ := by push_cast at h6; linear_combination hρ' + h6
      exact h (pow_eq_zero_of_loop hs m (by omega) d d' hd (by rw [hj₀, h7, hj₁]))
  · refine hgood ⟨j₁, ρ, m + 1, h4, hm, ?_⟩
    rw [← hρ']
    exact h3

/-- **Step D, second half**: a good closed walk that meets another one contains one of its ears. -/
theorem exists_ear {s t L : ℕ} (hw : G.IsClosedWalk Y w) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (hts : t < s)
    (hgood : ¬ G.Bad Y s t w) {N' : ℕ} [NeZero N'] {w' : ZMod N' → D} (hw' : G.IsClosedWalk Y w')
    (hgood' : ¬ G.Bad Y s t w') (hL : N' ≤ L) (hne : G.supp w' ≠ G.supp w) (hmeet : ¬ Disjoint (G.supp w') (G.supp w)) :
    ∃ P ∈ earSet G Y t L (G.supp w), P ⊆ G.supp w' := by
  classical
  have hi := hw.injective_of_good hs hgood
  have hi' := hw'.injective_of_good hs hgood'
  -- a dart of `w'` on `C` followed by one off `C`
  have hexit : ∃ i, G.edge (w' i) ∈ G.supp w ∧ G.edge (w' (i + 1)) ∉ G.supp w := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 hmeet
    obtain ⟨i₀, rfl⟩ := mem_supp.1 he
    have hall : ∀ k : ℕ, G.edge (w' (i₀ + k)) ∈ G.supp w := by
      intro k
      induction k with
      | zero => simpa using he'
      | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hcon _ ih
    have hsub : G.supp w' ⊆ G.supp w := by
      intro e he
      obtain ⟨j, rfl⟩ := mem_supp.1 he
      obtain ⟨r, -, rfl⟩ := exists_natCast i₀ j
      exact hall r
    exact hne (Subset.antisymm hsub (supp_subset_of_subset hw hi hw' hsub))
  obtain ⟨i, h1, h2⟩ := hexit
  have hN' : 0 < N' := Nat.pos_of_ne_zero (NeZero.ne N')
  -- the first return to `C`
  have hret : ∃ j : ℕ, G.edge (w' (i + 1 + j)) ∈ G.supp w := by
    refine ⟨N' - 1, ?_⟩
    have h3 : (1 : ZMod N') + ((N' - 1 : ℕ) : ZMod N') = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (N' - 1) = N' by omega, ZMod.natCast_self]
    rw [add_assoc, h3, add_zero]; exact h1
  have hmin := fun j (hj : j < Nat.find hret) => Nat.find_min hret hj
  have hspec := Nat.find_spec hret
  have hle : Nat.find hret ≤ N' - 1 := by
    refine Nat.find_min' hret ?_
    have h3 : (1 : ZMod N') + ((N' - 1 : ℕ) : ZMod N') = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (N' - 1) = N' by omega, ZMod.natCast_self]
    rw [add_assoc, h3, add_zero]; exact h1
  set j := Nat.find hret with hj
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, add_zero] at hspec
    exact h2 hspec
  obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [hm] at hspec hle hmin
  have htouch1 : G.Touch (G.supp w) (G.src (w' (i + 1))) :=
    ⟨G.rev (w' i), by rw [edge_rev]; exact h1, by rw [src_rev, hw'.src_succ]⟩
  have htouch2 : G.Touch (G.supp w) (G.tgt (w' (i + 1 + m))) := by
    refine ⟨_, hspec, ?_⟩
    rw [Nat.cast_succ, ← add_assoc, hw'.src_succ]
  have hchain : (fun l : Fin (m + 1) => w' (i + 1 + ((l.val : ℕ) : ZMod N'))) ∈ chains G Y m (w' (i + 1)) (w' (i + 1 + m)) := by
    refine mem_chains.2 ⟨by simp, by simp, fun l => ?_⟩
    have := hw' (i + 1 + ((l.val : ℕ) : ZMod N'))
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, add_assoc] using this
  have hmt : t ≤ m := by
    by_contra hcon
    refine no_short_ear hw hY hs hgood hts (by omega) (hw'.notMem _) (hw'.pow_ne_zero (i + 1) m) h2 (hmin m (by omega)) htouch1 htouch2
  refine ⟨univ.image fun l : Fin (m + 1) => G.edge (w' (i + 1 + ((l.val : ℕ) : ZMod N'))), ?_, ?_⟩
  · unfold earSet
    refine mem_biUnion.2 ⟨m, mem_filter.2 ⟨mem_range.2 (by omega), hmt⟩, mem_biUnion.2
      ⟨(w' (i + 1), w' (i + 1 + m)), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, htouch1⟩, mem_filter.2 ⟨mem_univ _, htouch2⟩⟩,
        mem_image.2 ⟨_, mem_filter.2 ⟨hchain, ?_, fun l => hmin l.val l.isLt⟩, rfl⟩⟩⟩
    intro l l' hll
    have h3 := edge_injective hw' hi' hll
    have h4 : ((l.val : ℕ) : ZMod N') = ((l'.val : ℕ) : ZMod N') := add_left_cancel h3
    have h5 := congrArg ZMod.val h4
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := l.isLt; omega),
      Nat.mod_eq_of_lt (by have := l'.isLt; omega)] at h5
    exact Fin.ext h5
  · intro e he
    obtain ⟨l, -, rfl⟩ := mem_image.1 he
    exact edge_mem_supp _

end

end DartGraph

end Cubic
