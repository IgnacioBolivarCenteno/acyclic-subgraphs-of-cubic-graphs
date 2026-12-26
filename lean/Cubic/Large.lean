import Cubic.Weight

/-!
# The theorem for multigraphs presented by darts

`HasCycle G A`: the edge set `A` contains the edges of a closed non-backtracking walk with distinct vertices, that is, of a cycle (a loop
is a cycle of length 1, a pair of parallel edges a cycle of length 2). Step X of `README.md` (the dichotomy on short cycles), the choice of
the parameters, the small graphs, and the theorem.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

namespace DartGraph

variable {V D E : Type*} {G : DartGraph V D E} {Y : Finset D}

variable (G) in
/-- The edge set `A` contains a cycle. -/
def HasCycle (A : Finset E) : Prop :=
  ∃ (M : ℕ) (w : ZMod (M + 1) → D), G.IsClosedWalk ∅ w ∧ (Function.Injective fun i => G.src (w i)) ∧ ∀ i, G.edge (w i) ∈ A

theorem IsClosedWalk.mono {N : ℕ} {w : ZMod N → D} (hw : G.IsClosedWalk Y w) : G.IsClosedWalk ∅ w :=
  fun i => ⟨(hw i).1, (hw i).2.1, notMem_empty _, notMem_empty _⟩

variable [Fintype D] [DecidableEq D] [DecidableEq E]

open Classical in
variable (G) in
/-- The edge sets without a cycle. -/
noncomputable def acyclicSets [Fintype E] : Finset (Finset E) := univ.filter fun A => ¬ G.HasCycle A

/-- If there is a short closed walk outside `Y`, there is a short cycle outside `Y`. -/
theorem exists_cycle_of_not_noShort {m : ℕ} (h : ¬ G.NoShort Y m) :
    ∃ M < m, ∃ w : ZMod (M + 1) → D, G.IsClosedWalk Y w ∧ Function.Injective fun i => G.src (w i) := by
  classical
  have h1 : ∃ k, 1 ≤ k ∧ k ≤ m ∧ ∃ d, (G.B Y ^ k) d d ≠ 0 := by
    unfold NoShort at h
    push Not at h
    exact h
  obtain ⟨h2, h3, d, h4⟩ := Nat.find_spec h1
  have hmin := fun j (hj : j < Nat.find h1) => Nat.find_min h1 hj
  obtain ⟨M, hM⟩ : ∃ M, Nat.find h1 = M + 1 := ⟨Nat.find h1 - 1, by omega⟩
  rw [hM] at h2 h3 h4 hmin
  rw [← card_chains] at h4
  obtain ⟨p, hp⟩ := card_ne_zero.1 h4
  have hw := isClosedWalk_of_chain hp
  refine ⟨M, by omega, _, hw, hw.injective_of_noShort ?_⟩
  intro k hk1 hk2 d'
  by_contra hcon
  exact hmin k (by omega) ⟨hk1, by omega, d', hcon⟩

/-- Every nonempty cubic multigraph has a cycle. -/
theorem hasCycle_univ [Fintype E] [DecidableEq V] [Nonempty V] (hG : G.IsCubic) : G.HasCycle (univ : Finset E) := by
  classical
  have hnext : ∀ d, ∃ e, G.step ∅ d e := by
    intro d
    have h := card_next hG d
    obtain ⟨e, he⟩ := card_pos.1 (by rw [h]; norm_num : 0 < (univ.filter fun e => G.src e = G.tgt d ∧ e ≠ G.rev d).card)
    have he' := (mem_filter.1 he).2
    exact ⟨e, he'.1, he'.2, notMem_empty _, notMem_empty _⟩
  choose next hnext using hnext
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨d₀, -⟩ := card_pos.1 (by rw [hG v]; norm_num : 0 < (univ.filter fun d => G.src d = v).card)
  have hpow : ∀ k i, (G.B ∅ ^ k) (next^[i] d₀) (next^[i + k] d₀) ≠ 0 := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      refine pow_ne_zero_trans ih (step.pow_ne_zero ?_)
      rw [← add_assoc, Function.iterate_succ_apply']
      exact hnext _
  obtain ⟨a, b, hab, hne⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => next^[i] d₀
  have key : ∀ a b : ℕ, a < b → next^[a] d₀ = next^[b] d₀ → G.HasCycle (univ : Finset E) := by
    intro a b hlt heq
    have h1 := hpow (b - a) a
    rw [show a + (b - a) = b by omega, ← heq] at h1
    have h2 : ¬ G.NoShort ∅ (b - a) := fun h => h1 (h (b - a) (by omega) le_rfl _)
    obtain ⟨M, -, w, hw, hi⟩ := exists_cycle_of_not_noShort h2
    exact ⟨M, w, hw, hi, fun _ => mem_univ _⟩
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key a b h hne
  · exact key b a h hne.symm

/-! ### The dichotomy on short cycles -/

variable [Fintype E] [DecidableEq V]

theorem acyclicSets_subset_avoid (𝒞 : Finset (Finset E)) (h : ∀ C ∈ 𝒞, G.HasCycle C) : acyclicSets G ⊆ avoid 𝒞 := by
  intro A hA
  simp only [acyclicSets, avoid, mem_filter, mem_univ, true_and] at hA ⊢
  intro C hC hsub
  obtain ⟨M, w, h1, h2, h3⟩ := h C hC
  exact hA ⟨M, w, h1, h2, fun i => hsub (h3 i)⟩

open Classical in
variable (G) in
/-- The vertex set and the edge set of each cycle of length at most `m`. -/
noncomputable def shortCycles (m : ℕ) : Finset (Finset V × Finset E) :=
  (range m).biUnion fun M => ((closedWalks G ∅ (M + 1)).filter fun w => Function.Injective fun i => G.src (w i)).image
    fun w => (univ.image fun i => G.src (w i), G.supp w)

theorem mem_shortCycles {m : ℕ} {c : Finset V × Finset E} : c ∈ shortCycles G m ↔
    ∃ M < m, ∃ w : ZMod (M + 1) → D, G.IsClosedWalk ∅ w ∧ (Function.Injective fun i => G.src (w i)) ∧
      (univ.image fun i => G.src (w i), G.supp w) = c := by
  simp only [shortCycles, mem_biUnion, mem_range, mem_image, mem_filter, mem_closedWalks, and_assoc]

/-- **Step X.** Either many disjoint short cycles, or a small set of darts that meets all closed walks of length at most `m`. -/
theorem dichotomy (hG : G.IsCubic) (m q : ℕ) :
    (∃ 𝒞 : Finset (Finset E), q ≤ 𝒞.card ∧ (∀ C ∈ 𝒞, C.card ≤ m ∧ G.HasCycle C) ∧ ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C' ≠ C → Disjoint C' C) ∨
    ∃ Y : Finset D, G.Symm Y ∧ G.NoShort Y m ∧ Y.card ≤ 6 * (q * m) := by
  classical
  let P : Finset (Finset V × Finset E) → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a.1 b.1
  obtain ⟨S, hS, hmax⟩ := exists_max_image ((shortCycles G m).powerset.filter P) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun a ha => absurd ha (notMem_empty _)⟩⟩
  obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
  rw [mem_powerset] at hS1
  -- vertex-disjoint cycles are edge-disjoint
  have hedge : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a.2 b.2 := by
    intro a ha b hb hne
    have hd := hS2 a ha b hb hne
    obtain ⟨M, -, w, hw, -, rfl⟩ := mem_shortCycles.1 (hS1 ha)
    obtain ⟨M', -, w', hw', -, rfl⟩ := mem_shortCycles.1 (hS1 hb)
    refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨i, rfl⟩ := mem_supp.1 he
    obtain ⟨j, hj⟩ := mem_supp.1 he'
    have hcommon : ∃ v, v ∈ (univ.image fun i => G.src (w i)) ∧ v ∈ (univ.image fun i => G.src (w' i)) := by
      rcases (G.edge_eq_iff _ _).1 hj with h | h
      · exact ⟨G.src (w i), mem_image_of_mem _ (mem_univ i), by rw [← h]; exact mem_image_of_mem _ (mem_univ j)⟩
      · refine ⟨G.src (w (i + 1)), mem_image_of_mem _ (mem_univ (i + 1)), ?_⟩
        rw [hw.src_succ, ← src_rev, ← h]; exact mem_image_of_mem _ (mem_univ j)
    obtain ⟨v, hv, hv'⟩ := hcommon
    exact disjoint_left.1 hd hv hv'
  rcases Nat.lt_or_ge S.card q with hq | hq
  · right
    set X : Finset V := S.biUnion fun c => c.1 with hX
    have hXcard : X.card ≤ q * m := by
      refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => m) fun c hc => ?_).trans ?_)
      · obtain ⟨M, hM, w, -, -, rfl⟩ := mem_shortCycles.1 (hS1 hc)
        refine card_image_le.trans ?_
        rw [card_univ, ZMod.card]; exact hM
      · rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hq.le
    have hfib : ∀ f : D → V, (∀ v, (univ.filter fun d => f d = v).card = 3) → (univ.filter fun d => f d ∈ X).card ≤ 3 * X.card := by
      intro f hf
      have h1 : (univ.filter fun d => f d ∈ X) ⊆ X.biUnion fun v => univ.filter fun d => f d = v := fun d hd =>
        mem_biUnion.2 ⟨f d, (mem_filter.1 hd).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
      rw [sum_congr rfl fun v _ => hf v, sum_const, smul_eq_mul, mul_comm]
    have htgt : ∀ v, (univ.filter fun d => G.tgt d = v).card = 3 := by
      intro v
      rw [← hG v]
      refine card_bij' (fun d _ => G.rev d) (fun d _ => G.rev d) ?_ ?_ ?_ ?_
      · intro d hd; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hd).2⟩
      · intro d hd; refine mem_filter.2 ⟨mem_univ _, ?_⟩; rw [tgt_rev]; exact (mem_filter.1 hd).2
      · intro d _; exact G.rev_rev d
      · intro d _; exact G.rev_rev d
    refine ⟨univ.filter fun d => G.src d ∈ X ∨ G.tgt d ∈ X, ?_, ?_, ?_⟩
    · intro d hd
      have := (mem_filter.1 hd).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [src_rev, tgt_rev]; exact this.symm
    · by_contra hcon
      obtain ⟨M, hM, w, hw, hi⟩ := exists_cycle_of_not_noShort hcon
      set c : Finset V × Finset E := (univ.image fun i => G.src (w i), G.supp w) with hc
      have hcK : c ∈ shortCycles G m := mem_shortCycles.2 ⟨M, hM, w, hw.mono, hi, rfl⟩
      have hcX : ∀ v ∈ c.1, v ∉ X := by
        intro v hv hvX
        obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        exact hw.notMem i (mem_filter.2 ⟨mem_univ _, Or.inl hvX⟩)
      have hdis : ∀ a ∈ S, Disjoint a.1 c.1 := fun a ha => disjoint_left.2 fun v hv hv' =>
        hcX v hv' (mem_biUnion.2 ⟨a, ha, hv⟩)
      have hcS : c ∉ S := by
        intro h
        have h1 : G.src (w 0) ∈ c.1 := mem_image_of_mem _ (mem_univ 0)
        exact disjoint_left.1 (hdis c h) h1 h1
      have h2 := hmax (insert c S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hcK hS1), by
        intro a ha b hb hne
        rcases mem_insert.1 ha with rfl | ha
        · rcases mem_insert.1 hb with rfl | hb
          · exact absurd rfl hne
          · exact (hdis b hb).symm
        · rcases mem_insert.1 hb with rfl | hb
          · exact hdis a ha
          · exact hS2 a ha b hb hne⟩)
      rw [card_insert_of_notMem hcS] at h2
      omega
    · have h1 : (univ.filter fun d => G.src d ∈ X ∨ G.tgt d ∈ X) = (univ.filter fun d => G.src d ∈ X) ∪ univ.filter fun d => G.tgt d ∈ X := by
        ext d; simp
      rw [h1]
      refine (card_union_le _ _).trans ?_
      have h2 := hfib G.src hG
      have h3 := hfib G.tgt htgt
      omega
  · left
    refine ⟨S.image Prod.snd, ?_, ?_, ?_⟩
    · rw [card_image_of_injOn]
      · exact hq
      · intro a ha b hb hab
        by_contra hne
        have h1 := hedge a ha b hb hne
        obtain ⟨M, -, w, -, -, rfl⟩ := mem_shortCycles.1 (hS1 ha)
        have h2 : G.edge (w 0) ∈ G.supp w := edge_mem_supp 0
        exact disjoint_left.1 h1 h2 (hab ▸ h2)
    · intro C hC
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hC
      obtain ⟨M, hM, w, hw, hi, rfl⟩ := mem_shortCycles.1 (hS1 hc)
      refine ⟨?_, M, w, hw, hi, fun i => edge_mem_supp i⟩
      show (G.supp w).card ≤ m
      rw [card_supp hw hi]; exact hM
    · intro C hC C' hC' hne
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hC
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hC'
      exact hedge c' hc' c hc fun h => hne (by rw [h])

/-- Many disjoint short cycles. -/
theorem card_acyclicSets_le_of_disjoint {m : ℕ} (𝒞 : Finset (Finset E)) (hq : 2 ^ m ≤ 𝒞.card)
    (h1 : ∀ C ∈ 𝒞, C.card ≤ m ∧ G.HasCycle C) (h2 : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C' ≠ C → Disjoint C' C) :
    ((acyclicSets G).card : ℝ) * (257 / 256) ≤ 2 ^ Fintype.card E := by
  have h3 := card_avoid_mul_le 𝒞 (fun _ => ∅) (by simp) (fun C hC C' hC' hne => Or.inl (h2 C hC C' hC' hne)) (by simp)
  have h4 : (1 : ℝ) ≤ ∑ C ∈ 𝒞, (1 / 2 : ℝ) ^ C.card := by
    calc (1 : ℝ) = 2 ^ m * (1 / 2) ^ m := by rw [← mul_pow]; norm_num
      _ ≤ 𝒞.card * (1 / 2) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hq
      _ = ∑ _C ∈ 𝒞, (1 / 2 : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun C hC => pow_le_pow_of_le_one (by norm_num) (by norm_num) (h1 C hC).1
  have h5 : ((acyclicSets G).card : ℝ) ≤ (avoid 𝒞).card :=
    Nat.cast_le.2 (card_le_card (acyclicSets_subset_avoid 𝒞 fun C hC => (h1 C hC).2))
  calc ((acyclicSets G).card : ℝ) * (257 / 256) ≤ (avoid 𝒞).card * (1 + 1 / 2 * ∑ C ∈ 𝒞, (1 / 2 : ℝ) ^ C.card) := by
        refine mul_le_mul h5 ?_ (by norm_num) (Nat.cast_nonneg _)
        linarith
    _ ≤ _ := h3

omit [Fintype D] [DecidableEq D] [DecidableEq E] [Fintype E] [DecidableEq V] in
/-- The choice of the parameters for `n ≥ 2 ^ 256` vertices. -/
theorem exists_parameters (n : ℕ) (hn : 2 ^ 256 ≤ n) : ∃ k₀ s t : ℕ, 0 < k₀ ∧ t < s ∧ 8 * (3 * n) ≤ 2 ^ k₀ ∧
    36 * (4 * k₀) ^ 3 ≤ 2 ^ t ∧ 4 * (4 * k₀) ^ 2 * (t + 1) * 2 ^ t ≤ 2 ^ s ∧
    8 * k₀ * (6 * (2 ^ (2 * s) * (2 * s))) ≤ 3 * n := by
  set k₀ := Nat.clog 2 (24 * n) with hk
  set u := Nat.clog 2 (4 * k₀) with hu
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hn
  have h1 : 24 * n ≤ 2 ^ k₀ := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ (k₀ - 1) < 24 * n := Nat.pow_pred_clog_lt_self 2 (x := 24 * n) (by omega)
  have hk1 : 257 ≤ k₀ := by
    by_contra hcon
    have h3 : 2 ^ k₀ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3 : 4 * k₀ ≤ 2 ^ u := Nat.le_pow_clog (by norm_num) _
  have h4 : 2 ^ (u - 1) < 4 * k₀ := Nat.pow_pred_clog_lt_self 2 (x := 4 * k₀) (by omega)
  have hu1 : 11 ≤ u := by
    by_contra hcon
    have h5 : 2 ^ u ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨v, hv⟩ : ∃ v, u = v + 11 := ⟨u - 11, by omega⟩
  have hlin : ∀ v : ℕ, 14 * v + 179 ≤ 2 ^ (v + 8) ∧ 6 * v + 74 ≤ 2 ^ (v + 11) := by
    intro v
    induction v with
    | zero => norm_num
    | succ v ih =>
      have e1 : 2 ^ (v + 1 + 8) = 2 * 2 ^ (v + 8) := by ring
      have e2 : 2 ^ (v + 1 + 11) = 2 * 2 ^ (v + 11) := by ring
      omega
  obtain ⟨h5, h6⟩ := hlin v
  have h7 : 14 * u + 25 ≤ k₀ := by
    have e1 : 2 ^ (u - 1) = 4 * 2 ^ (v + 8) := by
      rw [hv, show v + 11 - 1 = 2 + (v + 8) by omega, pow_add]; norm_num
    omega
  have h8 : 6 * u + 8 ≤ 2 ^ u := by rw [hv]; omega
  set W := 2 ^ u with hW
  refine ⟨k₀, 6 * u + 8, 3 * u + 6, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · calc 36 * (4 * k₀) ^ 3 ≤ 36 * W ^ 3 := by gcongr
      _ ≤ 64 * W ^ 3 := by omega
      _ = 2 ^ (3 * u + 6) := by rw [hW]; ring
  · calc 4 * (4 * k₀) ^ 2 * (3 * u + 6 + 1) * 2 ^ (3 * u + 6) ≤ 4 * W ^ 2 * W * 2 ^ (3 * u + 6) := by
          gcongr
          omega
      _ = 2 ^ (6 * u + 8) := by rw [hW]; ring
  · have h9 : 2 ^ (14 * u + 19) ≤ n := by
      have e1 : 2 ^ (k₀ - 1) = 32 * 2 ^ (k₀ - 6) := by
        rw [show k₀ - 1 = 5 + (k₀ - 6) by omega, pow_add]; norm_num
      have e2 : 2 ^ (14 * u + 19) ≤ 2 ^ (k₀ - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc 8 * k₀ * (6 * (2 ^ (2 * (6 * u + 8)) * (2 * (6 * u + 8))))
        = 3 * ((4 * k₀) * (8 * (6 * u + 8)) * 2 ^ (2 * (6 * u + 8))) := by ring
      _ ≤ 3 * (W * (8 * W) * 2 ^ (2 * (6 * u + 8))) := by gcongr
      _ = 3 * 2 ^ (14 * u + 19) := by rw [hW]; ring
      _ ≤ 3 * n := Nat.mul_le_mul_left _ h9

/-- **Large cubic multigraphs.** -/
theorem card_acyclicSets_le_of_large [Fintype V] (hG : G.IsCubic) (hn : 2 ^ 256 ≤ Fintype.card V) :
    ((acyclicSets G).card : ℝ) * (257 / 256) ≤ 2 ^ Fintype.card E := by
  obtain ⟨k₀, s, t, hk0, hts, h1, h2, h3, h4⟩ := exists_parameters _ hn
  have hD := card_darts hG
  rcases dichotomy hG (2 * s) (2 ^ (2 * s)) with ⟨𝒞, hq, h5, h6⟩ | ⟨Y, hY, hs, hYc⟩
  · exact card_acyclicSets_le_of_disjoint 𝒞 hq h5 h6
  · have hpos : 0 < Fintype.card V := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hn
    have h7 := card_avoid_goodSets_le hG hY hs hts hk0 (by omega) (by rw [hD]; exact h1)
      (by rw [hD]; exact (Nat.mul_le_mul_left _ hYc).trans h4) h2 h3
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card (acyclicSets_subset_avoid _ ?_))) (by norm_num)) h7
    intro C hC
    obtain ⟨M, hM, w, hw, hgood, rfl⟩ := mem_goodSets.1 hC
    exact ⟨M, w, hw.mono, hw.injective_of_good hs hgood, fun i => edge_mem_supp i⟩

/-- Small cubic multigraphs: a cycle exists, so the full edge set is not acyclic. -/
theorem card_acyclicSets_le_of_small [Fintype V] [Nonempty V] (hG : G.IsCubic) (hE : Function.Surjective G.edge) {n₀ : ℕ}
    (hn : Fintype.card V ≤ n₀) :
    ((acyclicSets G).card : ℝ) ≤ (1 - (1 / 2) ^ (3 * n₀)) * 2 ^ Fintype.card E := by
  classical
  have h1 : (acyclicSets G).card + 1 ≤ 2 ^ Fintype.card E := by
    rw [← Fintype.card_finset, ← card_univ, Nat.succ_le_iff]
    refine card_lt_card (Finset.ssubset_univ_iff.2 fun h => ?_)
    have h2 := mem_univ (univ : Finset E)
    rw [← h] at h2
    exact (mem_filter.1 h2).2 (hasCycle_univ hG)
  have h2 : Fintype.card E ≤ 3 * n₀ := by
    have h3 := Fintype.card_le_of_surjective _ hE
    rw [card_darts hG] at h3
    omega
  have h3 := (Nat.cast_le (α := ℝ)).2 h1
  push_cast at h3
  have h4 : (1 / 2 : ℝ) ^ (3 * n₀) * 2 ^ Fintype.card E ≤ 1 := by
    calc (1 / 2 : ℝ) ^ (3 * n₀) * 2 ^ Fintype.card E ≤ (1 / 2) ^ (3 * n₀) * 2 ^ (3 * n₀) := by
          gcongr
          norm_num
      _ = 1 := by rw [← mul_pow]; norm_num
  linarith

end DartGraph

/-- **The theorem for multigraphs presented by darts**: loops, multiple edges and disconnected graphs are allowed. -/
theorem exists_constant_dartGraph : ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type*) (D : Type*) (E : Type*) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
      (G : DartGraph V D E), G.IsCubic → Function.Surjective G.edge →
        ((DartGraph.acyclicSets G).card : ℝ) ≤ (1 - c) * 2 ^ Fintype.card E := by
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = 2 ^ 256 := ⟨_, rfl⟩
  refine ⟨min (1 / 257) ((1 / 2) ^ (3 * n₀)), lt_min (by norm_num) (by positivity), ?_⟩
  intro V D E _ _ _ _ _ _ _ G hG hE
  have hM : (0 : ℝ) < 2 ^ Fintype.card E := by positivity
  rcases Nat.le_total (Fintype.card V) n₀ with h | h
  · refine (DartGraph.card_acyclicSets_le_of_small hG hE h).trans (mul_le_mul_of_nonneg_right ?_ hM.le)
    linarith [min_le_right (1 / 257 : ℝ) ((1 / 2) ^ (3 * n₀))]
  · have h1 := DartGraph.card_acyclicSets_le_of_large hG (hn₀ ▸ h)
    have h2 : ((DartGraph.acyclicSets G).card : ℝ) ≤ (1 - 1 / 257) * 2 ^ Fintype.card E := by linarith
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hM.le)
    linarith [min_le_left (1 / 257 : ℝ) ((1 / 2) ^ (3 * n₀))]

end Cubic
