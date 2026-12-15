import FormalConjectures.ErdosProblems.«1026»

/- Adapted from Cambie's block construction in the accepted proof.
   https://github.com/lefttosolve2/open-math-agents/blob/47bc30bbbc6a3dc35327306046680596439cfe8c/proofs/Erdos1026.erdos_1026.variants.upper_bound.lean
   Compare the block and position projections directly on the chosen subsequence. -/

theorem OMA.solution : type_of% @Erdos1026.erdos_1026.variants.upper_bound := by
  intro c hc
  by_contra! h1
  let ε := (c - 1) / 2
  have hε : 0 < ε := half_pos (sub_pos.2 h1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hc ε hε)
  let k := N + 1
  let M : ℝ := (k * k + 1) / ε
  let x (i : Fin (k * k)) : ℝ := M + (i.1 / k * k + (k - i.1 % k) : ℕ)
  have H {i j : Fin (k * k)} (o : i < j) :
      (i.divNat < j.divNat ∧ x i < x j) ∨ (i.modNat < j.modNat ∧ x j < x i) := by
    rcases (Nat.div_le_div_right (c := k) o.le).lt_or_eq with h | h
    · exact .inl ⟨h, by
        dsimp [x]; gcongr 1; norm_cast
        have : i.1 / k * k + k ≤ j.1 / k * k := by nlinarith
        have : j.1 % k < k := j.modNat.2; omega⟩
    · have hm : i.1 % k < j.1 % k := by
        have := h ▸ Nat.div_add_mod i.1 k; have := Nat.div_add_mod j.1 k; omega
      exact .inr ⟨hm, by dsimp [x]; rw [h]; gcongr; exact i.modNat.2⟩
  obtain ⟨_, ⟨I, hI, rfl⟩, hS⟩ := hN (k * k) (by dsimp [k]; nlinarith) x
    (by intro i j h; by_contra! e; rcases e.lt_or_gt with o|o <;> have := H o <;> grind)
    fun i => by positivity
  have ⟨f, hf⟩ : ∃ f : I → Fin k, StrictMono f := by
    rcases hI with g|g
    refine ⟨(·.1.divNat), ?_⟩
    swap
    refine ⟨(·.1.modNat), ?_⟩
    all_goals
      intro a b o
      have := g a.2 b.2 o.le
      have := H o
      grind
  have : I.card ≤ k := by simpa using Fintype.card_le_of_injective f hf.injective
  have hk : (0 : ℝ) < k := by positivity
  rw [Nat.cast_mul, Real.sqrt_mul_self hk.le, show c - ε = 1 + ε by ring] at hS
  have := calc k * (M + k * k) + k
    _ = (1 + ε) / k * ((k : ℝ) * k * M) := by dsimp [M]; field_simp; ring
    _ ≤ (1 + ε) / k * ∑ i, x i := by
          gcongr; simpa using Finset.card_nsmul_le_sum .univ x M fun i _ => by simp [x]; positivity
    _ ≤ ∑ i ∈ I, x i := hS
    _ ≤ k * (M + k * k) := (I.sum_le_card_nsmul x (M + k * k) fun i _ => by
          dsimp [x]; gcongr; norm_cast
          nlinarith [Nat.div_lt_of_lt_mul i.2, Nat.sub_le k (i.1 % k)]).trans
          (by rw [nsmul_eq_mul]; gcongr)
  linarith
