import FormalConjectures.ErdosProblems.«650»

/-!
Erdős–Selfridge's upper bound. Based on the CRT construction at
https://github.com/lefttosolve2/open-math-agents/blob/47bc30bbbc6a3dc35327306046680596439cfe8c/proofs/Erdos650.erdos_650.variants.erdos_selfridge.lean
Original solution by michielkosters. Here the grid is indexed by finProdFinEquiv.
Each positive gap divides the factorial, so coprimality follows directly.
-/

theorem OMA.solution : type_of% @Erdos650.erdos_650.variants.erdos_selfridge := by
  intro m
  refine csSup_le ⟨0, fun _ _ _ _ _ _ => ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩ fun r hr => ?_
  let K := (m ^ 2).factorial
  have hK : 0 < K := Nat.factorial_pos _
  let u (i : Fin m) := K * (m ^ 2 + i.1) + 1
  let v (j : Fin m) := K * (m ^ 2 + m * j.1)
  let d (p : Fin m × Fin m) := (finProdFinEquiv p.swap).val
  let a (p : Fin m × Fin m) := u p.1 + v p.2
  let N := 3 * m ^ 2 * K
  have ha_eq (p) : a p = K * (2 * m ^ 2 + d p) + 1 := by
    change u p.1 + v p.2 = K * (2 * m ^ 2 + (p.1.val + m * p.2.val)) + 1
    dsimp [u, v]; ring
  have hd_lt (p) : d p < m ^ 2 := by rw [sq]; exact (finProdFinEquiv p.swap).isLt
  have hd_inj : Function.Injective d :=
    fun _ _ h => Prod.swap_injective (finProdFinEquiv.injective (Fin.ext h))
  have ha_inj : Function.Injective a := by
    intro p q h
    rw [ha_eq, ha_eq] at h
    exact hd_inj (Nat.add_left_cancel (Nat.mul_left_cancel hK (Nat.add_right_cancel h)))
  let A := (Finset.univ : Finset (Fin m × Fin m)).image a
  have hA_card : A.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hA_sub : A ⊆ Finset.Icc 1 N := fun y hy => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_Icc, ha_eq]; exact ⟨Nat.succ_pos _, by dsimp [N]; nlinarith [hd_lt p]⟩
  have cop {p q} (h : d p < d q) : Nat.Coprime (a p) (a q) := by
    have hc : Nat.Coprime (a p) K := by rw [ha_eq]; simp
    have hgap : d q - d p ∣ K := Nat.dvd_factorial (by omega) (by have := hd_lt q; omega)
    have he : a q = a p + K * (d q - d p) := by
      rw [ha_eq, ha_eq, Nat.add_right_comm, ← Nat.mul_add, Nat.add_assoc, Nat.add_sub_cancel' h.le]
    rw [he, Nat.coprime_self_add_right]
    exact hc.mul_right (hc.coprime_dvd_right hgap)
  obtain ⟨M₀, hM₀⟩ := Nat.chineseRemainderOfFinset
    (fun p : Fin m × Fin m => u p.1) a Finset.univ
    (fun p _ => by rw [ha_eq]; exact Nat.succ_ne_zero _) (by
      intro p _ q _ ne
      exact (lt_or_gt_of_ne (hd_inj.ne ne)).elim (fun h => cop h) (fun h => (cop h).symm))
  let P := ∏ p : Fin m × Fin m, a p
  have hP : 0 < P := Finset.prod_pos fun p _ => by rw [ha_eq]; exact Nat.succ_pos _
  let M := M₀ + (N + 1) * P
  have hM_ge : N + 1 ≤ M := le_trans (Nat.le_mul_of_pos_right _ hP) (Nat.le_add_left _ _)
  have hu_le (i : Fin m) : u i ≤ N := by dsimp [u, N]; nlinarith [i.2, show m ≤ m ^ 2 by nlinarith]
  have hdvdL (p : Fin m × Fin m) : a p ∣ M - u p.1 := by
    have hMmod : M ≡ u p.1 [MOD a p] := by
      have h0 : (N + 1) * P % a p = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem a (Finset.mem_univ p)) _)
      exact (show M ≡ M₀ [MOD a p] by simp [Nat.ModEq, M, Nat.add_mod, h0]).trans (hM₀ p (Finset.mem_univ p))
    exact (Nat.modEq_iff_dvd' (le_trans (hu_le p.1) (by omega))).1 hMmod.symm
  have hdvdR (p : Fin m × Fin m) : a p ∣ M + v p.2 := by
    have : M + v p.2 = (M - u p.1) + a p := by dsimp [a]; have := hu_le p.1; omega
    exact this ▸ dvd_add (hdvdL p) dvd_rfl
  obtain ⟨fa, fb, _, hfb_inj, hfa_mem, hfb_mem, hdvd⟩ :=
    hr N A hA_sub hA_card ((M - N : ℕ) : ℝ) (by exact_mod_cast (show 1 ≤ M - N by omega))
  let B := (Finset.univ.image fun i : Fin m => M - u i) ∪ (Finset.univ.image fun j : Fin m => M + v j)
  have hfb_B (k : Fin r) : fb k ∈ B := by
    obtain ⟨p, _, hpa⟩ := Finset.mem_image.1 (hfa_mem k)
    have hdy : a p ∣ fb k := hpa ▸ hdvd k
    obtain ⟨hlo, hhi⟩ := hfb_mem k
    have hy1 : M - N < fb k := by exact_mod_cast hlo
    have hy2 : fb k < M + N := by
      have hMN : ((M - N : ℕ) : ℝ) + 2 * (N : ℝ) = ((M + N : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : N ≤ M)]; push_cast; ring
      rw [hMN] at hhi; exact_mod_cast hhi
    have huM := le_trans (hu_le p.1) (show N ≤ M by omega)
    have h1 : N < 2 * u p.1 + v p.2 := by
      have : 2 * u p.1 + v p.2 = N + (2 * (K * p.1.1) + K * (m * p.2.1) + 2) := by dsimp [u, v, N]; ring
      omega
    have h2 : N < u p.1 + 2 * v p.2 := by
      have : u p.1 + 2 * v p.2 = N + (K * p.1.1 + 2 * (K * (m * p.2.1)) + 1) := by dsimp [u, v, N]; ring
      omega
    have hap : a p = u p.1 + v p.2 := rfl
    rcases lt_trichotomy (fb k) (M - u p.1) with h | h | h
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (hdvdL p) hdy); omega
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, h.symm⟩)
    · rcases lt_trichotomy (fb k) (M + v p.2) with h' | h' | h'
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdy (hdvdL p)); omega
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.2, Finset.mem_univ _, h'.symm⟩)
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdy (hdvdR p)); omega
  have hrB : r ≤ B.card := by
    simpa using Fintype.card_le_of_injective (fun k : Fin r => (⟨fb k, hfb_B k⟩ : B))
      fun _ _ h => hfb_inj (congrArg Subtype.val h)
  exact hrB.trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul])))
