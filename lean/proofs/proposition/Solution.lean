import Target

private def PathSteiner.lo (t : ℕ) : ℕ := t / 2 + 1
private def PathSteiner.hi (t : ℕ) : ℕ := t / 2 + 2 + t % 2

private noncomputable def PathSteiner.span (n : ℕ) (V : Finset ℕ) : ℕ :=
  sInf {k | ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ b - a = k ∧
    ∀ v ∈ V, a ≤ v ∧ v ≤ b}

private theorem PathSteiner.span_eq {n a b : ℕ} {V : Finset ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (haV : a ∈ V) (hbV : b ∈ V) (hV : ∀ v ∈ V, a ≤ v ∧ v ≤ b) :
    span n V = b - a := by
  let admissible := {k | ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ b - a = k ∧
    ∀ v ∈ V, a ≤ v ∧ v ≤ b}
  change sInf admissible = b - a
  have hw : b - a ∈ admissible := ⟨a, b, ha, hab, hb, rfl, hV⟩
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨a', b', _, _, _, hk, h⟩ := Nat.sInf_mem (show admissible.Nonempty from ⟨_, hw⟩)
  have h1 := (h a haV).1
  have h2 := (h b hbV).2
  omega

private def PathSteiner.basis (t : ℕ) : Finset ℕ := {lo t, hi t}

private theorem PathSteiner.basis_eq (t : ℕ) :
    (if t % 2 = 0 then {t / 2 + 1, t / 2 + 2}
      else {t / 2 + 1, t / 2 + 3} : Finset ℕ) = basis t := by
  unfold basis lo hi
  split
  · rename_i h
    simp [h]
  · have h : t % 2 = 1 := by omega
    simp [h]

private theorem PathSteiner.span_pair {n t u : ℕ} (htu : t ≤ u) (hu : u < 2 * n - 3) :
    span n (basis t ∪ basis u) = hi u - lo t := by
  have hlo : lo t ≤ lo u := by unfold lo; omega
  have hhi : hi t ≤ hi u := by unfold hi; omega
  have ht : lo t ≤ hi t := by unfold lo hi; omega
  have huv : lo u ≤ hi u := by unfold lo hi; omega
  have hn : hi u ≤ n := by unfold hi; omega
  apply span_eq (by unfold lo; omega) (ht.trans hhi) hn
  · simp [basis]
  · simp [basis]
  · intro v hv
    simp only [basis, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl) | (rfl | rfl) <;> omega

private def PathSteiner.term (t u : ℕ) : ℤ :=
  (1 + (t % 2 : ℕ) : ℤ) * (1 + (u % 2 : ℕ) : ℤ) -
    ((u / 2 : ℕ) - (t / 2 : ℕ) + (u % 2 : ℕ) + 1 : ℤ) ^ 2

private theorem PathSteiner.term_pair (x y e : ℕ) (he : e < 2) :
    term (2 * x) (2 * y + e) + term (2 * x + 1) (2 * y + e) =
      3 * (1 + (e : ℤ)) - 2 * ((y : ℤ) - x + e + 1) ^ 2 := by
  have hy : (2*y+e) / 2 = y := by omega
  have hye : (2*y+e) % 2 = e := by omega
  have hxe : (2*x+1) / 2 = x := by omega
  have hxod : (2*x+1) % 2 = 1 := by omega
  simp only [term, hy, hye, hxe, hxod, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  ring

private theorem PathSteiner.sum_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (y : ℕ) :
    ∑ j ∈ Finset.range (2 * y), f j = ∑ x ∈ Finset.range y, (f (2 * x) + f (2 * x + 1)) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [show 2 * (y + 1) = (2 * y + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ac_rfl

private theorem PathSteiner.sum_linear (y : ℕ) :
    2 * (∑ x ∈ Finset.range y, (x : ℤ)) = (y : ℤ) * ((y : ℤ) - 1) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem PathSteiner.sum_squares (y : ℕ) :
    6 * (∑ x ∈ Finset.range y, (x : ℤ) ^ 2) = (y : ℤ) * ((y : ℤ) - 1) * (2 * y - 1) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem PathSteiner.pair_sum (y e : ℕ) (he : e < 2) :
    6 * (∑ j ∈ Finset.range (2 * y), term j (2 * y + e)) =
      18 * (1 + (e : ℤ)) * y - 12 * (y : ℤ) * (y + e + 1)^2 +
        12 * (y + e + 1) * y * (y - 1) - 2 * (y : ℤ) * (y - 1) * (2 * y - 1) := by
  rw [sum_pairs]
  have hs : (∑ x ∈ Finset.range y, (term (2*x) (2*y+e) + term (2*x+1) (2*y+e))) =
      ∑ x ∈ Finset.range y, (3 * (1 + (e : ℤ)) - 2 * ((y : ℤ) + e + 1)^2 +
        4 * ((y : ℤ) + e + 1) * x - 2 * (x : ℤ)^2) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [term_pair x y e he]
    ring
  rw [hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := sum_linear y
  have h2 := sum_squares y
  linear_combination (12 * ((y : ℤ) + e + 1)) * h1 - 2 * h2

private theorem PathSteiner.same_start (y : ℕ) : term (2 * y) (2 * y + 1) = -2 := by
  unfold term
  have hq : (2*y+1) / 2 = y := by omega
  have hm : (2*y+1) % 2 = 1 := by omega
  simp [hq, hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem PathSteiner.sum_formula (y : ℕ) :
    6 * (∑ t ∈ Finset.range (2 * y + 1), ∑ u ∈ Finset.range t, term u t) =
      -(((y : ℤ) + 1) * y * (2 * ((y : ℤ) + 2)^2 + 6 * ((y : ℤ) + 2) - 15)) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [show 2 * (y+1)+1 = ((2*y+1)+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, mul_add, mul_add, ih]
    have he := pair_sum y 1 (by decide)
    have hinner :
        (∑ u ∈ Finset.range (2*y+1), term u (2*y+1)) =
          (∑ u ∈ Finset.range (2*y), term u (2*y+1)) + term (2*y) (2*y+1) :=
      Finset.sum_range_succ _ _
    simp only [hinner, same_start, mul_add]
    rw [he]
    have he' := pair_sum (y+1) 0 (by decide)
    simp only [add_zero] at he'
    rw [show 2 * y + 1 + 1 = 2 * (y+1) by omega, he']
    push_cast
    ring

private noncomputable def PathSteiner.matrix (n : ℕ) : Matrix (Fin (2*n-3)) (Fin (2*n-3)) ℤ :=
  fun t u => (span n (basis t.val ∪ basis u.val) : ℤ)

private theorem PathSteiner.minor_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    {a b : Fin m} (hne : a ≠ b) :
    (M.submatrix (Subtype.val : ({a,b} : Finset (Fin m)) → Fin m)
      (Subtype.val : ({a,b} : Finset (Fin m)) → Fin m)).det =
    M a a * M b b - M a b * M b a := by
  let S : Finset (Fin m) := {a,b}
  let f (i : Fin 2) : S := if i = 0 then ⟨a, by simp [S]⟩ else ⟨b, by simp [S]⟩
  have hf0 : (f 0).val = a := by simp [f]
  have hf1 : (f 1).val = b := by simp [f]
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, ?_⟩
    · intro i j h
      have h' := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [Fintype.card_fin, Fintype.card_coe]
      exact (Finset.card_eq_two.mpr ⟨a, b, hne, rfl⟩).symm
  let e : Fin 2 ≃ S := Equiv.ofBijective f hf
  let U : Matrix S S ℤ := M.submatrix Subtype.val Subtype.val
  change U.det = _
  rw [← Matrix.det_submatrix_equiv_self e U, Matrix.det_fin_two]
  change M (f 0).val (f 0).val * M (f 1).val (f 1).val -
      M (f 0).val (f 1).val * M (f 1).val (f 0).val = _
  rw [hf0, hf1]

private theorem PathSteiner.matrix_minor {n : ℕ} {a b : Fin (2*n-3)} (hab : a < b) :
    ((matrix n).submatrix (Subtype.val : ({a,b} : Finset (Fin (2*n-3))) → Fin (2*n-3))
      (Subtype.val : ({a,b} : Finset (Fin (2*n-3))) → Fin (2*n-3))).det =
    term a.val b.val := by
  rw [minor_det _ (ne_of_lt hab)]
  have hab' : a.val ≤ b.val := hab.le
  have hc : hi a.val - lo a.val = 1 + a.val % 2 := by unfold hi lo; omega
  have hd : hi b.val - lo b.val = 1 + b.val % 2 := by unfold hi lo; omega
  have hspan : hi b.val - lo a.val = b.val / 2 - a.val / 2 + b.val % 2 + 1 := by
    unfold hi lo
    omega
  unfold matrix
  rw [span_pair le_rfl a.isLt, span_pair le_rfl b.isLt, span_pair hab' b.isLt,
    Finset.union_comm (basis b.val) (basis a.val), span_pair hab' b.isLt, hc, hd, hspan]
  push_cast [Nat.cast_sub (Nat.div_le_div_right (c := 2) hab')]
  simp [term, pow_two]

private theorem PathSteiner.minor_sum (n : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (2*n-3))).powersetCard 2,
      ((matrix n).submatrix (Subtype.val : S → Fin (2*n-3)) Subtype.val).det) =
    ∑ t : Fin (2*n-3), ∑ u ∈ Finset.Iio t, term u.val t.val := by
  classical
  rw [← Finset.sum_sigma (Finset.univ : Finset (Fin (2*n-3))) Finset.Iio
    (fun x : Σ _ : Fin (2*n-3), Fin (2*n-3) => term x.snd.val x.fst.val)]
  symm
  apply Finset.sum_bij (fun x _ => ({x.snd,x.fst} : Finset (Fin (2*n-3))))
  · intro x hx
    have h := Finset.mem_Iio.mp (Finset.mem_sigma.mp hx).2
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_eq_two.mpr ⟨_, _, ne_of_lt h, rfl⟩⟩
  · rintro ⟨t,u⟩ hx ⟨s,v⟩ hy he
    have htu : u < t := Finset.mem_Iio.mp (Finset.mem_sigma.mp hx).2
    have hsv : v < s := Finset.mem_Iio.mp (Finset.mem_sigma.mp hy).2
    change ({u,t} : Finset _) = {v,s} at he
    have ht : t = v ∨ t = s := by
      have hmem : t ∈ ({v,s} : Finset _) := he ▸ (by simp : t ∈ ({u,t} : Finset _))
      simpa using hmem
    have hs : s = u ∨ s = t := by
      have hmem : s ∈ ({u,t} : Finset _) := he.symm ▸ (by simp : s ∈ ({v,s} : Finset _))
      simpa using hmem
    have hts : t = s := by
      rcases ht with heq | heq
      · rcases hs with hf | hf <;> omega
      · exact heq
    subst s
    have huv := (Finset.insert_inj (s := {t}) (by simpa using ne_of_lt htu)).mp he
    subst v
    rfl
  · intro S hS
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨⟨b,a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr h⟩, hS.symm⟩
    · refine ⟨⟨a,b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr h⟩, ?_⟩
      exact (Finset.pair_comm b a).trans hS.symm
  · intro x hx
    exact (matrix_minor (Finset.mem_Iio.mp (Finset.mem_sigma.mp hx).2)).symm

private theorem PathSteiner.sum_fin_to_nat (m : ℕ) :
    (∑ t : Fin m, ∑ u ∈ Finset.Iio t, term u.val t.val) =
      ∑ t ∈ Finset.range m, ∑ u ∈ Finset.range t, term u t := by
  have h (t : Fin m) : (∑ u ∈ Finset.Iio t, term u.val t.val) =
      ∑ u ∈ Finset.range t.val, term u t.val := by
    apply Finset.sum_bij (fun u _ => u.val)
    · simpa only [Finset.mem_Iio, Finset.mem_range, Fin.lt_def] using fun (u : Fin m) h => h
    · intro u _ v _ huv
      exact Fin.ext huv
    · intro u hu
      have hlt := Finset.mem_range.mp hu
      refine ⟨⟨u, hlt.trans t.isLt⟩, Finset.mem_Iio.mpr hlt, rfl⟩
    · intros
      rfl
  simp_rw [h]
  exact Fin.sum_univ_eq_sum_range (fun t => ∑ u ∈ Finset.range t, term u t) m

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  simp only [PathSteiner.basis_eq]
  change 6 * (PathSteiner.matrix n).charpoly.coeff (2*n-5) =
    -(((n : ℤ) - 1) * ((n : ℤ) - 2) * (2 * (n : ℤ)^2 + 6 * (n : ℤ) - 15))
  rw [show 2*n-5 = Fintype.card (Fin (2*n-3)) - 2 by simp; omega]
  rw [Matrix.charpoly_coeff_eq_sum_minors _ 2 (by simp; omega), PathSteiner.minor_sum,
    PathSteiner.sum_fin_to_nat]
  have h := PathSteiner.sum_formula (n-2)
  have hm : 2 * (n-2) + 1 = 2*n-3 := by omega
  rw [hm, Int.ofNat_sub (by omega : 2 ≤ n)] at h
  norm_num at h ⊢
  linear_combination h
