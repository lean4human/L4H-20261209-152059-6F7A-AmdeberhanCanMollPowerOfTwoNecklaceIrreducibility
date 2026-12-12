import Target

open Polynomial IntermediateField
open scoped IntermediateField

private theorem Necklace.cyclotomic_two_pow (k : ℕ) :
    Irreducible ((X : ℚ[X]) ^ (2 ^ k) + 1) := by
  have h := cyclotomic.irreducible_rat (n := 2 ^ (k + 1)) (by positivity)
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two] at h
  simpa [Finset.sum_range_succ, add_comm] using h

private theorem Necklace.norm_sub_gen {K : Type*} [Field K] [Algebra ℚ K]
    (b : PowerBasis ℚ K) (q : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K q - b.gen) = (minpoly ℚ b.gen).eval q := by
  rw [← charpoly_leftMulMatrix b, Matrix.eval_charpoly, Algebra.norm_eq_matrix_det b.basis]
  congr 1
  rw [map_sub, AlgHom.commutes]
  rfl

private theorem Necklace.not_square (a : ℕ) (ha : 0 < a) :
    ¬ IsSquare ((a : ℚ) ^ 2 + 1) := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ℚ), ← Nat.cast_add, Rat.isSquare_natCast_iff]
  rintro ⟨t, ht⟩
  exact Nat.not_exists_sq' (m := a) (n := a ^ 2 + 1) (by omega) (by nlinarith)
    ⟨t, by simpa [pow_two] using ht.symm⟩

-- A square in the simple extension would have square rational norm.
private theorem Necklace.adjoin_not_square {L : Type*} [Field L] [Algebra ℚ L]
    (k : ℕ) (z : L) (hz : z ^ (2 ^ (k + 1)) = -1) :
    ¬ IsSquare (AdjoinSimple.gen ℚ z * (2 - AdjoinSimple.gen ℚ z)) := by
  let : Algebra ℚ ↥ℚ⟮z⟯ := (ℚ⟮z⟯).algebra'
  let m : ℕ := 2 ^ (k + 1)
  let p : ℚ[X] := X ^ m + 1
  have hp : p.Monic := by
    simpa [p, C_1] using (monic_X_pow_add_C (a := (1 : ℚ)) (n := m) (by positivity))
  have h0 : aeval z p = 0 := by simp [p, m, hz]
  have hmin : minpoly ℚ z = p :=
    (minpoly.eq_of_irreducible_of_monic (Necklace.cyclotomic_two_pow (k + 1)) h0 hp).symm
  let b := IntermediateField.adjoin.powerBasis (show IsIntegral ℚ z from ⟨p, hp, h0⟩)
  have hgen : b.gen = AdjoinSimple.gen ℚ z := IntermediateField.adjoin.powerBasis_gen _
  have hmin' : minpoly ℚ b.gen = p := by
    rw [hgen, ← minpoly.algebraMap_eq (algebraMap (↥ℚ⟮z⟯) L).injective,
      AdjoinSimple.algebraMap_gen, hmin]
  have hdim : b.dim = m := by
    rw [← b.natDegree_minpoly, hmin']
    simp [p]
  have hn : Algebra.norm ℚ b.gen = 1 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b, hmin', hdim]
    have hm : Even m := by simp [m, pow_succ]
    rw [hm.neg_one_pow]
    simp [p, show 0 ≠ m by exact (pow_ne_zero _ (by decide)).symm]
  have hn' : Algebra.norm ℚ (2 - b.gen) = (2 : ℚ) ^ m + 1 := by
    simpa [hmin', p] using Necklace.norm_sub_gen b 2
  have hs : (2 : ℚ) ^ m = ((2 : ℕ) ^ (2 ^ k) : ℚ) ^ 2 := by
    push_cast
    rw [← pow_mul, show m = 2 ^ k * 2 by simp [m, pow_succ]]
  intro h
  have hnorm := h.map (Algebra.norm ℚ)
  rw [← hgen, map_mul, hn, hn', one_mul, hs] at hnorm
  apply Necklace.not_square ((2 : ℕ) ^ (2 ^ k)) (Nat.pow_pos (by decide))
  simpa only [Nat.cast_pow] using hnorm

private theorem Necklace.even_formula (m : ℕ) :
    AmdeberhanCanMoll.necklacePolynomial (2 * m) =
      C (1 / 2 : ℚ) * ((1 + X) ^ (2 * m) + (1 + X ^ 2) ^ m) := by
  unfold AmdeberhanCanMoll.necklacePolynomial
  have hd : 2 * m / 2 = m := by omega
  have hr : 2 * m % 2 = 0 := by omega
  rw [hd, hr, pow_zero, mul_one]

private theorem Necklace.monic_degree (m : ℕ) :
    (AmdeberhanCanMoll.necklacePolynomial (2 * m)).Monic ∧
      (AmdeberhanCanMoll.necklacePolynomial (2 * m)).natDegree = 2 * m := by
  rw [Necklace.even_formula]
  let f : ℚ[X] := (1 + X) ^ (2 * m)
  let g : ℚ[X] := (1 + X ^ 2) ^ m
  have h1 : (1 + X : ℚ[X]).Monic := by
    simpa [add_comm] using (monic_X_add_C (1 : ℚ))
  have h2 : (1 + X ^ 2 : ℚ[X]).Monic := by
    simpa [add_comm] using (monic_X_pow_add_C (a := (1 : ℚ)) (n := 2) (by decide))
  have hf : f.Monic := h1.pow _
  have hg : g.Monic := h2.pow _
  have df : f.natDegree = 2 * m := by
    rw [show f = (1 + X) ^ (2 * m) by rfl, h1.natDegree_pow]
    simp
  have dg : g.natDegree = 2 * m := by
    rw [show g = (1 + X ^ 2) ^ m by rfl, h2.natDegree_pow]
    have hx : (1 + X ^ 2 : ℚ[X]).natDegree = 2 := by simp
    rw [hx, mul_comm]
  change (C (1 / 2 : ℚ) * (f + g)).Monic ∧ (C (1 / 2 : ℚ) * (f + g)).natDegree = 2 * m
  have hc : (C (1 / 2 : ℚ) * (f + g)).coeff (2 * m) = 1 := by
    rw [coeff_C_mul, coeff_add, ← df, hf.coeff_natDegree, df, ← dg, hg.coeff_natDegree]
    norm_num
  have hd : (C (1 / 2 : ℚ) * (f + g)).natDegree = 2 * m := by
    apply le_antisymm
    · rw [natDegree_C_mul (by norm_num)]
      exact (natDegree_add_le f g).trans (by rw [df, dg, max_self])
    · exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hd, hc], hd⟩

private theorem Necklace.irreducible_two :
    Irreducible (AmdeberhanCanMoll.necklacePolynomial 2) := by
  have hd := Necklace.monic_degree 1
  norm_num at hd
  apply (hd.1.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  · apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro x hx
    have hroot := (mem_roots hd.1.ne_zero).mp hx
    rw [IsRoot, show AmdeberhanCanMoll.necklacePolynomial 2 =
      C (1 / 2 : ℚ) * ((1 + X) ^ 2 + (1 + X ^ 2) ^ 1) by
        simpa using Necklace.even_formula 1, eval_mul, eval_C] at hroot
    simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
    nlinarith [sq_nonneg (x + 1 / 2)]

private theorem Necklace.irreducible_higher (k : ℕ) :
    Irreducible (AmdeberhanCanMoll.necklacePolynomial (2 * 2 ^ (k + 1))) := by
  let m : ℕ := 2 ^ (k + 1)
  let p := AmdeberhanCanMoll.necklacePolynomial (2 * m)
  rcases Necklace.monic_degree m with ⟨hp, hd⟩
  change p.Monic at hp
  change p.natDegree = 2 * m at hd
  have hpdeg : p.degree ≠ 0 := by
    rw [degree_eq_natDegree hp.ne_zero, hd]
    exact_mod_cast (show 2 * m ≠ 0 from by positivity)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) p hpdeg
  have hxi : IsIntegral ℚ x := ⟨p, hp, hx⟩
  let E := ℚ⟮x⟯
  let y : E := AdjoinSimple.gen ℚ x
  let : Algebra ℚ E := E.algebra'
  let : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hxi
  have hy : aeval y p = 0 := by
    apply (algebraMap E (AlgebraicClosure ℚ)).injective
    let f := IsScalarTower.toAlgHom ℚ E (AlgebraicClosure ℚ)
    change f (aeval y p) = f 0
    rw [← aeval_algHom_apply f, map_zero]
    exact hx
  rw [show p = AmdeberhanCanMoll.necklacePolynomial (2 * m) from rfl,
    Necklace.even_formula] at hy
  have hy' : (1 + y) ^ (2 * m) + (1 + y ^ 2) ^ m = 0 := by
    simp only [map_mul, map_add, map_pow, map_one, aeval_C, aeval_X] at hy
    exact (mul_eq_zero.mp hy).resolve_left ((_root_.map_ne_zero (algebraMap ℚ E)).mpr (by norm_num))
  have hm : m ≠ 0 := by positivity
  have hden : 1 + y ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow hm, add_zero] at hy'
    have hyneg : y = -1 := by
      have hs := eq_zero_of_pow_eq_zero hy'
      linear_combination hs
    norm_num [hyneg] at h
  -- The root equation gives a cyclotomic generator inside the field of the root.
  let z : E := (1 + y) ^ 2 / (1 + y ^ 2)
  have hz : z ^ m = -1 := by
    rw [show z = (1 + y) ^ 2 / (1 + y ^ 2) from rfl, div_pow, ← pow_mul]
    exact (div_eq_iff (pow_ne_zero _ hden)).mpr (by linear_combination hy')
  have hnot : ¬ IsSquare (AdjoinSimple.gen ℚ z * (2 - AdjoinSimple.gen ℚ z)) :=
    Necklace.adjoin_not_square k z hz
  let K := ℚ⟮z⟯
  let w : K := AdjoinSimple.gen ℚ z
  let : Algebra ℚ K := K.algebra'
  -- Completing the square excludes membership in the cyclotomic subfield.
  have hy_not_mem : y ∉ K := by
    intro hy_mem
    let a : K := ⟨y, hy_mem⟩
    have hz_cross : (1 - z) * y ^ 2 + 2 * y + (1 - z) = 0 := by
      have hc := (div_eq_iff hden).mp (show (1 + y) ^ 2 / (1 + y ^ 2) = z from rfl)
      linear_combination hc
    apply hnot
    refine ⟨(1 - w) * a + 1, ?_⟩
    apply (algebraMap K E).injective
    push_cast
    change z * (2 - z) = ((1 - z) * y + 1) * ((1 - z) * y + 1)
    linear_combination -(1 - z) * hz_cross
  let : FiniteDimensional K E := Module.Finite.right ℚ K E
  have hK_lt : 2 ≤ Module.finrank K E := by
    have hpos : 0 < Module.finrank K E := Module.finrank_pos
    have hne : Module.finrank K E ≠ 1 := by
      intro ht
      exact hy_not_mem ((IntermediateField.finrank_eq_one_iff_eq_top.mp ht).symm ▸ trivial)
    omega
  have hK_degree : Module.finrank ℚ K = m := by
    let q : ℚ[X] := X ^ m + 1
    have hq : q.Monic := by
      simpa [q] using (monic_X_pow_add_C (a := (1 : ℚ)) (n := m) hm)
    have hq0 : aeval z q = 0 := by simp [q, hz]
    rw [IntermediateField.adjoin.finrank (show IsIntegral ℚ z from ⟨q, hq, hq0⟩),
      ← minpoly.eq_of_irreducible_of_monic (Necklace.cyclotomic_two_pow (k + 1)) hq0 hq]
    simp [m]
  -- The tower degree reaches the degree of the original polynomial.
  have hdeg : p.natDegree ≤ (minpoly ℚ x).natDegree := by
    rw [hd, ← IntermediateField.adjoin.finrank hxi, ← Module.finrank_mul_finrank ℚ K E,
      hK_degree, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hK_lt
  have heq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxi) hp
    (minpoly.dvd ℚ x hx) hdeg
  change Irreducible p
  rw [heq]
  exact minpoly.irreducible hxi

theorem wishpool_solution : wishpool_target_prop := by
  intro j
  rcases j with _ | j
  · rw [pow_zero]
    have h : AmdeberhanCanMoll.necklacePolynomial 1 = 1 + X := by
      norm_num [AmdeberhanCanMoll.necklacePolynomial]
      rw [← two_mul, ← C_ofNat, ← mul_assoc, ← C_mul]
      norm_num
    rw [h]
    exact Polynomial.irreducible_of_degree_eq_one (by
      rw [add_comm, ← C_1]
      exact degree_X_add_C (1 : ℚ))
  rcases j with _ | k
  · exact Necklace.irreducible_two
  · rw [pow_succ, mul_comm]
    exact Necklace.irreducible_higher k
