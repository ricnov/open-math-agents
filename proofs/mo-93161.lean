import OMAStatements.S_mo_93161

namespace OMA
open Matrix
open scoped MatrixOrder

variable {n : ℕ}

lemma tr_of_pd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  have h := hA.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

lemma tr_of_psd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  have h := hA.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

lemma sqrt_pd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have h1 : IsStrictlyPositive A := Matrix.isStrictlyPositive_iff_posDef.mpr hA
  exact Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt A h1)

lemma sqrt_sq' {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)

lemma inv_mul_pd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

lemma mul_inv_pd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

lemma inv_tr_pd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : (A⁻¹)ᵀ = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, tr_of_pd hA]

lemma inv_pd' {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : A⁻¹.PosDef := hA.inv

/-- The facts about the geometric mean used below. -/
lemma gm_facts {U Ω : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosDef) (hΩ : Ω.PosDef) :
    ∃ s g : Matrix (Fin n) (Fin n) ℝ, s.PosDef ∧ g.PosDef ∧ s * s = U ∧
      OMA.S_mo_93161.geomMean U Ω = s * g * s ∧
      OMA.S_mo_93161.Kstar U Ω = s⁻¹ * g * s ∧
      g * g = s⁻¹ * Ω * s⁻¹ := by
  set s := CFC.sqrt U with hs_def
  have hs : s.PosDef := sqrt_pd hU
  have hss : s * s = U := sqrt_sq' hU.posSemidef
  have hsi : (s⁻¹).PosDef := hs.inv
  set Mm := s⁻¹ * Ω * s⁻¹ with hMm
  have hMpd : Mm.PosDef := by
    have hinj : Function.Injective (s⁻¹).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr hsi.isUnit
    have := hΩ.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, tr_of_pd hsi] at this
  set g := CFC.sqrt Mm with hg_def
  have hg : g.PosDef := sqrt_pd hMpd
  have hgg : g * g = Mm := sqrt_sq' hMpd.posSemidef
  refine ⟨s, g, hs, hg, hss, rfl, ?_, hgg⟩
  have hUi : U⁻¹ = s⁻¹ * s⁻¹ := by rw [← hss, Matrix.mul_inv_rev]
  show U⁻¹ * (s * g * s) = s⁻¹ * g * s
  rw [hUi]
  calc s⁻¹ * s⁻¹ * (s * g * s) = s⁻¹ * (s⁻¹ * s) * g * s := by simp only [Matrix.mul_assoc]
    _ = s⁻¹ * g * s := by rw [inv_mul_pd hs, Matrix.mul_one]

/-- Completion of squares for the expected cost. -/
lemma complete_sq (U Ω X Ks K P S : Matrix (Fin n) (Fin n) ℝ) (hUKs : U * Ks = X)
    (hKsU : Ksᵀ * U = X) (hKsUKs : Ksᵀ * U * Ks = Ω) (hS : K * P + P * Kᵀ = S) :
    ((Ω + Kᵀ * U * K) * P).trace = (X * S).trace + ((K - Ks)ᵀ * U * (K - Ks) * P).trace := by
  have e1 : (Kᵀ * U * Ks * P).trace = (Kᵀ * X * P).trace := by rw [Matrix.mul_assoc Kᵀ U Ks, hUKs]
  have e2 : (Ksᵀ * U * K * P).trace = (X * K * P).trace := by rw [hKsU]
  have e3 : (Ksᵀ * U * Ks * P).trace = (Ω * P).trace := by rw [hKsUKs]
  have e4 : (X * S).trace = (X * K * P).trace + (Kᵀ * X * P).trace := by
    rw [← hS, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle X P Kᵀ]
  have e5 : ((K - Ks)ᵀ * U * (K - Ks) * P).trace = (Kᵀ * U * K * P).trace
      - (Kᵀ * U * Ks * P).trace - (Ksᵀ * U * K * P).trace + (Ksᵀ * U * Ks * P).trace := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  have e6 : ((Ω + Kᵀ * U * K) * P).trace = (Ω * P).trace + (Kᵀ * U * K * P).trace := by
    rw [Matrix.add_mul, Matrix.trace_add]
  rw [e6, e5, e4, e1, e2, e3]
  ring

lemma trace_mul_psd_nonneg {Q P : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hP : P.PosSemidef) : 0 ≤ (Q * P).trace := by
  set r := CFC.sqrt P
  have hr : r.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hrr : r * r = P := sqrt_sq' hP
  have h1 : (Q * P).trace = (rᴴ * Q * r).trace := by
    rw [← hrr, conjTranspose_eq_transpose_of_trivial, tr_of_psd hr, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle Q r r]
  rw [h1]
  exact (hQ.conjTranspose_mul_mul_same r).trace_nonneg

lemma quad_nonneg {U P : Matrix (Fin n) (Fin n) ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hU : U.PosDef) (hP : P.PosSemidef) : 0 ≤ (Aᵀ * U * A * P).trace := by
  have hQ : (Aᵀ * U * A).PosSemidef := by
    have := hU.posSemidef.conjTranspose_mul_mul_same A
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  exact trace_mul_psd_nonneg hQ hP

lemma quad_eq_zero {U P : Matrix (Fin n) (Fin n) ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hU : U.PosDef) (hP : P.PosDef) (h0 : (Aᵀ * U * A * P).trace = 0) : A = 0 := by
  set r := CFC.sqrt P
  set u := CFC.sqrt U
  have hr : r.PosDef := sqrt_pd hP
  have hu : u.PosDef := sqrt_pd hU
  have hrr : r * r = P := sqrt_sq' hP.posSemidef
  have huu : u * u = U := sqrt_sq' hU.posSemidef
  set B := u * A * r
  have hB : Bᴴ * B = r * Aᵀ * U * A * r := by
    simp only [B, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, tr_of_pd hr,
      tr_of_pd hu, ← huu]
    simp only [Matrix.mul_assoc]
  have htr : (Bᴴ * B).trace = 0 := by
    rw [hB, ← h0, ← hrr]
    rw [show r * Aᵀ * U * A * r = r * (Aᵀ * U * A * r) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm r]
    simp only [Matrix.mul_assoc]
  have hB0 : Bᴴ * B = 0 := (posSemidef_conjTranspose_mul_self B).trace_eq_zero_iff.mp htr
  have hB00 : B = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hB0
  have : A = u⁻¹ * B * r⁻¹ := by
    simp only [B, ← Matrix.mul_assoc, inv_mul_pd hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_inv_pd hr, Matrix.mul_one]
  rw [this, hB00, Matrix.mul_zero, Matrix.zero_mul]

lemma pd_of_lyap {K P S : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hS : S.PosDef)
    (hL : K * P + P * Kᵀ = S) : P.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hP.1 fun x hx => ?_
  rcases (hP.dotProduct_mulVec_nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    have hPx : P *ᵥ x = 0 := (hP.dotProduct_mulVec_zero_iff x).mp h.symm
    have hxP : x ᵥ* P = 0 := by
      rw [← Matrix.mulVec_transpose, tr_of_psd hP, hPx]
    have h2 := hS.dotProduct_mulVec_pos hx
    rw [← hL, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hPx, Matrix.mulVec_zero, dotProduct_zero, zero_add, Matrix.dotProduct_mulVec] at h2
    simp only [star_trivial] at h2
    rw [hxP, zero_dotProduct] at h2
    exact lt_irrefl _ h2

/-- A symmetric solution of `g R + R g = T` is positive semidefinite when `g` is positive definite
and `T` positive semidefinite. -/
lemma psd_of_sylv {g R T : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hT : T.PosSemidef)
    (hR : R.IsHermitian) (hL : g * R + R * g = T) : R.PosSemidef := by
  classical
  rw [hR.posSemidef_iff_eigenvalues_nonneg]
  intro i
  set v : Fin n → ℝ := ⇑(hR.eigenvectorBasis i) with hv_def
  set lam := hR.eigenvalues i
  have hRv : R *ᵥ v = lam • v := hR.mulVec_eigenvectorBasis i
  have hv0 : v ≠ 0 := by
    intro h
    apply hR.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    simpa [hv_def] using congrFun h j
  have hgpos : 0 < v ⬝ᵥ (g *ᵥ v) := by
    simpa using hg.dotProduct_mulVec_pos hv0
  have hTnn : 0 ≤ v ⬝ᵥ (T *ᵥ v) := by
    simpa using hT.dotProduct_mulVec_nonneg v
  have hRt : Rᵀ = R := by
    have h := hR
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hvR : v ᵥ* R = lam • v := by
    rw [← Matrix.mulVec_transpose, hRt, hRv]
  have key : v ⬝ᵥ (T *ᵥ v) = 2 * lam * (v ⬝ᵥ (g *ᵥ v)) := by
    rw [← hL, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hRv, Matrix.mulVec_smul, dotProduct_smul, Matrix.dotProduct_mulVec v R, hvR, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  show 0 ≤ lam
  by_contra hneg0
  have hneg := not_le.1 hneg0
  have : 2 * lam * (v ⬝ᵥ (g *ᵥ v)) < 0 := by
    have := mul_pos (by norm_num : (0:ℝ) < 2) hgpos
    nlinarith
  linarith

/-- Existence of a positive semidefinite solution of `g R + R g = T`. -/
lemma sylv_exists {g T : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hT : T.PosSemidef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R.PosSemidef ∧ g * R + R * g = T := by
  classical
  set V : Matrix (Fin n) (Fin n) ℝ := (hg.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d := hg.1.eigenvalues
  have hd : ∀ i, 0 < d i := hg.eigenvalues_pos
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self hg.1.eigenvectorUnitary
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self hg.1.eigenvectorUnitary
  have hspec : g = V * diagonal d * star V := by
    have h := hg.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [d, V] using h
  set T2 := star V * T * V
  set Rt : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => T2 i j / (d i + d j)
  set R := V * Rt * star V
  have hDR : diagonal d * Rt + Rt * diagonal d = T2 := by
    ext i j
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Rt, Matrix.of_apply]
    have : d i + d j ≠ 0 := (add_pos (hd i) (hd j)).ne'
    field_simp
  have hL : g * R + R * g = T := by
    have e1 : g * R = V * (diagonal d * Rt) * star V := by
      rw [hspec]
      simp only [R, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hVV, Matrix.one_mul]
    have e2 : R * g = V * (Rt * diagonal d) * star V := by
      rw [hspec]
      simp only [R, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hVV, Matrix.one_mul]
    rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hDR]
    simp only [T2, Matrix.mul_assoc]
    rw [hVV', Matrix.mul_one, ← Matrix.mul_assoc, hVV', Matrix.one_mul]
  have hTt : Tᵀ = T := tr_of_psd hT
  have hT2 : T2ᵀ = T2 := by
    simp only [T2, Matrix.transpose_mul, hTt, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hRt : Rtᵀ = Rt := by
    ext i j
    simp only [Matrix.transpose_apply, Rt, Matrix.of_apply]
    rw [show T2 j i = T2ᵀ i j from rfl, hT2, add_comm]
  have hRherm : R.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [R, Matrix.transpose_mul, hRt, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]
  exact ⟨R, psd_of_sylv hg hT hRherm hL, hL⟩

end OMA

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_93161.main := by
  intro n m Ω U Sg hΩ hU
  obtain ⟨s, g, hs, hg, hss, hX, hK, hgg⟩ := OMA.gm_facts hU hΩ
  have hst : sᵀ = s := OMA.tr_of_pd hs
  have hgt : gᵀ = g := OMA.tr_of_pd hg
  have hsit : (s⁻¹)ᵀ = s⁻¹ := OMA.inv_tr_pd hs
  have hsi : s⁻¹ * s = 1 := OMA.inv_mul_pd hs
  have his : s * s⁻¹ = 1 := OMA.mul_inv_pd hs
  set Ks := OMA.S_mo_93161.Kstar U Ω with hKs_def
  set X := s * g * s with hX_def
  set S := Sg * Sgᵀ with hS_def
  have hKt : Ksᵀ = s * g * s⁻¹ := by
    rw [hK]; simp only [Matrix.transpose_mul, hst, hgt, hsit, Matrix.mul_assoc]
  have hUKs : U * Ks = X := by
    rw [hK, ← hss]
    calc s * s * (s⁻¹ * g * s) = s * (s * s⁻¹) * g * s := by simp only [Matrix.mul_assoc]
      _ = X := by rw [his, Matrix.mul_one]
  have hKsU : Ksᵀ * U = X := by
    rw [hKt, ← hss]
    calc s * g * s⁻¹ * (s * s) = s * g * (s⁻¹ * s) * s := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hsi, Matrix.mul_one]
  have hKsUKs : Ksᵀ * U * Ks = Ω := by
    rw [hKsU, hK]
    calc s * g * s * (s⁻¹ * g * s) = s * g * (s * s⁻¹) * g * s := by simp only [Matrix.mul_assoc]
      _ = s * (g * g) * s := by rw [his, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (s * s⁻¹) * Ω * (s⁻¹ * s) := by rw [hgg]; simp only [Matrix.mul_assoc]
      _ = Ω := by rw [his, hsi, Matrix.one_mul, Matrix.mul_one]
  have hSpsd : S.PosSemidef := by
    have := posSemidef_self_mul_conjTranspose Sg
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  -- the cost under any invariant law, after completing the square
  have hcost : ∀ K P, K * P + P * Kᵀ = S → OMA.S_mo_93161.cost Ω U K P =
      (X * S).trace + ((K - Ks)ᵀ * U * (K - Ks) * P).trace := fun K P hL =>
    OMA.complete_sq U Ω X Ks K P S hUKs hKsU hKsUKs hL
  have hcost0 : ∀ P₀, Ks * P₀ + P₀ * Ksᵀ = S → OMA.S_mo_93161.cost Ω U Ks P₀ = (X * S).trace := by
    intro P₀ hL
    rw [hcost Ks P₀ hL]
    simp only [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- the optimal feedback has an invariant law
    have hT : (s * S * s).PosSemidef := by
      have := hSpsd.conjTranspose_mul_mul_same s
      rwa [conjTranspose_eq_transpose_of_trivial, hst] at this
    obtain ⟨R, hR, hRL⟩ := OMA.sylv_exists hg hT
    refine ⟨s⁻¹ * R * s⁻¹, ?_, ?_⟩
    · have := hR.conjTranspose_mul_mul_same s⁻¹
      rwa [conjTranspose_eq_transpose_of_trivial, hsit] at this
    · rw [hKt, hK]
      calc s⁻¹ * g * s * (s⁻¹ * R * s⁻¹) + s⁻¹ * R * s⁻¹ * (s * g * s⁻¹)
          = s⁻¹ * g * (s * s⁻¹) * R * s⁻¹ + s⁻¹ * R * (s⁻¹ * s) * g * s⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = s⁻¹ * (g * R + R * g) * s⁻¹ := by
            rw [his, hsi, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
        _ = (s⁻¹ * s) * S * (s * s⁻¹) := by rw [hRL]; simp only [Matrix.mul_assoc]
        _ = S := by rw [hsi, his, Matrix.one_mul, Matrix.mul_one]
  · -- optimality
    intro P₀ hP₀ K P hP
    obtain ⟨_, hL₀⟩ := hP₀
    obtain ⟨hPpsd, hL⟩ := hP
    rw [hcost0 P₀ hL₀, hcost K P hL]
    linarith [OMA.quad_nonneg (K - Ks) hU hPpsd]
  · -- uniqueness for non-degenerate noise
    intro hSpd P₀ hP₀ K P hP heq
    obtain ⟨_, hL₀⟩ := hP₀
    obtain ⟨hPpsd, hL⟩ := hP
    have hPpd : P.PosDef := OMA.pd_of_lyap hPpsd hSpd hL
    rw [hcost0 P₀ hL₀, hcost K P hL] at heq
    have h0 : ((K - Ks)ᵀ * U * (K - Ks) * P).trace = 0 := by linarith
    exact sub_eq_zero.mp (OMA.quad_eq_zero (K - Ks) hU hPpd h0)
