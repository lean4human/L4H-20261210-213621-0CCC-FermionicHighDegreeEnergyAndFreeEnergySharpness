import Mathlib

open Matrix NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder CStarAlgebra

open Classical in
def wishpool_target_prop : Prop :=
  -- Jordan–Wigner operators on the occupation basis.
  let Assignment (N : ℕ) := Fin N → Bool
  let FullOperator (N : ℕ) := Matrix (Assignment N) (Assignment N) ℂ
  let qubitZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let fermionWord {N : ℕ} (j i : Fin N) : Matrix Bool Bool ℂ :=
    if i < j then qubitZ.submatrix finTwoEquiv.symm finTwoEquiv.symm
    else if i = j then Matrix.single false true (1 : ℂ) else 1
  let tensorOp {N : ℕ} (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
    Matrix.of fun x y => ∏ i, M i (x i) (y i)
  let fullC {N : ℕ} (j : Fin N) : FullOperator N :=
    (tensorOp (fun i => (fermionWord j i).submatrix finTwoEquiv finTwoEquiv)).submatrix
      (fun (s : Assignment N) (i : Fin N) => finTwoEquiv.symm (s i))
      (fun (s : Assignment N) (i : Fin N) => finTwoEquiv.symm (s i))
  let majorana {N : ℕ} (j : Fin N) (b : Bool) : FullOperator N :=
    if b then Complex.I • (fullC j - (fullC j)ᴴ) else fullC j + (fullC j)ᴴ
  let numberOperator (N : ℕ) : FullOperator N :=
    ∑ j : Fin N, (fullC j)ᴴ * fullC j
  let numberParity (N : ℕ) : FullOperator N :=
    exp ((Real.pi * Complex.I) • numberOperator N)
  let quadraticEdge {n m : ℕ} (v w : Fin n)
      (K : Matrix (Fin m × Bool) (Fin m × Bool) ℝ) :
      CStarMatrix (Assignment (n*m)) (Assignment (n*m)) ℂ :=
    CStarMatrix.ofMatrix (Complex.I • ∑ p : Fin m × Bool, ∑ q : Fin m × Bool,
      (K p q : ℂ) • (majorana (finProdFinEquiv (v,p.1)) p.2 *
        majorana (finProdFinEquiv (w,q.1)) q.2))
  let averagedHamiltonian {n m : ℕ} (G : SimpleGraph (Fin n))
      (K : G.edgeSet → Matrix (Fin m × Bool) (Fin m × Bool) ℝ) :
      CStarMatrix (Assignment (n*m)) (Assignment (n*m)) ℂ :=
    (G.edgeFinset.card : ℝ)⁻¹ • ∑ e : G.edgeSet, quadraticEdge e.val.out.1 e.val.out.2 (K e)
  let admissibleEdges {n m : ℕ} (G : SimpleGraph (Fin n))
      (K : G.edgeSet → Matrix (Fin m × Bool) (Fin m × Bool) ℝ) : Prop :=
    ∀ e : G.edgeSet,
      IsSelfAdjoint (quadraticEdge e.val.out.1 e.val.out.2 (K e)) ∧
      ‖quadraticEdge e.val.out.1 e.val.out.2 (K e)‖ ≤ 1 ∧
      Commute (quadraticEdge e.val.out.1 e.val.out.2 (K e))
        (CStarMatrix.ofMatrix (numberParity (n*m)))
  -- Density states, site tensor products and one-site partial traces.
  let DensityState (ι : Type) [Fintype ι] [DecidableEq ι] :=
    {rho : CStarMatrix ι ι ℂ // 0 ≤ rho ∧ Matrix.trace rho = 1}
  let siteProduct (n m : ℕ) (states : Fin n → DensityState (Assignment m)) :
      DensityState (Assignment (n*m)) := by
    classical
    let e : Assignment (n*m) ≃ (Fin n → Assignment m) :=
      (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
        (Equiv.curry (Fin n) (Fin m) Bool)
    let M : Matrix (Fin n → Assignment m) (Fin n → Assignment m) ℂ :=
      fun x y => ∏ v, (states v).val (x v) (y v)
    have hM : M.PosSemidef := by
      let B : Fin n → Matrix (Assignment m) (Assignment m) ℂ :=
        fun v => CFC.sqrt (CStarMatrix.ofMatrix.symm (states v).val)
      let T : Matrix (Fin n → Assignment m) (Fin n → Assignment m) ℂ :=
        fun x y => ∏ v, B v (x v) (y v)
      have hroot (v : Fin n) : B v * (B v)ᴴ =
          (CStarMatrix.ofMatrix.symm (states v).val) := by
        have hs : (B v)ᴴ = B v :=
          (CFC.sqrt_nonneg (CStarMatrix.ofMatrix.symm (states v).val)).isSelfAdjoint.star_eq
        rw [hs]
        exact CFC.sqrt_mul_sqrt_self (CStarMatrix.ofMatrix.symm (states v).val)
          (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm (states v).property.1)
      have hfactor : T * Tᴴ = M := by
        ext x y
        change (∑ z : Fin n → Assignment m,
          (∏ v, B v (x v) (z v)) * star (∏ v, B v (y v) (z v))) =
          ∏ v, (states v).val (x v) (y v)
        simp_rw [star_prod, ← Finset.prod_mul_distrib]
        rw [(Fintype.prod_sum (fun (v : Fin n) (z : Assignment m) =>
          B v (x v) z * star (B v (y v) z))).symm]
        apply Finset.prod_congr rfl
        intro v _
        exact congrArg (fun K : Matrix (Assignment m) (Assignment m) ℂ => K (x v) (y v)) (hroot v)
      rw [← hfactor]
      exact Matrix.posSemidef_self_mul_conjTranspose T
    have hPos : 0 ≤ CStarMatrix.ofMatrix (M.submatrix e e) :=
      map_nonneg CStarMatrix.ofMatrixStarAlgEquiv (hM.submatrix e).nonneg
    have hTrace : Matrix.trace (M.submatrix e e) = 1 := by
      change (∑ x : Assignment (n*m), M (e x) (e x)) = 1
      rw [e.sum_comp (fun x => M x x)]
      change (∑ x : Fin n → Assignment m, ∏ v, (states v).val (x v) (x v)) = 1
      rw [(Fintype.prod_sum (fun (v : Fin n) (x : Assignment m) => (states v).val x x)).symm]
      have ht (v : Fin n) : (∑ x : Assignment m, (states v).val x x) = 1 :=
        (states v).property.2
      simp only [ht, Finset.prod_const_one]
    exact ⟨CStarMatrix.ofMatrix (M.submatrix e e), hPos, hTrace⟩
  let partialTraceRight {A B : Type} [Fintype B]
      (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
    fun a c => ∑ b, joint (a, b) (c, b)
  let marginalRight {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (rho : DensityState (A × B)) : DensityState A := by
    have hPos : 0 ≤ CStarMatrix.ofMatrix (partialTraceRight rho.val) := by
      have h : (CStarMatrix.ofMatrix.symm rho.val).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp
          (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm rho.property.1)
      have heq : partialTraceRight rho.val =
          ∑ b : B, (CStarMatrix.ofMatrix.symm rho.val).submatrix (fun a => (a, b)) (fun a => (a, b)) := by
        ext a c
        simp [partialTraceRight, Matrix.sum_apply, Matrix.submatrix_apply]
      apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
      apply Matrix.PosSemidef.nonneg
      rw [heq]
      exact Matrix.posSemidef_sum _ (fun b _ => h.submatrix (fun a => (a, b)))
    have hTrace : Matrix.trace (partialTraceRight rho.val) = 1 := by
      have htrace : Matrix.trace (partialTraceRight rho.val) = Matrix.trace rho.val := by
        simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight]
        exact (Fintype.sum_prod_type fun p : A × B => rho.val p p).symm
      exact htrace.trans rho.property.2
    exact ⟨CStarMatrix.ofMatrix (partialTraceRight rho.val), hPos, hTrace⟩
  let oneSiteMarginal (n m : ℕ) (v : Fin n)
      (rho : DensityState (Assignment (n*m))) : DensityState (Assignment m) := by
    classical
    let e : Assignment (n*m) ≃ (Assignment m × ({w : Fin n // w ≠ v} → Assignment m)) :=
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
        (Equiv.curry (Fin n) (Fin m) Bool)).trans (Equiv.funSplitAt v (Assignment m))
    let R := (CStarMatrix.ofMatrix.symm rho.val).submatrix e.symm e.symm
    have hR : R.PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp
        (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm rho.property.1)).submatrix e.symm
    have htr : Matrix.trace R = 1 := by
      change (∑ p, (CStarMatrix.ofMatrix.symm rho.val) (e.symm p) (e.symm p)) = 1
      rw [e.symm.sum_comp (fun x => (CStarMatrix.ofMatrix.symm rho.val) x x)]
      exact rho.property.2
    exact marginalRight ⟨CStarMatrix.ofMatrix R,
      map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hR.nonneg, htr⟩
  let physicalState {n m : ℕ} (rho : DensityState (Assignment (n*m))) : Prop :=
    Commute rho.val (CStarMatrix.ofMatrix (numberParity (n*m)))
  let physicalProduct {n m : ℕ} (rho : DensityState (Assignment (n*m))) : Prop :=
    ∃ states : Fin n → DensityState (Assignment m),
      (∀ v, Commute (states v).val (CStarMatrix.ofMatrix (numberParity m))) ∧
      rho = siteProduct n m states
  -- Gibbs normalization, energy and entropy.
  let partitionFunction {ι : Type} [Fintype ι] [DecidableEq ι]
      (H : CStarMatrix ι ι ℂ) : ℝ :=
    (Matrix.trace (CStarMatrix.ofMatrix.symm (exp H))).re
  let gibbsState {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (H : CStarMatrix ι ι ℂ) (hH : IsSelfAdjoint H) : DensityState ι := by
    have hExp : IsStrictlyPositive (exp H) := by
      let : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) := .restrictScalars ℚ ℂ _
      exact (NormedSpace.isUnit_exp H).isStrictlyPositive hH.exp_nonneg
    have hNonneg : 0 ≤ CStarMatrix.ofMatrix.symm (exp H) :=
      map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm hExp.nonneg
    have hPosDef : (CStarMatrix.ofMatrix.symm (exp H)).PosDef :=
      (Matrix.nonneg_iff_posSemidef.mp hNonneg).posDef_iff_isUnit.mpr
        (hExp.isUnit.map (CStarMatrix.ofMatrixRingEquiv (n := ι) (A := ℂ)).symm.toMonoidHom)
    have hTrace := Complex.pos_iff.mp hPosDef.trace_pos
    have hZ : 0 < partitionFunction H := hTrace.1
    have hTraceEq : Matrix.trace (CStarMatrix.ofMatrix.symm (exp H)) = (partitionFunction H : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hTrace.2.symm
    have hNormalizedTrace : Matrix.trace ((partitionFunction H)⁻¹ • CStarMatrix.ofMatrix.symm (exp H)) = 1 := by
      rw [Matrix.trace_smul, hTraceEq]
      simp [Complex.real_smul, ne_of_gt hZ]
    exact ⟨(partitionFunction H)⁻¹ • exp H,
      (IsStrictlyPositive.smul (inv_pos.mpr hZ) hExp).nonneg, hNormalizedTrace⟩
  let meanEnergy {ι : Type} [Fintype ι] [DecidableEq ι]
      (H : CStarMatrix ι ι ℂ) (rho : DensityState ι) : ℝ :=
    (Matrix.trace (CStarMatrix.ofMatrix.symm (H * rho.val))).re
  let vonNeumannEntropy {ι : Type} [Fintype ι] [DecidableEq ι] (rho : DensityState ι) : ℝ :=
    -(Matrix.trace (rho.val * CFC.log rho.val)).re
  let thermalState {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (H : CStarMatrix ι ι ℂ) (hH : IsSelfAdjoint H) (beta : ℝ) : DensityState ι :=
    gibbsState ((-beta) • H) ((IsSelfAdjoint.all (-beta)).smul hH)
  let energyGap {n m : ℕ} (H : CStarMatrix (Assignment (n*m)) (Assignment (n*m)) ℂ) : ℝ :=
    sInf {x : ℝ | ∃ rho : DensityState (Assignment (n*m)),
      physicalProduct rho ∧ x = meanEnergy H rho} -
    sInf {x : ℝ | ∃ rho : DensityState (Assignment (n*m)),
      physicalState rho ∧ x = meanEnergy H rho}
  let freeEnergy {n m : ℕ} (H : CStarMatrix (Assignment (n*m)) (Assignment (n*m)) ℂ)
      (beta : ℝ) (rho : DensityState (Assignment (n*m))) : ℝ :=
    meanEnergy H rho - vonNeumannEntropy rho / beta
  let freeGap {n m : ℕ} (H : CStarMatrix (Assignment (n*m)) (Assignment (n*m)) ℂ)
      (hH : IsSelfAdjoint H) (beta : ℝ) : ℝ :=
    let rho := thermalState H hH beta
    let sigma := siteProduct n m (fun v => oneSiteMarginal n m v rho)
    freeEnergy H beta sigma - freeEnergy H beta rho
  ∀ m : ℕ, 1 ≤ m → ∀ c : ℝ, c < 1 → ∀ D₀ : ℕ,
    ∃ n D : ℕ, ∃ G : SimpleGraph (Fin n),
    ∃ K : G.edgeSet → Matrix (Fin m × Bool) (Fin m × Bool) ℝ,
    ∃ hH : IsSelfAdjoint (averagedHamiltonian G K),
      1 ≤ n ∧ D₀ ≤ D ∧ 1 ≤ D ∧ G.IsRegularOfDegree D ∧ admissibleEdges G K ∧
      energyGap (averagedHamiltonian G K) = Real.sqrt ((2*m : ℕ) / (D : ℝ)) ∧
      ∃ beta : ℝ, 0 < beta ∧
        freeGap (averagedHamiltonian G K) hH beta > c * Real.sqrt ((2*m : ℕ) / (D : ℝ))
