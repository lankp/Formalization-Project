/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/Lifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Étale algebras lift along surjections of rings

## Main results

* `exists_etale_surjective_ker_eq_map`: let `A' → A` be a surjection of rings with kernel `I` and
  `B` an étale `A`-algebra. Then there is an étale `A'`-algebra `C` with a surjection `C → B` whose
  kernel is `IC`.
* `exists_submersivePresentation_dimension_eq_zero`: the lift of a submersive presentation of
  relative dimension `0` from `R/I` to `R`.

## Implementation notes

For `B = (A'/I)[x]/(f̄)` with invertible Jacobian determinant and lifts `f` of `f̄`, the lift is
`C = A'[x, t]/(f, tΔ - 1)`, where `Δ` is the Jacobian determinant of `f`.

## References

* [Stacks Project, Tag 04D1](https://stacks.math.columbia.edu/tag/04D1)
-/

@[expose] public section

universe u v w

open Algebra TensorProduct in
/-- Let `P₀` be a pre-submersive presentation of `S₀` over `R`, and `S` the localization of `S₀`
away from the Jacobian of `P₀`. Then the Jacobian of the induced presentation of `S` over `R` is a
unit. -/
theorem isUnit_jacobian_localizationAway_comp
    (R : Type u) [CommRing R] (S₀ : Type u) [CommRing S₀] [Algebra R S₀]
    (ι σ : Type) [Finite σ]
    (P₀ : Algebra.PreSubmersivePresentation R S₀ ι σ)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra S₀ S] [IsScalarTower R S₀ S]
    [IsLocalization.Away P₀.jacobian S] :
    IsUnit (((Algebra.PreSubmersivePresentation.localizationAway S P₀.jacobian).comp P₀).reindex
      (Equiv.sumComm ι Unit) (Equiv.sumComm σ Unit)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.jacobian_reindex,
      Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
  have hu : IsUnit (algebraMap S₀ S P₀.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit P₀.jacobian
  exact hu.mul hu

section Lift

open Algebra TensorProduct

variable {R : Type u} [CommRing R] {I : Ideal R} {Sbar : Type*} [CommRing Sbar]
  [Algebra (R ⧸ I) Sbar] {ι σ : Type} [Finite σ]
  (P : Algebra.SubmersivePresentation (R ⧸ I) Sbar ι σ) (f : σ → MvPolynomial ι R)

/-- The presentation of `R[x] ⧸ (f)` by the relations `f`, with the map `σ → ι` of `P`. -/
private noncomputable abbrev liftPresentation :
    PreSubmersivePresentation R (MvPolynomial ι R ⧸ Ideal.span (Set.range f)) ι σ :=
  Algebra.PreSubmersivePresentation.mk (Algebra.Presentation.naive (v := f)) P.map P.map_inj

variable {f} (hf : ∀ j, MvPolynomial.map (Ideal.Quotient.mk I) (f j) = P.relation j)

include hf

/-- If `f` lifts the relations of `P`, then the presentation by `f` reduces modulo `I` to one with
the relations of `P`. -/
private theorem relation_baseChange_liftPresentation :
    ((liftPresentation P f).toPresentation.baseChange (R ⧸ I)).relation = P.relation := by
  funext i
  rw [Algebra.Presentation.baseChange_relation, Ideal.Quotient.algebraMap_eq,
    show (liftPresentation P f).toPresentation = Algebra.Presentation.naive (v := f) from rfl,
    Algebra.Presentation.naive_relation]
  exact hf i

private theorem ker_baseChange_liftPresentation :
    ((liftPresentation P f).toPresentation.baseChange (R ⧸ I)).ker = P.ker := by
  rw [← Algebra.Presentation.span_range_relation_eq_ker,
    ← Algebra.Presentation.span_range_relation_eq_ker, relation_baseChange_liftPresentation P hf]

private theorem jacobiMatrix_baseChange_liftPresentation [Fintype σ] [DecidableEq σ] :
    ((liftPresentation P f).baseChange (R ⧸ I)).jacobiMatrix = P.jacobiMatrix := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  exact congr((MvPolynomial.pderiv (P.map i)
    ($(relation_baseChange_liftPresentation P hf) j)).coeff _)

/-- The ring `(R ⧸ I) ⊗[R] (R[x] ⧸ (f))` is `Sbar`, and the Jacobian determinant of `f` corresponds
to that of `P`. -/
private theorem exists_algEquiv_tmul_jacobian_eq :
    ∃ e : (R ⧸ I) ⊗[R] (MvPolynomial ι R ⧸ Ideal.span (Set.range f)) ≃ₐ[R ⧸ I] Sbar,
      e (1 ⊗ₜ[R] (liftPresentation P f).jacobian) = P.jacobian := by
  classical
  let := Fintype.ofFinite σ
  let Q := (liftPresentation P f).toPresentation.baseChange (R ⧸ I)
  let q := Ideal.quotientEquivAlgOfEq Q.Ring (ker_baseChange_liftPresentation P hf)
  refine ⟨(Q.quotientEquiv.symm.restrictScalars (R ⧸ I)).trans ((q.restrictScalars (R ⧸ I)).trans
    (P.toPresentation.quotientEquiv.restrictScalars (R ⧸ I))), ?_⟩
  change P.toPresentation.quotientEquiv (q (Q.quotientEquiv.symm _)) = _
  rw [← Algebra.PreSubmersivePresentation.baseChange_jacobian,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    jacobiMatrix_baseChange_liftPresentation P hf]
  have hQ : Q.quotientEquiv.symm (algebraMap Q.Ring _ P.jacobiMatrix.det) =
      Ideal.Quotient.mk Q.ker P.jacobiMatrix.det := by
    rw [AlgEquiv.symm_apply_eq, Algebra.Presentation.quotientEquiv_mk]
  refine (congrArg (fun x ↦ P.toPresentation.quotientEquiv (q x)) hQ).trans ?_
  rw [Ideal.quotientEquivAlgOfEq_mk, Algebra.Presentation.quotientEquiv_mk]
  exact (Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det
    P.toPreSubmersivePresentation).symm

end Lift

open Algebra TensorProduct in
/-- Let `P` be a submersive presentation of `Sbar` over `R ⧸ I`, `f` lifts of its relations to `R`,
and `S` the localization of `R[x] ⧸ (f)` away from the Jacobian determinant of `f`. Then
`(R ⧸ I) ⊗[R] S ≃ Sbar` over `R ⧸ I`. -/
theorem nonempty_tensor_algEquiv_of_map_eq_relation
    (R : Type u) [CommRing R] (I : Ideal R)
    (Sbar : Type*) [CommRing Sbar] [Algebra (R ⧸ I) Sbar]
    (ι σ : Type) [Finite σ]
    (P : Algebra.SubmersivePresentation (R ⧸ I) Sbar ι σ)
    (f : σ → MvPolynomial ι R)
    (hf : ∀ j, MvPolynomial.map (Ideal.Quotient.mk I) (f j) = P.relation j)
    (S : Type u) [CommRing S] [Algebra R S]
    [Algebra (MvPolynomial ι R ⧸ Ideal.span (Set.range f)) S]
    [IsScalarTower R (MvPolynomial ι R ⧸ Ideal.span (Set.range f)) S]
    [IsLocalization.Away
      (Algebra.PreSubmersivePresentation.mk (Algebra.Presentation.naive (v := f))
        P.map P.map_inj).jacobian S] :
    Nonempty (((R ⧸ I) ⊗[R] S) ≃ₐ[R ⧸ I] Sbar) := by
  obtain ⟨e, he⟩ := exists_algEquiv_tmul_jacobian_eq P hf
  have hu : IsUnit ((1 : R ⧸ I) ⊗ₜ[R] (liftPresentation P f).jacobian) := by
    rw [← isUnit_map_iff e, he]
    exact P.jacobian_isUnit
  exact ⟨(IsLocalization.Away.tensorProductEquivTMulRight R (R ⧸ I)
    (liftPresentation P f).jacobian S).trans
      (((IsLocalization.atUnit _ _ _ hu).symm.restrictScalars (R ⧸ I)).trans e)⟩

open Algebra TensorProduct in
/-- Let `P` be a submersive presentation of `Sbar` over `R ⧸ I` with generators `ι` and relations
`σ`. Then there are an `R`-algebra `S` with `(R ⧸ I) ⊗[R] S ≃ Sbar` and a presentation of `S` with
generators `ι ⊕ Unit`, relations `σ ⊕ Unit` and invertible Jacobian. -/
@[ega "IV 18.1.1" "special case"]
theorem exists_preSubmersivePresentation_isUnit_jacobian
    (R : Type u) [CommRing R] (I : Ideal R)
    (Sbar : Type*) [CommRing Sbar] [Algebra (R ⧸ I) Sbar]
    (ι σ : Type) [Finite σ]
    (P : Algebra.SubmersivePresentation (R ⧸ I) Sbar ι σ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (Q : Algebra.PreSubmersivePresentation R S (ι ⊕ Unit) (σ ⊕ Unit)),
      IsUnit Q.jacobian ∧ Nonempty (((R ⧸ I) ⊗[R] S) ≃ₐ[R ⧸ I] Sbar) := by
  classical
  choose f hf using fun j ↦ MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
      (P.relation j)
  let S₀ := MvPolynomial ι R ⧸ Ideal.span (Set.range f)
  let P₀ : Algebra.PreSubmersivePresentation R S₀ ι σ :=
    Algebra.PreSubmersivePresentation.mk (Algebra.Presentation.naive (v := f)) P.map P.map_inj
  let Δ₀ : S₀ := P₀.jacobian
  let S := Localization.Away Δ₀
  let Q : Algebra.PreSubmersivePresentation R S (ι ⊕ Unit) (σ ⊕ Unit) :=
    ((Algebra.PreSubmersivePresentation.localizationAway S Δ₀).comp P₀).reindex
      (Equiv.sumComm ι Unit) (Equiv.sumComm σ Unit)
  exact ⟨S, inferInstance, inferInstance, Q, isUnit_jacobian_localizationAway_comp R S₀ ι σ P₀ S,
    nonempty_tensor_algEquiv_of_map_eq_relation R I Sbar ι σ P f hf S⟩

open Algebra TensorProduct in
/-- Let `P` be a submersive presentation of relative dimension `0` of `Sbar` over `R ⧸ I`. Then
there are an `R`-algebra `S` with a submersive presentation of relative dimension `0` and an
isomorphism `(R ⧸ I) ⊗[R] S ≃ Sbar`. -/
@[ega "IV 18.1.1" "special case"]
theorem exists_submersivePresentation_dimension_eq_zero
    (R : Type u) [CommRing R] (I : Ideal R)
    (Sbar : Type*) [CommRing Sbar] [Algebra (R ⧸ I) Sbar]
    (ι σ : Type) [Finite σ] [Finite ι]
    (P : Algebra.SubmersivePresentation (R ⧸ I) Sbar ι σ) (hP : P.dimension = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (Q : Algebra.SubmersivePresentation R S (ι ⊕ Unit) (σ ⊕ Unit)),
      Q.dimension = 0 ∧ Nonempty (((R ⧸ I) ⊗[R] S) ≃ₐ[R ⧸ I] Sbar) := by
  classical
  obtain ⟨S, _, _, Q₀, hQunit, ⟨eBase⟩⟩ := exists_preSubmersivePresentation_isUnit_jacobian R I Sbar
    ι σ P
  refine ⟨S, inferInstance, inferInstance, Algebra.SubmersivePresentation.mk Q₀ hQunit, ?_, ⟨eBase⟩⟩
  have hcardσ : Nat.card σ ≤ Nat.card ι := Nat.card_le_card_of_injective _ P.map_inj
  have hPdim : P.dimension = Nat.card ι - Nat.card σ := rfl
  change Nat.card (ι ⊕ Unit) - Nat.card (σ ⊕ Unit) = 0
  rw [Nat.card_sum, Nat.card_sum]
  lia

/-- If `Sbar` is an étale `(R ⧸ I)`-algebra, then there is an étale `R`-algebra `S`, in the universe
of `R`, together with an isomorphism of `(R ⧸ I)`-algebras
`Sbar ≃ₐ[R ⧸ I] (S ⧸ I.map (algebraMap R S))`. -/
private theorem exists_etale_algEquiv_quotient_map (R : Type u) [CommRing R] (I : Ideal R)
    (Sbar : Type v) [CommRing Sbar] [Algebra (R ⧸ I) Sbar] [Algebra.Etale (R ⧸ I) Sbar] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      Nonempty (Sbar ≃ₐ[R ⧸ I] (S ⧸ I.map (algebraMap R S))) := by
  classical
  have hss : Algebra.IsStandardSmoothOfRelativeDimension 0 (R ⧸ I) Sbar :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  obtain ⟨ι, σ, _, _, P, hP⟩ := hss.out
  obtain ⟨S, _, _, Q, hQdim, ⟨eBase⟩⟩ := exists_submersivePresentation_dimension_eq_zero R I Sbar ι
    σ P hP
  exact ⟨S, inferInstance, inferInstance,
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
      (Q.isStandardSmoothOfRelativeDimension hQdim),
    ⟨eBase.symm.trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm⟩⟩

/-- Let `A' → A` be a surjection of rings with kernel `I`, and `B` an étale `A`-algebra. Then there
are an étale `A'`-algebra `C` and a surjection `C → B` of `A'`-algebras with kernel `IC`. -/
@[stacks 04D1, ega "IV 18.1.1" "special case"]
theorem exists_etale_surjective_ker_eq_map (A' : Type u) (A : Type v) (B : Type w)
    [CommRing A'] [CommRing A] [CommRing B] [Algebra A' A] [Algebra A B] [Algebra A' B]
    [IsScalarTower A' A B] (hA : Function.Surjective (algebraMap A' A)) [Algebra.Etale A B] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A' C), Algebra.Etale A' C ∧
      ∃ ψ : C →ₐ[A'] B, Function.Surjective ψ ∧
        RingHom.ker (ψ : C →+* B) = (RingHom.ker (algebraMap A' A)).map (algebraMap A' C) := by
  set I := RingHom.ker (algebraMap A' A)
  let e : A' ⧸ I ≃+* A := RingHom.quotientKerEquivOfSurjective hA
  let : Algebra (A' ⧸ I) A := (e : A' ⧸ I →+* A).toAlgebra
  let : Algebra (A' ⧸ I) B := ((algebraMap A B).comp (algebraMap (A' ⧸ I) A)).toAlgebra
  have : IsScalarTower (A' ⧸ I) A B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A' (A' ⧸ I) B := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply (A' ⧸ I) A B]
    exact IsScalarTower.algebraMap_apply A' A B _
  have : Algebra.Etale (A' ⧸ I) A := .of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)
  have : Algebra.Etale (A' ⧸ I) B := .comp _ A B
  obtain ⟨C, _, _, hC, ⟨ε⟩⟩ := exists_etale_algEquiv_quotient_map A' I B
  let ψ : C →ₐ[A'] B :=
    (ε.symm.restrictScalars A').toAlgHom.comp (Ideal.Quotient.mkₐ A' (I.map (algebraMap A' C)))
  refine ⟨C, inferInstance, inferInstance, hC, ψ, ?_, ?_⟩
  · exact ε.symm.surjective.comp Ideal.Quotient.mk_surjective
  · change RingHom.ker ((ε.symm : (C ⧸ I.map (algebraMap A' C)) ≃+* B).toRingHom.comp
      (Ideal.Quotient.mk (I.map (algebraMap A' C)))) = _
    rw [← RingHom.comap_ker,
      show RingHom.ker (ε.symm : (C ⧸ I.map (algebraMap A' C)) ≃+* B).toRingHom = ⊥ from
        (RingHom.injective_iff_ker_eq_bot _).mp ε.symm.injective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
