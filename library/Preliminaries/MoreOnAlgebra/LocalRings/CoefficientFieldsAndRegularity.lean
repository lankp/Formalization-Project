/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/LocalRings/CoefficientFieldsAndRegularity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.LocalRings.AdicFormalSmoothness
public import Preliminaries.MoreOnAlgebra.RegularLocal
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Coefficient fields, and formal smoothness of regular local algebras

Let `A` be a local algebra over a field `k`, with a residue field `K` that is separable over `k`. If
`A` is complete, `K` lifts to a subfield of `A` over `k`; if `A` is also regular, it is a power
series ring over `K`. A regular `A` is formally smooth over `k` for the topology of the maximal
ideal; in the other direction, a Noetherian local algebra that is formally smooth is regular.

## Main definitions

* `InfinitesimalLifting.FormallySmoothDiscreteMaximalIdeal`: formal smoothness over a discrete
  field.

## Main results

* `IsLocalRing.exists_residueField_algHom_section`: the coefficient field.
* `IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField`: the power series ring.
* `InfinitesimalLifting.isRegularLocalRing_of_isFormallySmooth_maximalIdeal`: formally smooth
  algebras are regular.
* `InfinitesimalLifting.isFormallySmooth_maximalIdeal_of_isRegularLocalRing`: regular algebras are
  formally smooth.

## Implementation notes

Formal smoothness for the `I`-adic topology depends only on the quotients `A ⧸ I ^ n`. So a regular
`A` can be replaced by its completion, a power series ring, and this by the polynomial ring.

## References

* [Stacks Project, Tag 0C34](https://stacks.math.columbia.edu/tag/0C34)
* [Stacks Project, Tag 0C35](https://stacks.math.columbia.edu/tag/0C35)
* [Stacks Project, Tag 07EI](https://stacks.math.columbia.edu/tag/07EI)
* [Stacks Project, Tag 07EJ](https://stacks.math.columbia.edu/tag/07EJ)
-/

@[expose] public section

open IsLocalRing

universe u v w

/-- A complete local algebra over a field `k`, whose residue field is separable over `k`, has a
coefficient field that contains `k`. See also [EGA, 0 19.5.4.4]. -/
@[stacks 0C34]
theorem IsLocalRing.exists_residueField_algHom_section
    {k : Type*} {A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hsep : Algebra.IsSeparableExtension k (IsLocalRing.ResidueField A)) :
    ∃ σ : IsLocalRing.ResidueField A →ₐ[k] A,
      (Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal A)).comp σ =
        AlgHom.id k (IsLocalRing.ResidueField A) := by
  let _ : Algebra.FormallySmooth k (IsLocalRing.ResidueField A) :=
    ((Algebra.isSeparableExtension_of_charZero_and_tfae k
      (IsLocalRing.ResidueField A)).2.out 1 6).mp hsep
  exact Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.id k (IsLocalRing.ResidueField A))

/-- A complete regular local algebra over a field `k`, whose residue field `K` is separable over `k`
is a power series ring over `K`. See also [EGA, 0 19.6.4], [EGA, 0 19.8.8] and [EGA, 0 21.9.2]. -/
@[stacks 0C35, sga "1 II 5.6" "(iii)"]
theorem IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField
    {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    [IsRegularLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hsep : Algebra.IsSeparableExtension k (IsLocalRing.ResidueField A)) :
    Nonempty
      (A ≃ₐ[k] MvPowerSeries
        (Fin (Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A)))
        (IsLocalRing.ResidueField A)) := by
  obtain ⟨σ, hσ⟩ := IsLocalRing.exists_residueField_algHom_section hsep
  let : Algebra (ResidueField A) A := σ.toAlgebra
  let : IsScalarTower k (ResidueField A) A :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (σ.commutes x).symm)
  obtain ⟨e⟩ :=
    (IsRegularLocalRing.nonempty_ringEquiv_and_algEquiv_mvPowerSeries.{v, v, v} A
      (Module.finrank (ResidueField A) (CotangentSpace A)) rfl).2
      (ResidueField A) (by
        have hr : (residue A).comp (algebraMap (ResidueField A) A) = RingHom.id _ := by
          ext x
          exact DFunLike.congr_fun hσ x
        rw [hr]
        exact Function.bijective_id)
  exact ⟨e.restrictScalars k⟩

namespace InfinitesimalLifting

/-- Formal smoothness of a homomorphism from a discrete field to a local ring with the topology of
the maximal ideal, tested on algebras of the universe `u₁`. -/
def FormallySmoothDiscreteMaximalIdeal.{u₁, v₁, w₁}
    {k : Type v₁} {A : Type w₁} [Field k] [CommRing A] [IsLocalRing A]
    (f : k →+* A) : Prop :=
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  let m := IsLocalRing.maximalIdeal A
  letI : TopologicalSpace A := m.adicTopology
  letI : IsTopologicalRing A := m.ringFilterBasis.isTopologicalRing
  letI : IsLinearTopology A A := m.isLinearTopology
  IsFormallySmooth.{u₁} f

/-- A Noetherian local algebra over a field that is formally smooth for the topology of the maximal
ideal is regular. -/
@[stacks 07EI, ega "0 19.6.5" "A regular (k'=k)", ega "0 22.5.8" "a) ⇒ A regular"]
theorem isRegularLocalRing_of_isFormallySmooth_maximalIdeal
    {k : Type v} {A : Type w} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsNoetherianRing A]
    (h : FormallySmoothDiscreteMaximalIdeal.{max v w, v, w} (algebraMap k A)) :
    IsRegularLocalRing A := by
  obtain ⟨_, hfs⟩ := h
  exact RingHom.FormallySmoothTop.isRegularLocalRing_of_maximalIdeal.{v, w} hfs

/-- The ideal generated by the variables is maximal in a polynomial ring over a field. -/
private theorem isMaximal_idealOfVars (K σ : Type*) [Field K] :
    (MvPolynomial.idealOfVars σ K).IsMaximal := by
  have h : MvPolynomial.idealOfVars σ K = RingHom.ker (MvPolynomial.constantCoeff (R := K)) := by
    ext p
    rw [← pow_one (MvPolynomial.idealOfVars σ K), MvPolynomial.mem_pow_idealOfVars_iff']
    simp [MvPolynomial.constantCoeff_eq, Finsupp.degree_eq_zero_iff]
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ fun x ↦ ⟨.C x, MvPolynomial.constantCoeff_C σ x⟩

/-- The polynomial ring and the power series ring have the same quotients by powers. -/
private theorem bijectiveModPow_mvPowerSeries (K σ : Type*) [Field K] [Finite σ] :
    BijectiveModPow (algebraMap (MvPolynomial σ K) (MvPowerSeries σ K))
      (MvPolynomial.idealOfVars σ K) (maximalIdeal (MvPowerSeries σ K)) := by
  let J := MvPolynomial.idealOfVars σ K
  let c := MvPowerSeries.toAdicCompletionAlgEquiv σ K
  let e : AdicCompletion J (MvPolynomial σ K) ≃+* MvPowerSeries σ K := c.symm.toRingEquiv
  have hJ : J.FG := MvPolynomial.idealOfVars_fg σ K
  have : J.IsMaximal := isMaximal_idealOfVars K σ
  have := AdicCompletion.isMaximal_map_of_le J J le_rfl hJ
  have hM : (J.map (algebraMap _ (AdicCompletion J (MvPolynomial σ K)))).map (e : _ →+* _) =
      maximalIdeal (MvPowerSeries σ K) :=
    eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  have he : (e : _ →+* MvPowerSeries σ K).comp
      (algebraMap (MvPolynomial σ K) (AdicCompletion J (MvPolynomial σ K))) =
      algebraMap (MvPolynomial σ K) (MvPowerSeries σ K) := RingHom.ext c.symm.commutes
  have H := (bijectiveModPow_adicCompletion J hJ).comp_equiv e
  rwa [hM, he] at H

/-- A power series ring over a separable extension `K` of `k` is formally smooth for the topology of
the maximal ideal. -/
private theorem formallySmoothNAdic_mvPowerSeries (k K σ : Type*) [Field k] [Field K] [Algebra k K]
    [Finite σ] [Algebra.FormallySmooth k K] :
    RingHom.FormallySmoothNAdic.{u} (algebraMap k (MvPowerSeries σ K))
      (maximalIdeal (MvPowerSeries σ K)) := by
  have : Algebra.FormallySmooth k (MvPolynomial σ K) := .comp k K _
  have h : (algebraMap (MvPolynomial σ K) (MvPowerSeries σ K)).comp
      (algebraMap k (MvPolynomial σ K)) = algebraMap k (MvPowerSeries σ K) := by
    ext1 x
    rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    exact MvPolynomial.coe_C _
  rw [← h]
  exact (bijectiveModPow_mvPowerSeries K σ).formallySmoothNAdic (formallySmoothNAdic_algebraMap _)

/-- The residue field of the completion is separable if that of the ring is. -/
private theorem isSeparableExtension_residueField_adicCompletion {k A : Type*} [Field k]
    [CommRing A] [Algebra k A] [IsLocalRing A] [IsNoetherianRing A]
    (h : Algebra.IsSeparableExtension k (ResidueField A)) :
    Algebra.IsSeparableExtension k (ResidueField (AdicCompletion (maximalIdeal A) A)) := by
  let e : ResidueField A ≃ₐ[k] ResidueField (AdicCompletion (maximalIdeal A) A) :=
    { RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective A) with
      commutes' x := by
        simp [IsScalarTower.algebraMap_apply k A (ResidueField A),
          IsScalarTower.algebraMap_apply k (AdicCompletion (maximalIdeal A) A) (ResidueField _),
          IsScalarTower.algebraMap_apply k A (AdicCompletion (maximalIdeal A) A)] }
  rw [← Algebra.FormallySmooth.iff_isSeparableExtension] at h ⊢
  exact .of_equiv e

/-- A regular local algebra over a field, with a separable residue field, is formally smooth for the
topology of the maximal ideal. -/
@[stacks 07EJ]
theorem isFormallySmooth_maximalIdeal_of_isRegularLocalRing
    {k : Type v} {A : Type w} [Field k] [CommRing A] [Algebra k A]
    [IsRegularLocalRing A]
    (hsep : Algebra.IsSeparableExtension k (IsLocalRing.ResidueField A)) :
    FormallySmoothDiscreteMaximalIdeal.{u, v, w} (algebraMap k A) := by
  let C := AdicCompletion (maximalIdeal A) A
  have hC : Algebra.IsSeparableExtension k (ResidueField C) :=
    isSeparableExtension_residueField_adicCompletion hsep
  have : IsRegularLocalRing C := isRegularLocalRing_iff_adicCompletion_maximalIdeal.1 inferInstance
  have : Algebra.FormallySmooth k (ResidueField C) :=
    (Algebra.FormallySmooth.iff_isSeparableExtension k _).2 hC
  obtain ⟨e⟩ := IsRegularLocalRing.exists_algEquiv_mvPowerSeries_residueField hC
  have H := (bijectiveModPow_adicCompletion _ (maximalIdeal A).fg_of_isNoetherianRing).comp_equiv
    e.toRingEquiv
  rw [← AdicCompletion.maximalIdeal_eq_map, map_maximalIdeal_of_surjective _ e.surjective] at H
  let B := MvPowerSeries (Fin (Module.finrank (ResidueField C) (CotangentSpace C))) (ResidueField C)
  have h : ((e.toRingEquiv : C →+* B).comp (algebraMap A C)).comp (algebraMap k A) =
      algebraMap k B := RingHom.ext e.commutes
  have hA := H.of_formallySmoothNAdic_comp.{u} (φ := algebraMap k A)
    (h ▸ formallySmoothNAdic_mvPowerSeries k _ _)
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace A := (maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (maximalIdeal A).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology A A := (maximalIdeal A).isLinearTopology
  exact (isFormallySmooth_iff_formallySmoothNAdic _ _ rfl).2 hA

end InfinitesimalLifting
