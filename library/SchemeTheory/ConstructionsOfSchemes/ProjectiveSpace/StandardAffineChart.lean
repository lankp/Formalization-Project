/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/StandardAffineChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import SchemeTheory.ConstructionsOfSchemes.SectionsToProjectiveSpace.Basic
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom

/-!
# The standard affine charts of projective space over a scheme

The `i`-th standard chart `D₊(Tᵢ)` of `ℙⁿ_S` is affine `n`-space over `S`. An affine scheme locally
of finite type over an affine base has an immersion into a projective space over the base.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceOver.chartRingEquiv`: The coordinate ring of the `i`-th standard
  chart of `ℙⁿ_ℤ` is the polynomial ring in the `n` variables `T_j / T_i` for `j ≠ i`, indexed
  through `e`.
* `AlgebraicGeometry.projectiveSpaceOver.chartIsoBasicOpen`: The `i`-th standard chart of `ℙⁿ_ℤ` is
  `𝔸ⁿ_ℤ`.
* `AlgebraicGeometry.projectiveSpaceOver.affineChartAtUniverse`: The `i`-th standard affine chart of
  the integral model `ℙⁿ_ℤ`, as an open immersion of `𝔸ⁿ_ℤ` onto `D₊(Tᵢ)`.
* `AlgebraicGeometry.projectiveSpaceOver.affineChart`: The `i`-th standard affine chart `𝔸ⁿ_S ⟶
  ℙⁿ_S`, the base change of that of the integral model.

## Main results

* `AlgebraicGeometry.projectiveSpaceOver.affineChart_over`: The `i`-th standard affine chart of
  `ℙⁿ_S` lies over `S`.
* `AlgebraicGeometry.exists_isImmersion_projectiveSpaceOver_of_isAffine`: An affine scheme locally
  of finite type over an affine base has an immersion into a projective space over the base, over
  the base ([Stacks, Tag 02O5]).

## References

* [Stacks Project, Tag 01M3](https://stacks.math.columbia.edu/tag/01M3)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousLocalization DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.SectionsToProjectiveSpace

namespace AlgebraicGeometry.projectiveSpaceOver

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] projectiveSpaceAtUniverse AffineSpace

variable {σ : Type u} (n : ℕ) (i : Fin (n + 1)) (e : σ ≃ {j : Fin (n + 1) // j ≠ i})
  (S : Scheme.{u})

/-! ### The coordinate ring of a standard chart of the integral model -/

/-- The coordinate ring of the `i`-th standard chart of `ℙⁿ_ℤ` is the polynomial ring in the `n`
variables `T_j / T_i` for `j ≠ i`, indexed through `e`. -/
def chartRingEquiv :
    MvPolynomial σ (ULift.{u} ℤ) ≃+* Away (coordGrading.{u} n) (MvPolynomial.X i) :=
  ((MvPolynomial.renameEquiv (ULift.{u} ℤ) e).toRingEquiv).trans (chartEquiv (ULift.{u} ℤ) n i)

/-- The inverse of `AlgebraicGeometry.projectiveSpaceOver.chartRingEquiv` as a ring
homomorphism. -/
def chartRingHom :
    Away (coordGrading.{u} n) (MvPolynomial.X i) →+* MvPolynomial σ (ULift.{u} ℤ) :=
  (chartRingEquiv n i e).symm.toRingHom

/-- The morphism of commutative rings underlying
`AlgebraicGeometry.projectiveSpaceOver.chartRingHom` is an isomorphism. -/
instance isIso_ofHom_chartRingHom : IsIso (CommRingCat.ofHom (chartRingHom n i e)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (chartRingEquiv n i e).symm.bijective

/-- The `i`-th standard chart of `ℙⁿ_ℤ` is `𝔸ⁿ_ℤ`. -/
def chartIsoBasicOpen : Spec (CommRingCat.of (MvPolynomial σ (ULift.{u} ℤ))) ≅
    (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)).toScheme :=
  asIso (Spec.map (CommRingCat.ofHom (chartRingHom n i e))) ≪≫
    (Proj.basicOpenIsoSpec (coordGrading.{u} n) (MvPolynomial.X i)
      (X_mem_one (ULift.{u} ℤ) n i) one_pos).symm

/-- The `i`-th standard affine chart of the integral model `ℙⁿ_ℤ`, as an open immersion of `𝔸ⁿ_ℤ`
onto `D₊(Tᵢ)`. -/
def affineChartAtUniverse : Spec (CommRingCat.of (MvPolynomial σ (ULift.{u} ℤ))) ⟶
    projectiveSpaceAtUniverse.{u} n :=
  (chartIsoBasicOpen n i e).hom ≫ (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)).ι

/-- The `i`-th standard affine chart of `ℙⁿ_ℤ` is an open immersion. -/
instance : IsOpenImmersion (affineChartAtUniverse n i e) :=
  inferInstanceAs (IsOpenImmersion ((chartIsoBasicOpen n i e).hom ≫ Scheme.Opens.ι _))

/-! ### The standard affine charts of `ℙⁿ_S` -/

/-- The `i`-th standard affine chart `𝔸ⁿ_S ⟶ ℙⁿ_S`, the base change of that of the integral model.
-/
def affineChart : 𝔸(σ; S) ⟶ projectiveSpaceOver n S :=
  pullback.map (terminal.from S) (terminal.from _) (terminal.from S) (terminal.from _)
    (𝟙 S) (affineChartAtUniverse n i e) (𝟙 _) (by simp) (by simp)

/-- The `i`-th standard affine chart of `ℙⁿ_S` is an open immersion. -/
instance : IsOpenImmersion (affineChart n i e S) :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance
    (by simp) (by simp)

/-- The `i`-th standard affine chart of `ℙⁿ_S` composed with the projection of `ℙⁿ_S` to the
base is the projection of `𝔸ⁿ_S` to the base, both written as pullback projections. -/
theorem affineChart_comp_fst :
    affineChart n i e S ≫ pullback.fst (terminal.from S)
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) =
      pullback.fst (terminal.from S)
        (terminal.from (Spec (CommRingCat.of (MvPolynomial σ (ULift.{u} ℤ))))) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The `i`-th standard affine chart of `ℙⁿ_S` lies over `S`. -/
@[reassoc]
theorem affineChart_over :
    affineChart n i e S ≫ (projectiveSpaceOver n S ↘ S) = 𝔸(σ; S) ↘ S :=
  affineChart_comp_fst n i e S

end AlgebraicGeometry.projectiveSpaceOver

namespace AlgebraicGeometry

universe u

/-- An affine scheme locally of finite type over an affine base has an immersion into a projective
space over the base, over the base ([Stacks, Tag 02O5]). -/
theorem exists_isImmersion_projectiveSpaceOver_of_isAffine {Y S : Scheme.{u}} (g : Y ⟶ S)
    [IsAffine Y] [IsAffine S] [LocallyOfFiniteType g] :
    ∃ (m : ℕ) (j : Y ⟶ projectiveSpaceOver m S),
      IsImmersion j ∧ j ≫ (projectiveSpaceOver m S ↘ S) = g := by
  obtain ⟨m, c, hc, hcS⟩ := exists_isClosedImmersion_affineSpace g
  have := hc
  refine ⟨m, c ≫ projectiveSpaceOver.affineChart m 0
    (Equiv.ulift.{u}.trans (finSuccAboveEquiv (0 : Fin (m + 1)))) S, inferInstance, ?_⟩
  rw [Category.assoc, projectiveSpaceOver.affineChart_over]
  exact hcS

end AlgebraicGeometry
