/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Local
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.ProjPoly
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.Reduction
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegrePresentation
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Segre presentation induces a closed immersion

`Proj` of the Segre product is a closed subscheme of the integral model of projective `(n * m + n +
m)`-space. An isomorphism of it with the product of the integral models of `ℙⁿ` and `ℙᵐ` gives the
Segre embedding over every scheme ([Stacks, Tag 01WD]).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace DCAG.AlgebraicGeometry.SegreClosedImmersion

universe v u w w'

/-! ### Eventual surjectivity gives a closed immersion on all of `Proj` -/

section General

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- A graded ring homomorphism that is surjective in all sufficiently large degrees induces a closed
immersion on `Proj ℬ`. -/
theorem isClosedImmersion_mapHomOfTop (ψ : 𝒜 →+*ᵍ ℬ)
    (hdom : ProjShared.mapDomain 𝒜 ℬ ψ = ⊤)
    (hψ : ∀ᶠ d : ℕ in Filter.atTop,
      Function.Surjective (GradedRingHom.gradedAddHom ψ d)) :
    IsClosedImmersion (RelativeProj.mapHomOfTop 𝒜 ℬ ψ hdom) := by
  have : IsClosedImmersion (ProjTwistChain.mapHom 𝒜 ℬ ψ) :=
    RelativeProjChain.isClosedImmersion_mapHom_of_eventually_surjective 𝒜 ℬ ψ hψ
  rw [RelativeProj.mapHomOfTop]
  infer_instance

end General

/-! ### The Segre product, with the gradings as binders -/

section Binders

variable (R : Type u) [CommRing R] (X Y : Type v)
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule (X × Y) R)]
  [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)]

/-- The morphism `Proj` of the Segre product `⟶` `Proj` of the polynomial ring on the pairs,
induced by the Segre presentation. -/
noncomputable def segreProjHom :
    AlgebraicGeometry.Proj (DCAG.RingTheory.SegreProduct.grading R X Y) ⟶
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (X × Y) R) :=
  RelativeProj.mapHomOfTop _ _ (DCAG.RingTheory.SegreProduct.presentation R X Y)
    (RelativeProjChain.mapDomain_eq_top_of_eventually_surjective _ _ _
      (DCAG.RingTheory.SegreProduct.eventually_surjective_gradedAddHom R X Y))

/-- The morphism induced by the Segre presentation is a closed immersion. -/
theorem isClosedImmersion_segreProjHom :
    IsClosedImmersion (segreProjHom R X Y) :=
  isClosedImmersion_mapHomOfTop _ _ _ _
    (DCAG.RingTheory.SegreProduct.eventually_surjective_gradedAddHom R X Y)

end Binders

/-! ### The named objects, with the canonical gradings -/

variable (R : Type u) [CommRing R]

/-- `AlgebraicGeometry.Proj` of the Segre product. -/
noncomputable def projSegre (X Y : Type v) : Scheme.{max v u} :=
  letI := DCAG.RingTheory.SegreProduct.gradingGradedAlgebra R X Y
  AlgebraicGeometry.Proj (DCAG.RingTheory.SegreProduct.grading R X Y)

/-- The morphism of projective spectra induced by the Segre presentation. -/
noncomputable def segreProjMap (X Y : Type v) :
    projSegre R X Y ⟶ ProjPoly.projPoly R (X × Y) :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (X × Y) R) :=
    MvPolynomial.gradedAlgebra
  letI := DCAG.RingTheory.SegreProduct.gradingGradedAlgebra R X Y
  segreProjHom R X Y

/-- The morphism of projective spectra induced by the Segre presentation is a closed immersion. -/
theorem isClosedImmersion_segreProjMap (X Y : Type v) :
    IsClosedImmersion (segreProjMap R X Y) := by
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (X × Y) R) :=
    MvPolynomial.gradedAlgebra
  let := DCAG.RingTheory.SegreProduct.gradingGradedAlgebra R X Y
  exact isClosedImmersion_segreProjHom R X Y

/-! ### The closed immersion into the integral model -/

/-- The morphism from `Proj` of the Segre product of the polynomial rings in `n + 1` and `m + 1`
variables to the integral model of projective `(n * m + n + m)`-space. -/
@[ega "II 4.3.1" "special case"]
noncomputable def absoluteSegreHom (n m : ℕ) :
    projSegre (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) ⟶
      projectiveSpaceAtUniverse.{u} (n * m + n + m) :=
  segreProjMap (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) ≫ (ProjPoly.segreTargetIso n m).hom

/-- The Segre morphism into the integral model of projective space is a closed immersion. -/
theorem isClosedImmersion_absoluteSegreHom (n m : ℕ) :
    IsClosedImmersion (absoluteSegreHom.{u} n m) := by
  have := isClosedImmersion_segreProjMap (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1))
  rw [absoluteSegreHom]
  infer_instance

/-- An isomorphism of `Proj` of the Segre product with the fibre product over the terminal scheme of
the two integral models gives the Segre embedding of the integral models. -/
theorem absoluteSegre_of_projSegreIso (n m : ℕ)
    (e : projSegre (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) ≅
      projectiveSpaceOver m (projectiveSpaceAtUniverse.{u} n)) :
    DCAG.AlgebraicGeometry.SegreEmbedding.AbsoluteSegre.{u} n m := by
  have := isClosedImmersion_absoluteSegreHom.{u} n m
  exact ⟨e.inv ≫ absoluteSegreHom n m, inferInstance⟩

end DCAG.AlgebraicGeometry.SegreClosedImmersion
