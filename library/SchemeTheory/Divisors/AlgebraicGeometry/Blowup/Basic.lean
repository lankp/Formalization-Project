/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Preliminaries.CommutativeAlgebra.Blowup.ReesGrading

/-!
# The blowup of an affine scheme

Let `I` be an ideal of a commutative ring `R`. The blowup of `Spec R` in `I` is `Proj` of the Rees
algebra `⨁_{n ≥ 0} Iⁿ`, with its structure morphism to `Spec R`.

## Main definitions

* `DCAG.Blowup.blowUpSpec`: the blowup of the affine scheme `Spec R` in the ideal `I`: the
  homogeneous spectrum of the Rees algebra `⨁_{n ≥ 0} Iⁿ`, graded as in `DCAG.Blowup.reesGrading`
* `DCAG.Blowup.toSpec`: the structure morphism of the blowup of `Spec R` in `I`

## Main results

* `DCAG.Blowup.instIsSeparatedToSpec`: the blowup of an affine scheme is separated over its base
* `DCAG.Blowup.instIsProperToSpec`: the blowup of a Noetherian affine scheme is proper over its base

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/


@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace DCAG.Blowup

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The blowup of the affine scheme `Spec R` in the ideal `I`: the homogeneous spectrum of the
Rees algebra `⨁_{n ≥ 0} Iⁿ`, graded as in `DCAG.Blowup.reesGrading`. -/
@[sga "7 XV 2.1.1" "partial"]
def blowUpSpec : Scheme.{u} := Proj (reesGrading I)

/-- The degree-zero part of the Rees algebra is an `R`-algebra, compatibly with the Rees algebra
itself. -/
instance instIsScalarTowerReesGradingZero :
    IsScalarTower R (reesGrading I 0) (reesAlgebra I) :=
  ⟨fun x y z ↦ by
    change ((x • y : reesGrading I 0) : reesAlgebra I) * z = _
    rw [Submodule.coe_smul]
    exact smul_mul_assoc x _ z⟩

/-- When `R` is Noetherian the Rees algebra is of finite type over the degree-zero part of its
grading. -/
instance instFiniteTypeReesGradingZero [IsNoetherianRing R] :
    Algebra.FiniteType (reesGrading I 0) (reesAlgebra I) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

/-- The structure morphism of the blowup of `Spec R` in `I`. -/
def toSpec : blowUpSpec I ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (reesGrading I) ≫
    Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv I).toRingHom)

/-- The blowup of `Spec R` in `I` is canonically a scheme over `Spec R`. -/
instance over : (blowUpSpec I).CanonicallyOver (Spec (CommRingCat.of R)) where
  hom := toSpec I

/-- `Spec` of the identification of `R` with the degree-zero part of the Rees algebra is an
isomorphism. -/
instance instIsIsoSpecMapReesGradingZeroEquiv :
    IsIso (Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv I).toRingHom)) :=
  inferInstanceAs
    (IsIso (Spec.map (reesGradingZeroEquiv I).toCommRingCatIso.hom))

/-- The blowup of an affine scheme is separated over its base. -/
instance instIsSeparatedToSpec : IsSeparated (toSpec I) := by
  change IsSeparated (Proj.toSpecZero (reesGrading I) ≫
    Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv I).toRingHom))
  rw [MorphismProperty.cancel_right_of_respectsIso (P := @IsSeparated)]
  infer_instance

/-- The blowup of a Noetherian affine scheme is proper over its base. -/
instance instIsProperToSpec [IsNoetherianRing R] : IsProper (toSpec I) := by
  change IsProper (Proj.toSpecZero (reesGrading I) ≫
    Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv I).toRingHom))
  rw [MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

/-- The blowup of a Noetherian affine scheme is quasi-compact. -/
instance [IsNoetherianRing R] : CompactSpace (blowUpSpec I) :=
  QuasiCompact.compactSpace_of_compactSpace (toSpec I)

end DCAG.Blowup

end
