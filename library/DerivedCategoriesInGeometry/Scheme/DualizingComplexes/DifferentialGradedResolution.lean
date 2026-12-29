/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedEquivalenceQuasiIso
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomTensorComparison
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomTensorIso
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# Trivial duality through a differential graded resolution

Let `R → A` be a map of commutative rings. Suppose given a differential graded `R`-algebra
`(E, d)` together with a quasi-isomorphism `E → A`, where `A` is viewed as a differential graded
algebra over `R` with zero differential concentrated in degree zero. Then `D(E, d)` and `D(A)`
are equivalent, the two triangles of the situation over `D(R)` commute, and the functor
`R Hom(A, -) : D(R) ⥤ D(A)` of Tag 0A70 is the composition of `R Hom(E, -) : D(R) ⥤ D(E, d)`
with the equivalence `- ⊗_E^𝐋 A : D(E, d) ⥤ D(A)`.

## Main definitions

* `Dualizing.DGAResolution`: the data of Situation 0BZB — the resolving differential graded
  algebra together with its quasi-isomorphism to `A`.
* `Dualizing.DGAResolution.derivedEquivalence`: the equivalence `D(E, d) ≌ D(A)`.
* `Dualizing.resolvingBimodule`: `E` as a differential graded `(E, R)`-bimodule, whose underlying
  right module is the complex `E^•` of `R`-modules.
* `Dualizing.gradedDualBimodule`: `N = Hom^•_R(E^•, R)` as a differential graded
  `(R, E)`-bimodule.

## Main results

* `Dualizing.DGAResolution.restrictionTriangle`: the first diagram of Situation 0BZB.
* `Dualizing.DGAResolution.derivedHom_comp_derivedEquivalence_iso`: **Tag 0BZC**.
* `Dualizing.derivedHomIsoGradedDualTensor`: **Tag 0BZD**, that `R Hom(E, -)` is derived
  tensoring with `N`.

## Implementation notes

The two functors `R Hom(E, -)` and `- ⊗_R^𝐋 E` out of `D(R)` are characterized here by their
adjunctions with the forgetful functor `D(E, d) ⥤ D(R)`, which is restriction of scalars along
`R → E`; this is the characterization the source uses, through Tag 09LT. Both triangles and
Tag 0BZC are therefore stated for an *arbitrary* functor with the relevant adjunction, so that
they do not depend on the model chosen for `R Hom(E, -)` or `- ⊗_R^𝐋 E`; a model of each is
constructed as well. Those models are transported from `D(A)` along the equivalence, so they
depend on the resolution; `Dualizing.derivedExtensionToDGA` in
`StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolutionExtension.lean` is a construction
of `- ⊗_R^𝐋 E` that does not, and instantiating the second triangle at it gives the
unconditional `Dualizing.DGAResolution.derivedExtensionToDGA_comp_iso`.

The base ring, the algebra `A` and the differential graded modules all live in a single
universe, which is the encoding of the differential graded chapter in this tree (Tag 09JJ). The
derived categories of `ModuleCat R` and `ModuleCat A` are taken at the standard model. That is
forced by the declarations used — `Dualizing.derivedHom` and
`Dualizing.restrictScalarsDerived_adj_derivedHom` of
`library/Preliminaries/MoreOnAlgebra/Dualizing/TrivialDuality.lean` install
`HasDerivedCategory.standard` at file level — and not by Tag 0A70 or Tag 0GMT, both of which
hold at an arbitrary model: `Dualizing.AnyModel.restrictScalarsDerived_adj_derivedHom` and
`CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction` take independent
`HasDerivedCategory` instances.

Tag 0BZD is the case `T = E` of the second assertion of Tag 0BZ0, which is
`DifferentialGraded.Bimodule.derivedTensorHomDualFunctorIso`;
`Dualizing.derivedHomIsoGradedDualTensor` invokes it rather than assuming it, and its two
hypotheses read here as `Dualizing.IsCompactBimodule` and `Dualizing.ComputesDerivedHom` of the
resolving bimodule, which are hypotheses (1) and (2) of Tag 0BZD itself, so the tag attribute
carries no caveat. For Tag 0BZD the two derived categories are the differential graded ones,
`D(R)` being the derived category of `R` concentrated in degree zero; it is the derived category
of `R`-modules by `DifferentialGradedModule.degreeZeroDerivedEquivalence`.

## References

* [Stacks Project, Tag 0BZB](https://stacks.math.columbia.edu/tag/0BZB), the situation.
* [Stacks Project, Tag 0BZC](https://stacks.math.columbia.edu/tag/0BZC), the lemma.
* [Stacks Project, Tag 0BZD](https://stacks.math.columbia.edu/tag/0BZD), trivial duality through
  the graded dual, and [Tag 0BZ0](https://stacks.math.columbia.edu/tag/0BZ0), of which it is the
  special case `T = E`.
* [Stacks Project, Tag 09S6](https://stacks.math.columbia.edu/tag/09S6) for the equivalence,
  [Tag 0A70](https://stacks.math.columbia.edu/tag/0A70) for `R Hom(A, -)` and
  [Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT) for derived extension of scalars.
-/

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace Dualizing

add_to_stacks 0BZB "horizontal equivalence"
  DifferentialGraded.Bimodule.derivedExtensionEquivalence

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]

/-- **Situation 0BZB.** A differential graded resolution of a commutative `R`-algebra `A`: a
differential graded `R`-algebra `E` together with a homomorphism to `A`, viewed as a
differential graded algebra with zero differential in degree zero, which is a quasi-isomorphism,
that is, an isomorphism on cohomology. -/
@[stacks 0BZB "resolution data"]
structure DGAResolution (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] where
  /-- The resolving differential graded `R`-algebra. -/
  E : DifferentialGradedAlgebra.{u, u} R
  /-- The homomorphism to `A` in degree zero. -/
  toTarget : E.Hom (DifferentialGradedAlgebra.degreeZero R A)
  /-- The homomorphism is a quasi-isomorphism. -/
  quasiIso : ∀ k : ℤ, Function.Bijective (toTarget.cohomologyMap k)

namespace DGAResolution

variable (S : DGAResolution R A)

/-- **The horizontal equivalence of Situation 0BZB.** Extension of scalars along the resolution,
followed by the identification of differential graded modules over `A` in degree zero with
complexes of `A`-modules, is an equivalence `D(E, d) ≌ D(A)`. -/
@[stacks 0BZB "ordinary derived equivalence"]
noncomputable def derivedEquivalence :
    derivedCategory' S.E ≌ DerivedCategory (ModuleCat.{u} A) :=
  (DifferentialGraded.Bimodule.derivedExtensionEquivalence S.toTarget S.quasiIso).trans
    degreeZeroDerivedEquivalence

/-- **The first diagram of Situation 0BZB commutes.** Passing from `D(A)` to `D(E, d)` through
the equivalence and then forgetting the `E`-action is restriction of scalars along `R → A`. -/
@[stacks 0BZB "restriction triangle"]
noncomputable def restrictionTriangle :
    S.derivedEquivalence.inverse ⋙ derivedForget S.E ≅
      (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategory := by
  set D0 := DifferentialGradedAlgebra.degreeZero R A with hD0
  set φ := S.toTarget with hφ
  set U := derivedForget S.E with hU
  set T := (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategory with hT
  set V := degreeZeroTotalFunctor R A with hV
  set QE := toHomotopyCategory S.E ⋙ (quasiIsomorphisms' S.E).Q with hQE
  set QZ := toHomotopyCategory D0 ⋙ (quasiIsomorphisms' D0).Q with hQZ
  have d₂ : QE ⋙ U ≅ forgetToCochainComplex S.E ⋙ DerivedCategory.Q :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (toHomotopyCategory S.E) (derivedForgetFactorization S.E) ≪≫
      forgetHomotopyToDerivedCategoryIso S.E
  have d₁ : QZ ⋙ derivedRestriction φ ≅ restrictScalarsFunctor φ ⋙ QE :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (toHomotopyCategory D0) (derivedRestrictionFactorization φ) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictScalarsHomotopyFunctorIso φ) _ ≪≫
      Functor.associator _ _ _
  have d₃ : (restrictScalarsFunctor φ ⋙ QE) ⋙ U ≅
      forgetToCochainComplex D0 ⋙ DerivedCategory.Q :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (restrictScalarsFunctor φ) d₂ ≪≫
      (Functor.associator _ _ _).symm
  have hcomp : DerivedCategory.Q ⋙ (S.derivedEquivalence.inverse ⋙ U) ≅
      DerivedCategory.Q ⋙ T := by
    change DerivedCategory.Q ⋙ (degreeZeroDerivedEquivalence.inverse ⋙
      (derivedRestriction φ ⋙ U)) ≅ _
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (degreeZeroDerivedFactorization (R := R) (A := A)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft V ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight d₁ U ≪≫ d₃) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (degreeZeroTotalForgetIso (R := R) (A := A)) DerivedCategory.Q ≪≫
      (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategoryFactors.symm
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ))
    (DerivedCategory.Q ⋙ (S.derivedEquivalence.inverse ⋙ U)) (DerivedCategory.Q ⋙ T)
    (S.derivedEquivalence.inverse ⋙ U) T hcomp

/-! ### Derived Hom through the resolution -/

/-- **Stacks 0BZC.** In Situation 0BZB the functor `R Hom(A, -) : D(R) ⥤ D(A)` is the
composition of `R Hom(E, -) : D(R) ⥤ D(E, d)` with the equivalence `- ⊗_E^𝐋 A : D(E, d) ⥤ D(A)`.

The functor `R Hom(E, -)` enters as an arbitrary right adjoint `G` of the forgetful functor
`D(E, d) ⥤ D(R)`, which is what Tag 09LT says derived Hom out of `E` is; so the statement is
independent of the model chosen for it. -/
@[stacks 0BZC]
noncomputable def derivedHom_comp_derivedEquivalence_iso
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ derivedCategory' S.E)
    (adjG : derivedForget S.E ⊣ G) :
    Dualizing.derivedHom.{u, u, u} (algebraMap R A) ≅ G ⋙ S.derivedEquivalence.functor :=
  (Adjunction.rightAdjointUniq
    (Adjunction.ofNatIsoLeft (S.derivedEquivalence.symm.toAdjunction.comp adjG)
      S.restrictionTriangle)
    (Classical.choice
      (Dualizing.restrictScalarsDerived_adj_derivedHom.{u, u, u} (algebraMap R A)))).symm

end DGAResolution

/-! ### Trivial duality through the graded dual of the resolution -/

section GradedDual

open DifferentialGraded

variable (E : DifferentialGradedAlgebra.{u, u} R)

/-- The base ring `R`, viewed as a differential graded `R`-algebra concentrated in degree zero
with zero differential; its derived category is the derived category of `R`-modules, by
`DifferentialGradedModule.degreeZeroDerivedEquivalence`. -/
noncomputable abbrev baseAlgebra (R : Type u) [CommRing R] :
    DifferentialGradedAlgebra.{u, u} R :=
  DifferentialGradedAlgebra.degreeZero R R

/-- A scalar is a homogeneous element of degree zero of a differential graded algebra. -/
private theorem algebraMap_mem_grading_zero (r : R) : algebraMap R E.A r ∈ E.grading 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (E.grading 0).smul_mem r (SetLike.one_mem_graded E.grading)

/-- The differential of a differential graded algebra annihilates the unit: the Leibniz rule in
degree zero gives `d 1 = d 1 + d 1`. -/
private theorem d_one_eq_zero : E.d 1 = 0 := by
  have h := E.leibniz 0 0 1 1 (SetLike.one_mem_graded E.grading)
    (SetLike.one_mem_graded E.grading)
  simp only [one_mul, mul_one, Int.negOnePow_zero, Units.val_one, one_smul] at h
  exact add_left_cancel (a := E.d 1) (by rw [add_zero]; exact h.symm)

/-- The structure homomorphism of differential graded algebras from the base ring, concentrated
in degree zero, to a differential graded `R`-algebra `E`: it sends a scalar `r` to `r · 1`. -/
def baseHom : (baseAlgebra R).Hom E where
  toAlgebraHom := Algebra.ofId R E.A
  map_grading n a ha := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact algebraMap_mem_grading_zero E a
    · have ha0 : a = 0 := by
        simpa [DifferentialGradedAlgebra.degreeZeroGrading, hn] using ha
      simp [ha0]
  map_d a := by
    have hL : (baseAlgebra R).d a = 0 := rfl
    rw [hL, map_zero, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      d_one_eq_zero E, smul_zero]

/-- `E` as a differential graded `(E, R)`-bimodule: the algebra `E` with its own multiplication
as the left action, read on the right over the base ring through the structure homomorphism. Its
underlying right module is the complex `E^•` of `R`-modules. -/
noncomputable def resolvingBimodule : Bimodule E (baseAlgebra R) :=
  Bimodule.restrictRight (baseHom E) (Bimodule.regular (DifferentialGradedAlgebra.idHom E))

/-- `N = Hom^•_R(E^•, R)`, the graded dual of `E^•` over the base ring, as a differential graded
`(R, E)`-bimodule: the left `R`-action is postcomposition with multiplication on `R` and the
right `E`-action is precomposition with multiplication on `E`. -/
noncomputable def gradedDualBimodule : Bimodule (baseAlgebra R) E :=
  Bimodule.homDualBimodule (resolvingBimodule E)

variable {E}

/-- Hypothesis (1) of [Stacks, Tag 0BZ0] for a differential graded `(B, C)`-bimodule `T`: the
class of `T` in `D(C, d)` is a compact object. -/
def IsCompactBimodule {B C : DifferentialGradedAlgebra.{u, u} R} (T : Bimodule B C) : Prop :=
  IsCompactObject.{u} ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj T.rightModule)

/-- Hypothesis (2) of [Stacks, Tag 0BZ0] for a differential graded `(B, C)`-bimodule `T`: the
internal hom `Hom^•_C(T, C)` computes `R Hom(T, C)`, that is, the comparison map of the right
derived functor of Tag 09LI is invertible at the regular module `C`. -/
def ComputesDerivedHom {B C : DifferentialGradedAlgebra.{u, u} R} (T : Bimodule B C) : Prop :=
  IsIso ((derivedHomData B C T.rightModule T.leftAction).comparison.app
    ((toHomotopyCategory C).obj (regularModule C)))

variable (E)

/-- **Stacks 0BZD.** Let `(E, d)` be a differential graded algebra over a commutative ring `R` —
in Situation 0BZB, the algebra resolving the `R`-algebra `A` — and let
`N = Hom^•_R(E^•, R)` be the graded dual of `E^•` over `R`, a differential graded
`(R, E)`-bimodule. Assume that `E^•` is a compact object of `D(R)` and that `N` computes
`R Hom(E, R)`. Then `R Hom(E, -) : D(R) ⥤ D(E, d)` is isomorphic to `K ↦ K ⊗_R^𝐋 N`.

Here `D(R)` is the derived category of `R` viewed as a differential graded algebra concentrated
in degree zero, which is the derived category of `R`-modules by
`DifferentialGradedModule.degreeZeroDerivedEquivalence`; `R Hom(E, -)` is the right derived
functor of Tag 09LI for the bimodule `E`, and `- ⊗_R^𝐋 N` the left derived functor of Tag 09LS.

The source deduces this as the case `T = E` of the second assertion of Tag 0BZ0, which is
`DifferentialGraded.Bimodule.derivedTensorHomDualFunctorIso`; the two hypotheses above are
exactly its two hypotheses for `T = E`. -/
@[stacks 0BZD]
noncomputable def derivedHomIsoGradedDualTensor
    (hcompact : IsCompactBimodule (resolvingBimodule E))
    (hdual : ComputesDerivedHom (resolvingBimodule E)) :
    (derivedHomData E (baseAlgebra R) (resolvingBimodule E).rightModule
        (resolvingBimodule E).leftAction).functor ≅
      Bimodule.derivedTensorFunctor (gradedDualBimodule E) :=
  (Bimodule.derivedTensorHomDualFunctorIso (resolvingBimodule E) hcompact hdual).symm

end GradedDual

end Dualizing

end

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe u

end
