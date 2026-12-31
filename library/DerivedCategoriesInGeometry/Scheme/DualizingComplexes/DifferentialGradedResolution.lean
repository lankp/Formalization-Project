/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.AdmissibleQuasiIso
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedEquivalenceQuasiIso
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomTensorIso
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction

/-!
# Derived Hom through a differential graded resolution

Let `A` be a commutative `R`-algebra and `E ⟶ A` a quasi-isomorphism from a differential graded
`R`-algebra. Then `D(E, d)` is equivalent to `D(A)`, and `RHom(A, -) : D(R) ⥤ D(A)` is
`RHom(E, -) : D(R) ⥤ D(E, d)` followed by this equivalence. If `E` is compact in `D(R)` and `N` is
its graded dual, then `RHom(E, -)` is `K ↦ K ⊗ N`.

## Main definitions

* `Dualizing.DGAResolution`: a differential graded resolution of `A`.
* `Dualizing.DGAResolution.derivedEquivalence`: the equivalence of `D(E, d)` with `D(A)`.
* `Dualizing.DGAResolution.restrictionTriangle`: the equivalence commutes with restriction of
  scalars to `R`.
* `Dualizing.resolvingBimodule`, `Dualizing.gradedDualBimodule`: the bimodules `E` and `N`.
* `Dualizing.DGAResolution.derivedHomCompDerivedEquivalenceIso`,
  `Dualizing.derivedHomIsoGradedDualTensor`: the descriptions of `RHom(A, -)` and `RHom(E, -)`.

## References

* [Stacks Project, Tag 0BZB](https://stacks.math.columbia.edu/tag/0BZB)
* [Stacks Project, Tag 0BZC](https://stacks.math.columbia.edu/tag/0BZC)
* [Stacks Project, Tag 0BZD](https://stacks.math.columbia.edu/tag/0BZD)
-/

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DifferentialGradedModule

/-- The functor to `D(R)` on the class of a differential graded module is its underlying complex. -/
noncomputable def derivedForgetCompIso {R : Type u} [CommRing R]
    (E : DifferentialGradedAlgebra.{u, u} R) :
    (toHomotopyCategory E ⋙ (DifferentialGradedModule.quasiIsomorphisms E).Q) ⋙ derivedForget E ≅
      forgetToCochainComplex E ⋙ DerivedCategory.Q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toHomotopyCategory E) (derivedForgetFactorization E) ≪≫
    forgetHomotopyToDerivedCategoryIso E

/-- Restriction of scalars on derived categories is restriction of scalars on differential graded
modules. -/
noncomputable def derivedRestrictionCompIso {R : Type u} [CommRing R]
    {E F : DifferentialGradedAlgebra.{u, u} R} (φ : E.Hom F) :
    (toHomotopyCategory F ⋙ (DifferentialGradedModule.quasiIsomorphisms F).Q) ⋙ derivedRestriction φ
      ≅
      restrictScalarsFunctor φ ⋙ toHomotopyCategory E ⋙
        (DifferentialGradedModule.quasiIsomorphisms E).Q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toHomotopyCategory F) (derivedRestrictionFactorization φ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictScalarsHomotopyFunctorIso φ) _ ≪≫
    Functor.associator _ _ _

/-- Restriction of scalars along `φ : E ⟶ F`, followed by the functor to `D(R)`, sends the class of
a differential graded `F`-module to its underlying complex. -/
noncomputable def derivedRestrictionForgetCompIso {R : Type u} [CommRing R]
    {E F : DifferentialGradedAlgebra.{u, u} R} (φ : E.Hom F) :
    (toHomotopyCategory F ⋙ (DifferentialGradedModule.quasiIsomorphisms F).Q) ⋙ derivedRestriction φ
      ⋙ derivedForget E ≅
      forgetToCochainComplex F ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedRestrictionCompIso φ) (derivedForget E) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (restrictScalarsFunctor φ) (derivedForgetCompIso E) ≪≫
    (Functor.associator _ _ _).symm

end DifferentialGradedModule

namespace Dualizing

add_to_stacks 0BZB "horizontal equivalence"
  DifferentialGraded.Bimodule.derivedExtensionEquivalence

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]

/-- A differential graded resolution of a commutative `R`-algebra `A`: a differential graded
`R`-algebra with a quasi-isomorphism to `A` in degree zero. -/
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

/-- The equivalence of `D(E, d)` with `D(A)` for a resolution `E ⟶ A`, given by extension of
scalars. -/
@[stacks 0BZB "ordinary derived equivalence"]
noncomputable def derivedEquivalence :
    derivedCategory S.E ≌ DerivedCategory (ModuleCat.{u} A) :=
  (DifferentialGraded.Bimodule.derivedExtensionEquivalence S.toTarget S.quasiIso).trans
    degreeZeroDerivedEquivalence

/-- The equivalence `D(A) ⥤ D(E, d)`, followed by the functor to `D(R)`, is restriction of scalars
along `R ⟶ A`. -/
@[stacks 0BZB "restriction triangle"]
noncomputable def restrictionTriangle :
    S.derivedEquivalence.inverse ⋙ derivedForget S.E ≅
      (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategory := by
  have e : DerivedCategory.Q ⋙ S.derivedEquivalence.inverse ⋙ derivedForget S.E ≅
      DerivedCategory.Q ⋙ (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategory := by
    change DerivedCategory.Q ⋙ (degreeZeroDerivedEquivalence.inverse ⋙
      (derivedRestriction S.toTarget ⋙ derivedForget S.E)) ≅ _
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (degreeZeroDerivedFactorization (R := R) (A := A)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (degreeZeroTotalFunctor R A)
        (derivedRestrictionForgetCompIso S.toTarget) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (degreeZeroTotalForgetIso (R := R) (A := A)) DerivedCategory.Q ≪≫
      (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategoryFactors.symm
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)) (DerivedCategory.Q ⋙ _)
    (DerivedCategory.Q ⋙ _) _ _ e

/-! ### Derived Hom -/

/-- The functor `RHom(A, -) : D(R) ⥤ D(A)` is `RHom(E, -) : D(R) ⥤ D(E, d)` followed by the
equivalence of `D(E, d)` with `D(A)`. Here `RHom(E, -)` is any right adjoint of the functor
`D(E, d) ⥤ D(R)`. -/
@[stacks 0BZC]
noncomputable def derivedHomCompDerivedEquivalenceIso
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ derivedCategory S.E)
    (adjG : derivedForget S.E ⊣ G) :
    Dualizing.derivedHom.{u, u, u} (algebraMap R A) ≅ G ⋙ S.derivedEquivalence.functor :=
  (Adjunction.rightAdjointUniq
    (Adjunction.ofNatIsoLeft (S.derivedEquivalence.symm.toAdjunction.comp adjG)
      S.restrictionTriangle)
    (Classical.choice
      (Dualizing.restrictScalarsDerived_adj_derivedHom.{u, u, u} (algebraMap R A)))).symm

end DGAResolution

/-! ### The graded dual -/

section GradedDual

open DifferentialGraded

variable (E : DifferentialGradedAlgebra.{u, u} R)

/-- The ring `R` as a differential graded `R`-algebra in degree zero. It is reducible so that the
lemmas on `DifferentialGradedAlgebra.degreeZero` apply. -/
noncomputable abbrev baseAlgebra (R : Type u) [CommRing R] :
    DifferentialGradedAlgebra.{u, u} R :=
  DifferentialGradedAlgebra.degreeZero R R

/-- The structure homomorphism of a differential graded `R`-algebra. -/
def baseHom : (baseAlgebra R).Hom E where
  toAlgebraHom := Algebra.ofId R E.A
  map_grading n a ha := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact SetLike.algebraMap_mem_graded E.grading a
    · have ha0 : a = 0 := by
        simpa [DifferentialGradedAlgebra.degreeZeroGrading, hn] using ha
      simp [ha0]
  map_d a := by
    have hL : (baseAlgebra R).d a = 0 := rfl
    rw [hL, map_zero, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      DifferentialGradedAlgebra.d_one E, smul_zero]

/-- The algebra `E` as a differential graded `(E, R)`-bimodule. -/
noncomputable def resolvingBimodule : Bimodule E (baseAlgebra R) :=
  Bimodule.restrictRight (baseHom E) (Bimodule.regular (DifferentialGradedAlgebra.idHom E))

/-- The graded dual `Hom(E, R)` as a differential graded `(R, E)`-bimodule. -/
noncomputable def gradedDualBimodule : Bimodule (baseAlgebra R) E :=
  Bimodule.homDualBimodule (resolvingBimodule E)

variable {E}

/-- A differential graded `(B, C)`-bimodule is compact if it is a compact object of `D(C, d)`. -/
def IsCompactBimodule {B C : DifferentialGradedAlgebra.{u, u} R} (T : Bimodule B C) : Prop :=
  IsCompactObject.{u} ((toHomotopyCategory C ⋙ (quasiIsomorphisms C).Q).obj T.rightModule)

/-- A differential graded `(B, C)`-bimodule `T` computes derived Hom if `Hom(T, C)` is `RHom(T, C)`.
-/
def ComputesDerivedHom {B C : DifferentialGradedAlgebra.{u, u} R} (T : Bimodule B C) : Prop :=
  IsIso ((derivedHomData B C T.rightModule T.leftAction).comparison.app
    ((toHomotopyCategory C).obj (regularModule C)))

variable (E)

/-- Let `E` be compact in `D(R)` and let its graded dual `N` be `RHom(E, R)`. Then
`RHom(E, -) : D(R) ⥤ D(E, d)` is `K ↦ K ⊗ N`. -/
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
