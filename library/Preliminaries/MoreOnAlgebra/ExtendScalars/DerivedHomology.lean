/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/ExtendScalars/DerivedHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Preliminaries.MoreOnAlgebra.ExtendScalars.IndependentUniverses
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Flat derived extension of scalars and cohomology

Let `f : R →+* S` be a flat homomorphism of commutative rings, whose source and target may live
in different universes. Derived extension of scalars along `f` is then computed by termwise
extension of scalars on any complex, and termwise extension of scalars is exact, so the
cohomology of `K ⊗ᴸ_R S` is the extension of scalars of the cohomology of `K`. In particular a
module placed in degree zero is carried to its base change placed in degree zero. Without
flatness, the regular module placed in degree zero is carried to the regular module placed in
degree zero.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsHomologyIso`: flat derived
  extension of scalars commutes with the cohomology of an object of the derived category.
* `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsULiftIso` and
  `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsRegularIso`: derived extension
  of scalars of the regular module, universe-lifted and in a common universe.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace CochainComplex.DerivedExtensionScalars

/-- For a flat ring map `f : R →+* S` and an object `X` of `D(R)`, the `i`-th cohomology of
`X ⊗ᴸ_R S` is the extension of scalars of the `i`-th cohomology of `X`. -/
def derivedExtensionScalarsHomologyIso
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat)
    (X : DerivedCategory (ModuleCat.{max u v w} R)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} S) i).obj
        ((derivedExtensionScalarsGeneral.{u, max u v w, v} f).functor.obj X) ≅
      (ModuleCat.extendScalars.{u, v, max u v w} f).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} R) i).obj X) := by
  let D := derivedExtensionScalarsGeneral.{u, max u v w, v} f
  let K := DerivedCategory.Q.objPreimage X
  let r := CochainComplex.KFlat.chosenResolution.{u, max v w} K
  have hq : IsIso (DerivedCategory.Q.map r.π) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 r.quasiIso
  let e : DerivedCategory.Q.obj r.complex ≅ X :=
    asIso (DerivedCategory.Q.map r.π) ≪≫ DerivedCategory.Q.objObjPreimageIso X
  have hc : IsIso (D.comparison.app r.complex) :=
    D.comparison_isIso_of_kFlat r.complex r.kFlat
  exact (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} S) i).mapIso
      ((D.functor.mapIso e).symm ≪≫ asIso (D.comparison.app r.complex)) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v w} S) i).app _ ≪≫
    ModuleCat.extendScalarsHomologyIso.{u, v, max u v w} f hf r.complex i ≪≫
    (ModuleCat.extendScalars.{u, v, max u v w} f).mapIso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v w} R) i).symm.app r.complex) ≪≫
    (ModuleCat.extendScalars.{u, v, max u v w} f).mapIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} R) i).mapIso e)

/-- Derived extension of scalars along any `f : R →+* S` carries the universe-lifted regular
`R`-module, placed in degree zero, to the regular `S`-module in degree zero. -/
def derivedExtensionScalarsULiftIso
    {R : Type u} {S : Type (max u v)} [CommRing R] [CommRing S] (f : R →+* S) :
    (derivedExtensionScalarsGeneral.{u, max u v, max u v} f).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj
          (ModuleCat.of R (ULift.{max u v} R))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{max u v} S) 0).obj (ModuleCat.of S S) := by
  let C := ModuleCat.{max u v} R
  let D := derivedExtensionScalarsGeneral.{u, max u v, max u v} f
  let F := ModuleCat.extendScalars.{u, max u v, max u v} f
  let M : C := ModuleCat.of R (ULift.{max u v} R)
  let P := (CochainComplex.singleFunctor C 0).obj M
  have hstrict : P.IsStrictlyLE 0 := inferInstance
  have hproj : ∀ i : ℤ, Projective (P.X i) := by
    let : Module.Projective R (ULift.{max u v} R) :=
      Module.Projective.of_equiv' ULift.moduleEquiv.symm
    let : Projective M := ModuleCat.projective_of_categoryTheory_projective M
    intro i
    by_cases hi : i = 0
    · subst i
      exact (inferInstance : Projective M)
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi).projective
  let eP : (DerivedCategory.singleFunctor C 0).obj M ≅ DerivedCategory.Q.obj P :=
    (DerivedCategory.singleFunctorIsoCompQ C 0).app M
  let eSingle :=
    HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0 |>.app M
  let eQ := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max u v} S) 0).app (F.obj M)
  have hcomp : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P 0
  exact ((D.functor.mapIso eP.symm).symm ≪≫ asIso (D.comparison.app P) ≪≫
    DerivedCategory.Q.mapIso eSingle ≪≫ eQ.symm ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{max u v} S) 0).mapIso
      (ModuleCat.extendScalarsULiftIso.{u, v} f))

/-- When the two rings share a universe, derived extension of scalars along `f : R →+* S`
carries the regular `R`-module in degree zero to the regular `S`-module in degree zero. -/
def derivedExtensionScalarsRegularIso {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S) :=
  (derivedExtensionScalarsGeneral.{u, u, u} f).functor.mapIso
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso
        (ULift.moduleEquiv.{u, u, u} (R := R) (M := R)).symm.toModuleIso) ≪≫
    derivedExtensionScalarsULiftIso.{u, u} f

end CochainComplex.DerivedExtensionScalars

end
