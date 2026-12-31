/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/RingEquivIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse

/-!
# Derived functors of a ring homomorphism and ring isomorphisms

Let `f : B → C` be a homomorphism of commutative rings, and let `B' ≃ B` and `C' ≃ C` be
isomorphisms of rings, with the corresponding homomorphism `f' : B' → C'`. The derived restriction
of scalars, the functor `RHom(C, -)` and the derived extension of scalars for `f'` are those for
`f`, up to the equivalences given by the isomorphisms.

## Main definitions

* `DCAG.DerivedRingEquivIso.derivedRestrictionRingEquivIso`: the isomorphism for restriction.
* `DCAG.DerivedRingEquivIso.derivedHomRingEquivIso`: the isomorphism for `RHom`.
* `DCAG.DerivedRingEquivIso.derivedExtensionRingEquivIso`: the isomorphism for extension.

## Implementation notes

The rings `B'` and `C'` are in the universe of the modules, so that they can be liftings of `B` and
`C`.
-/

@[expose] public section

open CategoryTheory
open Dualizing

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.DerivedRingEquivIso

/-- The derived restriction of scalars along `f : B → C` commutes with the restrictions along
isomorphisms `B' ≃ B` and `C' ≃ C`. -/
noncomputable def derivedRestrictionRingEquivIso
    {B C : Type u} [CommRing B] [CommRing C]
    {B' C' : Type (max v u)} [CommRing B'] [CommRing C']
    (eB : B' ≃+* B) (eC : C' ≃+* C) (f : B →+* C) :
    let f' := eC.symm.toRingHom.comp (f.comp eB.toRingHom)
    (ModuleCat.restrictScalars.{max v u, max v u, max v u} f').mapDerivedCategory ⋙
        (ModuleCat.restrictScalars.{max v u, u, max v u}
          eB.symm.toRingHom).mapDerivedCategory ≅
      (ModuleCat.restrictScalars.{max v u, u, max v u}
          eC.symm.toRingHom).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars.{max v u, u, u} f).mapDerivedCategory := by
  let f' := eC.symm.toRingHom.comp (f.comp eB.toRingHom)
  let rF := ModuleCat.restrictScalars.{max v u, u, u} f
  let rG := ModuleCat.restrictScalars.{max v u, max v u, max v u} f'
  let rB := ModuleCat.restrictScalars.{max v u, u, max v u} eB.symm.toRingHom
  let rC := ModuleCat.restrictScalars.{max v u, u, max v u} eC.symm.toRingHom
  have hcomp : f'.comp eB.symm.toRingHom = eC.symm.toRingHom.comp f := by
    ext x
    simp [f', RingHom.comp_apply]
  let e₁ : ModuleCat.restrictScalars.{max v u, u, max v u}
      (f'.comp eB.symm.toRingHom) ≅ rG ⋙ rB :=
    ModuleCat.restrictScalarsComp eB.symm.toRingHom f'
  let e₂ : ModuleCat.restrictScalars.{max v u, u, max v u}
      (eC.symm.toRingHom.comp f) ≅ rC ⋙ rF :=
    ModuleCat.restrictScalarsComp f eC.symm.toRingHom
  exact (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso rG rB).symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso (rG ⋙ rB)
      (ModuleCat.restrictScalars.{max v u, u, max v u}
        (f'.comp eB.symm.toRingHom)) e₁.symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso
      (ModuleCat.restrictScalars.{max v u, u, max v u}
        (f'.comp eB.symm.toRingHom))
      (ModuleCat.restrictScalars.{max v u, u, max v u}
        (eC.symm.toRingHom.comp f))
      (eqToIso (congrArg
        (ModuleCat.restrictScalars.{max v u, u, max v u}) hcomp)) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso
      (ModuleCat.restrictScalars.{max v u, u, max v u}
        (eC.symm.toRingHom.comp f)) (rC ⋙ rF) e₂.symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso rC rF

/-- The functor `RHom(C, -)` for `f : B → C` commutes with the equivalences given by isomorphisms
`B' ≃ B` and `C' ≃ C`. -/
noncomputable def derivedHomRingEquivIso
    {B C : Type u} [CommRing B] [CommRing C]
    {B' C' : Type (max v u)} [CommRing B'] [CommRing C']
    (eB : B' ≃+* B) (eC : C' ≃+* C) (f : B →+* C) :
    let EB := Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eB)
    let EC := Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
    let f' := eC.symm.toRingHom.comp (f.comp eB.toRingHom)
    EB.functor ⋙ derivedHom.{max v u, 0} f' ≅
      derivedHom.{u, v} f ⋙ EC.functor := by
  let EB := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eB)
  let EC := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
  let f' := eC.symm.toRingHom.comp (f.comp eB.toRingHom)
  let adjF := Classical.choice
    (restrictScalarsDerived_adj_derivedHom.{u, v} f)
  let adjF' := Classical.choice
    (restrictScalarsDerived_adj_derivedHom.{max v u, 0} f')
  let adjB := EB.symm.toAdjunction
  let adjC := EC.symm.toAdjunction
  let adj₁ := adjF'.comp adjB
  let adj₂ := adjC.comp adjF
  exact adj₁.rightAdjointUniq
    (adj₂.ofNatIsoLeft (derivedRestrictionRingEquivIso.{u, v} eB eC f).symm)

/-- The derived extension of scalars along `f : B → C` commutes with the equivalences given by
isomorphisms `B' ≃ B` and `C' ≃ C`. -/
noncomputable def derivedExtensionRingEquivIso
    {B C : Type u} [CommRing B] [CommRing C]
    {B' C' : Type (max v u)} [CommRing B'] [CommRing C']
    (eB : B' ≃+* B) (eC : C' ≃+* C) (f : B →+* C)
    (F : DerivedCategory (ModuleCat.{max v u} B) ⥤
      DerivedCategory (ModuleCat.{max v u} C))
    (alpha : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, max v u} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor alpha
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} B) (ComplexShape.up ℤ))]
    (G : DerivedCategory (ModuleCat.{max v u} B') ⥤
      DerivedCategory (ModuleCat.{max v u} C'))
    (beta : DerivedCategory.Q ⋙ G ⟶
      (ModuleCat.extendScalars.{max v u, max v u, max v u}
        (eC.symm.toRingHom.comp (f.comp eB.toRingHom))).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [G.IsLeftDerivedFunctor beta
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} B') (ComplexShape.up ℤ))] :
    let EB := Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eB)
    let EC := Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
    EB.functor ⋙ G ≅ F ⋙ EC.functor := by
  let EB := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eB)
  let EC := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
  let f' := eC.symm.toRingHom.comp (f.comp eB.toRingHom)
  let adjF := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, v}
    f F alpha
  let adjG :=
    CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{
      max v u, max v u, 0} f' G beta
  let adjEB := EB.toAdjunction
  let adjEC := EC.toAdjunction
  let adj₁ := adjEB.comp adjG
  let adj₂ := adjF.comp adjEC
  exact adj₁.ofNatIsoRight (derivedRestrictionRingEquivIso.{u, v} eB eC f)
    |>.leftAdjointUniq adj₂

end DCAG.DerivedRingEquivIso
