/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentGradedCoprod.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.QuasicoherentCoprod

/-!
# Direct sums of quasi-coherent modules

## Main definitions

* `SheafOfModules.overSigmaIso`: restriction to an object of the site commutes with direct sums.

## Main results

* `SheafOfModules.isQuasicoherent_coprod_of_small`: the direct sum of modules that have
  presentations over one common covering is quasi-coherent.

## References

* [Stacks Project, Tag 01BE](https://stacks.math.columbia.edu/tag/01BE)
-/

@[expose] public section

universe w' w u v₁ u₁

open CategoryTheory Limits CategoryTheory.Sheaf

/-- The category of presheaves of modules has direct sums over small index types. -/
instance (priority := high) presheafOfModules_hasColimitsOfShape_discrete
    {D : Type u₁} [Category.{v₁} D] {S : Dᵒᵖ ⥤ RingCat.{u}} (ι : Type w') [Small.{u} ι] :
    HasColimitsOfShape (Discrete ι) (PresheafOfModules.{u} S) :=
  haveI : HasColimitsOfShape (Discrete ι) AddCommGrpCat.{u} := inferInstance
  PresheafOfModules.hasColimitsOfShape S (Discrete ι)

/-- The category of sheaves of modules has direct sums over small index types. -/
instance (priority := high) sheafOfModules_hasColimitsOfShape_discrete
    {D : Type u₁} [Category.{v₁} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (ι : Type w') [Small.{u} ι] :
    HasColimitsOfShape (Discrete ι) (SheafOfModules.{u} S) :=
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    S (Discrete ι)

/-- A family of sheaves of modules over a small index type has a direct sum. -/
instance (priority := high) sheafOfModules_hasColimit_discrete
    {D : Type u₁} [Category.{v₁} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type w'} [Small.{u} ι] (F : Discrete ι ⥤ SheafOfModules.{u} S) : HasColimit F :=
  (sheafOfModules_hasColimitsOfShape_discrete ι).has_colimit F

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### Restriction to a slice site preserves coproducts -/

section Slice

variable [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction to an object of the site commutes with direct sums. -/
noncomputable def overSigmaIso [HasBinaryProducts C] {κ : Type u} (Q : κ → SheafOfModules.{u} R)
    (Y : C) : (∐ fun n ↦ (Q n).over Y) ≅ (∐ Q).over Y := by
  haveI : (overFunctor.{u} R Y).IsLeftAdjoint :=
    inferInstanceAs (SheafOfModules.pushforward.{u} (𝟙 (R.over Y))).IsLeftAdjoint
  haveI : PreservesColimitsOfSize.{u, u} (overFunctor.{u} R Y) :=
    (Adjunction.ofIsLeftAdjoint (overFunctor.{u} R Y)).leftAdjoint_preservesColimits
  exact (PreservesCoproduct.iso (overFunctor.{u} R Y) Q).symm

end Slice

/-! ### Coproducts indexed by a small type -/

section Small

variable {ι : Type w'} [Small.{u} ι] {P : ι → SheafOfModules.{u} R} [HasCoproduct P]

/-- The direct sum over a small index type is that over its copy in the smaller universe. -/
noncomputable def sigmaShrinkIso :
    (∐ fun j : Shrink.{u} ι ↦ P ((equivShrink ι).symm j)) ≅ ∐ P :=
  Sigma.whiskerEquiv (equivShrink ι).symm fun _ ↦ Iso.refl _

variable [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Quasi-coherent data for a direct sum of modules that have presentations over one common
covering. -/
noncomputable def QuasicoherentData.coprodOfSmall [HasBinaryProducts C] {I : Type w}
    (X : I → C) (hX : J.CoversTop X)
    (p : ∀ (i : I) (n : ι), ((P n).over (X i)).Presentation) :
    QuasicoherentData.{w} (∐ P) :=
  (QuasicoherentData.coprod (R := R)
      (P := fun j : Shrink.{u} ι ↦ P ((equivShrink ι).symm j)) X hX
      (fun i j ↦ p i ((equivShrink ι).symm j))
      (fun i ↦ overSigmaIso (fun j : Shrink.{u} ι ↦ P ((equivShrink ι).symm j))
        (X i))).ofIsIso sigmaShrinkIso.hom

/-- The direct sum of modules that have presentations over one common covering is quasi-coherent. -/
theorem isQuasicoherent_coprod_of_small [HasBinaryProducts C] {I : Type w}
    (X : I → C) (hX : J.CoversTop X)
    (p : ∀ (i : I) (n : ι), ((P n).over (X i)).Presentation) :
    (∐ P).IsQuasicoherent :=
  (QuasicoherentData.coprodOfSmall X hX p).isQuasicoherent

end Small

end SheafOfModules

end
