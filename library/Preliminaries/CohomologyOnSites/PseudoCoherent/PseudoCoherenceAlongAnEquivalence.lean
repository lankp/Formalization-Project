/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/PseudoCoherenceAlongAnEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shorter proofs; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.Perfect.PerfectnessAlongAnEquivalence
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives

/-!
# Pseudo-coherence along an equivalence of ringed sites

Let `X` and `Y` be ringed sites, `X.C ≌ Y.C` an equivalence of sites and `ρ` an isomorphism between
`O_X` and the direct image of `O_Y`. The induced equivalence between the derived categories
preserves and reflects `m`-pseudo-coherence.

## Main results

* `isPseudoCoherentFrom_mapDerivedCategory_pushforwardEquivalenceOfIsIso_iff`, in the namespace
  `AlgebraicGeometry.RingedSite`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.InternalHom
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe uX vX uY vY w dX dY

namespace AlgebraicGeometry.RingedSite

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
  (eqv : X.C ≌ Y.C) [hfun : eqv.functor.IsContinuous X.J Y.J]
  [hinv : eqv.inverse.IsContinuous Y.J X.J]
  (ρ : (ringSheaf X.O) ⟶
    (eqv.functor.sheafPushforwardContinuous RingCat.{w} X.J Y.J).obj
      (ringSheaf Y.O))
  [hρ : IsIso ρ]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ W : Y.C, HasSheafify (Y.J.over W) AddCommGrpCat.{w}]
  [∀ W : Y.C, (Y.J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{dY} (SheafOfModules.{w} (ringSheaf Y.O))]
  [HasDerivedCategory.{dX} (SheafOfModules.{w} (ringSheaf X.O))]

/-- The image of an `m`-pseudo-coherent object of `D(O_Y)` in `D(O_X)` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_mapDerivedCategory_pushforwardEquivalenceOfIsIso
    (K : DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O))) (m : ℤ)
    (hK : Y.IsPseudoCoherentFrom K m) :
    X.IsPseudoCoherentFrom
      ((pushforwardEquivalenceOfIsIso eqv ρ).functor.mapDerivedCategory.obj K) m := by
  have hψ (W : Y.C) : IsIso (siteEquivPsiOver (X := X) (Y := Y) eqv.symm ρ W) := by
    have : IsIso ((sheafToPresheaf _ _).map
        (siteEquivPsiOver (X := X) (Y := Y) eqv.symm ρ W)) :=
      inferInstanceAs (IsIso (Functor.whiskerLeft (Over.forget (eqv.symm.functor.obj W)).op ρ.hom))
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  have hη : ∀ W : Y.C, IsIso (SheafOfModules.unitToPushforwardObjUnit
      (siteEquivPsiOver (X := X) (Y := Y) eqv.symm ρ W)) := fun W =>
    have := hψ W
    SheafOfModules.isIso_unitToPushforwardObjUnit _
  have hTop : X.J.CoversTop eqv.inverse.obj := fun U ↦
    X.J.superset_covering (fun V f _ ↦ ⟨eqv.functor.obj U, ⟨f ≫ eqv.unit.app U⟩⟩) (X.J.top_mem U)
  exact isPseudoCoherentFrom_mapDerivedCategory (X := X) (Y := Y) eqv.inverse
    (pushforwardEquivalenceOfIsIso eqv ρ).functor
    (fun W ↦ (pushforwardEquivalenceOfIsIsoOver eqv ρ W).inverse)
    inferInstance inferInstance inferInstance
    (fun W ↦ Functor.additive_of_preserves_binary_products _)
    (fun W ↦ inferInstance) (fun W ↦ inferInstance) inferInstance hTop
    (fun W ↦ (@asIso _ _ _ _ _ (hη W)).symm)
    (fun W ↦ Iso.refl _) K m hK

/-- The structure map of the inverse equivalence is an isomorphism. -/
instance isIso_anyUniversePsiOfIso : IsIso (psiOfIso eqv ρ) := by
  have : IsIso ((sheafToPresheaf _ _).map (psiOfIso eqv ρ)) := by
    change IsIso (Functor.whiskerRight (NatTrans.op eqv.counit)
        (ringSheaf Y.O).obj ≫
      Functor.whiskerLeft eqv.inverse.op (inv ρ.hom))
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun W ↦ ?_
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (Functor.map_isIso (ringSheaf Y.O).obj
        (eqv.counit.app W.unop).op)
      (inferInstanceAs (IsIso ((inv ρ.hom).app _)))
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- An object of `D(O_Y)` is `m`-pseudo-coherent if and only if its image in `D(O_X)` is. -/
theorem isPseudoCoherentFrom_mapDerivedCategory_pushforwardEquivalenceOfIsIso_iff
    (K : DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O)))
    (m : ℤ) :
    X.IsPseudoCoherentFrom
        ((pushforwardEquivalenceOfIsIso eqv ρ).functor.mapDerivedCategory.obj K) m ↔
      Y.IsPseudoCoherentFrom K m := by
  refine ⟨fun h ↦ ?_,
    isPseudoCoherentFrom_mapDerivedCategory_pushforwardEquivalenceOfIsIso eqv ρ K m⟩
  set e := pushforwardEquivalenceOfIsIso eqv ρ
  have h' := isPseudoCoherentFrom_mapDerivedCategory_pushforwardEquivalenceOfIsIso eqv.symm
    (psiOfIso eqv ρ) _ m h
  change Y.IsPseudoCoherentFrom
    (e.inverse.mapDerivedCategory.obj (e.functor.mapDerivedCategory.obj K)) m at h'
  let i := DerivedCategory.Q.objObjPreimageIso K
  refine Y.isPseudoCoherentFrom_of_iso m h' (i.symm ≪≫ DerivedCategory.Q.mapIso
    ((Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app _ ≪≫
      ((Functor.mapHomologicalComplexCompIso e.unitIso.symm (ComplexShape.up ℤ)).app _).symm) ≪≫
      (e.inverse.mapDerivedCategoryFactors.app _).symm ≪≫ e.inverse.mapDerivedCategory.mapIso
        ((e.functor.mapDerivedCategoryFactors.app _).symm ≪≫ e.functor.mapDerivedCategory.mapIso i))

end AlgebraicGeometry.RingedSite

end
