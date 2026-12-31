/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Gate18b/FlatRestrictionFreeModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessFreeModuleUniverse
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorFreeModuleUniverse
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction to an object preserves flatness

## References

* [Stacks Project, Tag 0E8J](https://stacks.math.columbia.edu/tag/0E8J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules.FlatRestriction.FreeModuleUniverse

universe a w v u

open AlgebraicGeometry (RingedSite)
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.SheafOfModules.TensorColimits (tensorLeft_preservesColimits)
open DCAG.Sites.ExtensionByZero.FreeModuleUniverse
  (tensorLeftIsoSheafTensorRight extendByZero sliceSheafTensorRight restrictionTensorIso)

section SheafLevel

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v a}]
  [HasWeakSheafify J AddCommGrpCat.{max v a}]

/-- The tensor product with a sheaf of modules preserves finite colimits. -/
private theorem tensorLeft_preservesFiniteColimits (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{max v a} (ringSheaf O)) :
    PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max v a, max v a} O).obj F) := by
  have : PreservesColimitsOfSize.{0, max v a}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max v a, max v a} O).obj F) :=
    tensorLeft_preservesColimits J O F
  exact PreservesColimitsOfSize.preservesFiniteColimits
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max v a, max v a} O).obj F)

/-- The tensor product with a sheaf of modules is additive. -/
private instance tensorLeft_additive (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{max v a} (ringSheaf O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max v a, max v a} O).obj F).Additive :=
  have := tensorLeft_preservesFiniteColimits J O F
  rightExactFunctor_le_additiveFunctor _ _ _ this

/-- The tensor product with a flat sheaf of modules is exact. -/
private theorem tensorLeft_exact_of_isFlat (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{max v a} (ringSheaf O))
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) :
    exactFunctor _ _
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max v a, max v a} O).obj F) := by
  have hRight : exactFunctor _ _
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max v a, max v a} O).flip.obj F) := hF
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
    (tensorLeftIsoSheafTensorRight J O F).symm hRight

end SheafLevel

section Flat

/-- Let `E : B ⥤ A` preserve and reflect exactness, `T` be exact and `G` preserve finite colimits,
with `E ⋙ T ≅ G ⋙ E`. Then `G` is exact. -/
theorem exactFunctor_of_reflecting_extension
    {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
    (E : B ⥤ A) (T : A ⥤ A) (G : B ⥤ B)
    [E.Additive] [T.Additive] [G.Additive]
    (hE : ∀ S : ShortComplex B, (S.map E).Exact ↔ S.Exact)
    (hT : exactFunctor A A T) (hG : PreservesFiniteColimits G)
    (α : E ⋙ T ≅ G ⋙ E) :
    exactFunctor B B G := by
  have hmap : ∀ S : ShortComplex B, S.Exact → (S.map G).Exact := by
    intro S hS
    have hSE : (S.map E).Exact := (hE S).2 hS
    have hSET : ((S.map E).map T).Exact := by
      have hT' := (exactFunctor_iff T).mp hT
      have : PreservesFiniteLimits T := hT'.1
      have : PreservesFiniteColimits T := hT'.2
      exact hSE.map T
    have hIso : S.map (E ⋙ T) ≅ S.map (G ⋙ E) := S.mapNatIso α
    have hSGE : (S.map (G ⋙ E)).Exact := by
      apply (ShortComplex.exact_iff_of_iso hIso).mp
      simpa only [ShortComplex.map_comp] using hSET
    exact (hE (S.map G)).1 (by simpa only [ShortComplex.map_comp] using hSGE)
  rw [exactFunctor_iff]
  refine ⟨?_, hG⟩
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono G).2
  intro S hS
  refine ⟨hmap S hS.exact, ?_⟩
  let Smono : ShortComplex B := ShortComplex.mk (0 : S.X₁ ⟶ S.X₁) S.f (by simp)
  have hSmono : Smono.Exact := (Smono.exact_iff_mono (by simp [Smono])).2 hS.mono_f
  exact ((Smono.map G).exact_iff_mono (by simp [Smono])).1 (hmap Smono hSmono)

variable (X : RingedSite.{u, v, w}) (U : X.C)
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max v a}]
  [HasWeakSheafify X.J AddCommGrpCat.{max v a}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{max v a}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{max v a}]

/-- Extension by zero is additive. -/
private instance extendByZero_additive : (extendByZero.{max v a} X U).Additive :=
  have : PreservesFiniteColimits (extendByZero.{max v a} X U) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (extendByZero.{max v a} X U)
  rightExactFunctor_le_additiveFunctor _ _ _ this

/-- Restriction to an object of a ringed site preserves flatness. -/
@[stacks 0E8J "for modules in a larger universe", sga "4 V 1.6.1"]
theorem isFlat_over
    (F : SheafOfModules.{max v a} (ringSheaf X.O))
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) :
    AlgebraicGeometry.SheafOfModules.IsFlat (O := X.O.over U) (F.over U) := by
  have : HasSheafify X.J AddCommGrpCat.{max v a} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : HasSheafify (X.J.over U) AddCommGrpCat.{max v a} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have hG : exactFunctor _ _
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, max v a, max v a}
        (X.O.over U)).obj (F.over U)) :=
    @exactFunctor_of_reflecting_extension
      _ _ _ _ _ _
      (extendByZero.{max v a} X U)
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max v a, max v a} X.O).obj F)
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, max v a, max v a}
        (X.O.over U)).obj (F.over U))
      inferInstance inferInstance
      (tensorLeft_additive (X.J.over U) (X.O.over U) (F.over U))
      (fun S ↦ DCAG.Sites.ExtensionByZero.FreeModuleUniverse.extensionByZero_exact_iff.{a,
        w, v, u} X.J (ringSheaf X.O) U S)
      (tensorLeft_exact_of_isFlat X.J X.O F hF)
      (tensorLeft_preservesFiniteColimits (X.J.over U) (X.O.over U) (F.over U))
      (Functor.isoWhiskerLeft (extendByZero.{max v a} X U)
          (tensorLeftIsoSheafTensorRight X.J X.O F) ≪≫
        restrictionTensorIso.{max v a} X U F ≪≫
        Functor.isoWhiskerRight
          (tensorLeftIsoSheafTensorRight (X.J.over U) (X.O.over U) (F.over U)).symm
          (extendByZero.{max v a} X U))
  change exactFunctor _ _
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, max v a, max v a}
      (X.O.over U)).flip.obj (F.over U))
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
    (tensorLeftIsoSheafTensorRight (X.J.over U) (X.O.over U) (F.over U)) hG

end Flat

end DCAG.SheafOfModules.FlatRestriction.FreeModuleUniverse
