/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleDual/Evaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf

/-!
# The evaluation pairing of an invertible module sheaf, and uniqueness of tensor inverses

## Main definitions

* `DCAG.SheafOfModules.Scheme.evaluationIso`: the evaluation pairing `L^∨ ⊗ L ≅ 𝒪_Y` of an
  invertible module sheaf on a scheme.
* `DCAG.RingedSpace.tensorIsoUnitPullback`: the pullback of a trivializing pairing `L ⊗ N ≅ 𝒪`.

## Main results

* `DCAG.SheafOfModules.isInvertible_of_tensorIsoUnit`: a sheaf of modules admitting a trivializing
  pairing with an invertible sheaf is invertible.
* `DCAG.SheafOfModules.isIso_evaluation_of_isInvertible`: the evaluation pairing of an invertible
  module sheaf with its dual is an isomorphism, on an arbitrary ringed space.
* `DCAG.SheafOfModules.Scheme.isIso_evaluation_of_isInvertible`: the evaluation pairing of an
  invertible module sheaf with its dual is an isomorphism, on an arbitrary ringed space.

## References

* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 040A](https://stacks.math.columbia.edu/tag/040A)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction (modulePullback modulePullbackPushforwardAdjunction
  modulePushforward modulePushforward_isRightAdjoint structureSheafHom)

universe v u w

namespace DCAG.SheafOfModules

section Uniqueness

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A sheaf of modules admitting a trivializing pairing with an invertible sheaf is invertible. -/
theorem isInvertible_of_tensorIsoUnit
    (L A : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (hA : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O)
        (forget₂ CommRingCat RingCat) (hO)⟩).obj (A)).obj (L)) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    IsInvertible O hO L :=
  (isInvertible_iff_exists_tensor_iso_unit L).mpr
    ⟨A, ⟨tensorSheafBraiding O hO L A ≪≫ hA⟩⟩

end Uniqueness

section RingedSpace

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- The evaluation pairing of an invertible module sheaf with its dual is an isomorphism, on an
arbitrary ringed space. -/
theorem isIso_evaluation_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] :
    IsIso (evaluation X.presheaf (structureSheafRing X).property L) :=
  Invertible.isIso_evaluation X.presheaf (structureSheafRing X).property L

end RingedSpace

section Scheme

variable (Y : AlgebraicGeometry.Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))

/-- The evaluation pairing of an invertible module sheaf with its dual is an isomorphism on a
scheme, a scheme being in particular a ringed space. -/
theorem Scheme.isIso_evaluation_of_isInvertible
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L] :
    IsIso (evaluation Y.presheaf (structureSheafRing Y.toRingedSpace).property L) :=
  _root_.DCAG.SheafOfModules.isIso_evaluation_of_isInvertible L

/-- The evaluation pairing `L^∨ ⊗ L ≅ 𝒪_Y` of an invertible module sheaf on a scheme. -/
noncomputable def Scheme.evaluationIso
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (Y.presheaf) (forget₂ CommRingCat RingCat)
        ((structureSheafRing Y.toRingedSpace).property)⟩).obj
        ((dualSheaf Y.presheaf (structureSheafRing Y.toRingedSpace).property L))).obj (L)) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
        (structureSheafRing Y.toRingedSpace).property) :=
  have := Scheme.isIso_evaluation_of_isInvertible Y L
  asIso (evaluation Y.presheaf (structureSheafRing Y.toRingedSpace).property L)

end Scheme

end DCAG.SheafOfModules

namespace DCAG.RingedSpace

/-- The pullback of a trivializing pairing `L ⊗ N ≅ 𝒪`. -/
noncomputable def tensorIsoUnitPullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (A B : SheafOfModules.{u} (structureSheafRing Y))
    (hAB : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.sheaf.obj,
        Presheaf.isSheaf_of_isSheaf_comp _ (Y.sheaf.obj) (forget₂ CommRingCat RingCat)
        ((structureSheafRing Y).property)⟩).obj (A)).obj (B)) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf Y.sheaf.obj
        (structureSheafRing Y).property))
    (hcomp : IsIso (comparison f A B)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.sheaf.obj,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
        ((structureSheafRing X).property)⟩).obj (((modulePullback f).obj A))).obj
        (((modulePullback f).obj B))) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj
        (structureSheafRing X).property) := by
  letI : (_root_.SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f
  letI : (modulePullback f).IsLeftAdjoint :=
    ⟨_, ⟨modulePullbackPushforwardAdjunction f⟩⟩
  letI : (Opens.map f.hom.base).Final := CategoryTheory.final_of_representablyFlat _
  have hu : IsIso (_root_.SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)) :=
    inferInstance
  exact (@asIso _ _ _ _ (comparison f A B) hcomp).symm ≪≫ (modulePullback f).mapIso hAB ≪≫
    @asIso _ _ _ _ (_root_.SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)) hu

end DCAG.RingedSpace

end
