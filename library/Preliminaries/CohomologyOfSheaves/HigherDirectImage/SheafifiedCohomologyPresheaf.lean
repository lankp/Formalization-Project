/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RightDerivedFunctorComparison
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOnSites.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.StacksAttribute

/-!
# Higher direct images as sheafified cohomology presheaves

For a morphism of ringed spaces `f : X ⟶ Y`, the `n`-th higher direct image of a sheaf of modules
on `X` is the sheaf associated to the presheaf `V ↦ Hⁿ(f⁻¹(V), -)`. The same holds for the
cohomology sheaves of the derived direct image of a bounded below complex.

## Main definitions

* `preimageCohomologyPresheafEvaluationIso`: the values of the cohomology presheaf, the right
  derived functor of `cohFunctor`.
* `higherDirectImageIsoSheafifyPreimageCohomology`: the higher direct images.
* `preimageHypercohomologyPresheaf`: the presheaf `V ↦ Hⁱ(f⁻¹(V), K)` of a bounded below complex.
* `preimageHypercohomologyPresheafEvaluationIso`,
  `derivedPushforwardPlusHomologyIsoSheafifyPreimageHypercohomology`: the same for bounded
  below complexes.

## References

* [The Stacks Project, Tag 01E4](https://stacks.math.columbia.edu/tag/01E4)
* [The Stacks Project, Tag 01E2](https://stacks.math.columbia.edu/tag/01E2)
* [The Stacks Project, Tag 01ER](https://stacks.math.columbia.edu/tag/01ER)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.SheafifiedHigherDirectImage

add_to_stacks 01E2 Hrestrict
add_to_stacks 01ER "left exact" SheafOfModules.Finite.forgetPreservesFiniteLimits

namespace DCAG.Cohomology.HigherDirectImagePresheaf

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

variable {X Y : RingedSpace.{u, u}}

attribute [local instance] RingedSpaceModuleAdjunction.modulePushforward_isRightAdjoint

/-- The value at `V` of the cohomology presheaf is `Hⁿ(f⁻¹(V), -)`, naturally in the module. -/
@[stacks 01E4 "values on opens"]
public noncomputable def preimageCohomologyPresheafEvaluationIso
    (f : X ⟶ Y) (V : Opens Y.carrier) (n : ℕ) :
    (cohFunctor.{u, u, u, u, u, u} (opensMap f) (structureSheafRing X) (structureSheafRing Y)
        (structureSheafHom f)).rightDerived n ⋙
        PresheafOfModules.toPresheaf (structureSheafRing Y).obj ⋙
        (evaluation (Opens Y.carrier)ᵒᵖ AddCommGrpCat.{u}).obj (op V) ≅
    Hfunctor (structureSheafRing X) ((opensMap f).obj V) n := by
  let F := cohFunctor.{u, u, u, u, u, u}
    (opensMap f) (structureSheafRing X) (structureSheafRing Y) (structureSheafHom f)
  let G := PresheafOfModules.toPresheaf (structureSheafRing Y).obj ⋙
    (evaluation (Opens Y.carrier)ᵒᵖ AddCommGrpCat.{u}).obj (op V)
  change F.rightDerived n ⋙ G ≅ (F ⋙ G).rightDerived n
  exact rightDerivedPostcomposeIso (F := F) G n

/-- The `n`-th higher direct image is the sheaf associated to the presheaf `V ↦ Hⁿ(f⁻¹(V), -)`,
naturally in the module. -/
@[stacks 01E4 "associated sheaf"]
public noncomputable def higherDirectImageIsoSheafifyPreimageCohomology
    (f : X ⟶ Y) (n : ℕ) :
    (modulePushforward f).rightDerivedPlus n ≅
      (cohFunctor.{u, u, u, u, u, u} (opensMap f) (structureSheafRing X) (structureSheafRing Y)
          (structureSheafHom f)).rightDerived n ⋙
        PresheafOfModules.sheafification (𝟙 (structureSheafRing Y).obj) := by
  let F := cohFunctor.{u, u, u, u, u, u}
    (opensMap f) (structureSheafRing X) (structureSheafRing Y) (structureSheafHom f)
  let Q := modulePushforward f ⋙ SheafOfModules.forget (structureSheafRing Y)
  let a := PresheafOfModules.sheafification (𝟙 (structureSheafRing Y).obj)
  let ePush := pushforwardIsoForgetCompSheafification
    (opensMap f) (structureSheafRing X) (structureSheafRing Y) (structureSheafHom f)
  haveI : (modulePushforward f).Additive := modulePushforward_additive f
  haveI : (SheafOfModules.pushforward (structureSheafHom f)).Additive := by
    change (modulePushforward f).Additive
    exact modulePushforward_additive f
  haveI : Q.Additive := by dsimp [Q]; infer_instance
  haveI : a.Additive := by
    dsimp [a]
    exact sheafification_additive (structureSheafRing Y)
  haveI : (Q ⋙ a).Additive := Functor.additive_of_iso ePush
  haveI : Limits.PreservesFiniteLimits a := by dsimp [a]; infer_instance
  haveI : Limits.PreservesFiniteColimits a := ⟨fun _ _ _ ↦
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (structureSheafRing Y).obj)).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩
  let e0 := rightDerivedPlusNatIsoOfIso ePush n
  let e1 := rightDerivedPlusPostcomposeIso Q a (n : ℤ)
  let e2 : Q.rightDerived n ≅ F.rightDerived n :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro M N g; rfl)
  exact e0 ≪≫ e1.symm ≪≫
    Functor.isoWhiskerRight (derivedPlusToStandard Q n ≪≫ e2) a

/-- The presheaf `V ↦ Hⁱ(f⁻¹(V), K)` of a bounded below complex `K`. -/
public noncomputable abbrev preimageHypercohomologyPresheaf (f : X ⟶ Y)
    (K : DerivedCategory.Plus (SheafOfModules.{u} (structureSheafRing X))) (i : ℤ) :
    PresheafOfModules.{u} (structureSheafRing Y).obj :=
  (DerivedCategory.Plus.homologyFunctor _ i).obj
    ((modulePushforward f ⋙
      SheafOfModules.forget (structureSheafRing Y)).rightDerivedFunctorPlus.obj K)

/-- The value at `V` of the presheaf `V ↦ Hⁱ(f⁻¹(V), -)` is the `i`-th hypercohomology on `f⁻¹(V)`,
naturally in the bounded below complex. -/
@[stacks 01E4 "bounded below values on opens"]
public noncomputable def preimageHypercohomologyPresheafEvaluationIso
    (f : X ⟶ Y) (V : Opens Y.carrier) (i : ℤ) :
    (modulePushforward f ⋙ SheafOfModules.forget (structureSheafRing Y)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor _ i ⋙
        PresheafOfModules.toPresheaf (structureSheafRing Y).obj ⋙
        (evaluation (Opens Y.carrier)ᵒᵖ AddCommGrpCat.{u}).obj (op V) ≅
      (secF (structureSheafRing X) ((opensMap f).obj V)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} i := by
  let P := modulePushforward f ⋙ SheafOfModules.forget (structureSheafRing Y)
  let G := PresheafOfModules.toPresheaf (structureSheafRing Y).obj ⋙
    (evaluation (Opens Y.carrier)ᵒᵖ AddCommGrpCat.{u}).obj (op V)
  exact (postcomposeHomologyIso P G i).symm

/-- The `i`-th cohomology sheaf of the derived direct image of a bounded below complex `K` is the
sheaf associated to `V ↦ Hⁱ(f⁻¹(V), K)`, naturally in `K`. -/
@[stacks 01E4 "bounded below associated sheaf", ega "0 12.4.3" "special case"]
public noncomputable def
    derivedPushforwardPlusHomologyIsoSheafifyPreimageHypercohomology
    (f : X ⟶ Y) (i : ℤ) :
    (modulePushforward f).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor _ i ≅
      (modulePushforward f ⋙ SheafOfModules.forget (structureSheafRing Y)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor _ i ⋙
          PresheafOfModules.sheafification (𝟙 (structureSheafRing Y).obj) := by
  let P := modulePushforward f ⋙ SheafOfModules.forget (structureSheafRing Y)
  let a := PresheafOfModules.sheafification (𝟙 (structureSheafRing Y).obj)
  let Hs := DerivedCategory.Plus.homologyFunctor (SheafOfModules (structureSheafRing Y)) i
  let ePush := pushforwardIsoForgetCompSheafification
    (opensMap f) (structureSheafRing X) (structureSheafRing Y) (structureSheafHom f)
  haveI : (modulePushforward f).Additive := modulePushforward_additive f
  haveI : (SheafOfModules.pushforward (structureSheafHom f)).Additive := by
    change (modulePushforward f).Additive
    exact modulePushforward_additive f
  haveI : P.Additive := by dsimp [P]; infer_instance
  haveI : a.Additive := by
    dsimp [a]
    exact sheafification_additive (structureSheafRing Y)
  haveI : (P ⋙ a).Additive := Functor.additive_of_iso ePush
  let eDerived := rightDerivedFunctorPlusNatIsoOfIso ePush
  haveI : Limits.PreservesFiniteLimits a := by dsimp [a]; infer_instance
  haveI : Limits.PreservesFiniteColimits a := ⟨fun _ _ _ ↦
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (structureSheafRing Y).obj)).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩
  let eComp := postcomposeHomologyIso P a i
  exact Functor.isoWhiskerRight eDerived Hs ≪≫ eComp

end DCAG.Cohomology.HigherDirectImagePresheaf
