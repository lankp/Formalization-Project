/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Higher direct images of sheaves of modules as associated sheaves

Let `f : (C, O_C) ⟶ (D, O_D)` be a morphism of ringed sites, given by a continuous functor
`u : D ⥤ C` and a morphism `φ : O_D ⟶ f_* O_C`. Let `F` be a sheaf of `O_C`-modules. Then
`R^i f_* F` is the sheaf associated to the presheaf of `O_D`-modules `V ↦ H^i(u(V), F)`.

This presheaf is the `i`-th right derived functor of the functor that maps `F` to the presheaf
`V ↦ F(u(V))`. Its value at `V` is `H^i(u(V), F)` with scalars restricted along
`O_D(V) ⟶ O_C(u(V))`.

## Main definitions

* `DCAG.Cohomology.SheafifiedHigherDirectImage.cohPresheafModule`: the presheaf `V ↦ H^i(u(V), F)`.
* `DCAG.Cohomology.SheafifiedHigherDirectImage.cohomologyOverObject`: the module `H^i(u(V), F)`.

## Main results

* `DCAG.Cohomology.SheafifiedHigherDirectImage.higherDirectImage_iso_sheafify_cohomologyPresheaf`:
  the sheaf `R^i f_* F` is associated to this presheaf.
* `DCAG.Cohomology.SheafifiedHigherDirectImage.cohPresheafModule_evaluation_iso`: the values of the
  presheaf.

## References

* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 071G](https://stacks.math.columbia.edu/tag/071G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ u₁ v₂ u₂ uRing uMod

variable {Dsite : Type u₁} [Category.{v₁} Dsite] {Csite : Type u₂} [Category.{v₂} Csite]
  {J𝒟 : GrothendieckTopology Dsite} {J𝒞 : GrothendieckTopology Csite}
  (u : Dsite ⥤ Csite) [u.IsContinuous J𝒟 J𝒞]
  (O𝒞 : Sheaf J𝒞 RingCat.{uRing}) (O𝒟 : Sheaf J𝒟 RingCat.{uRing})
  (φ : O𝒟 ⟶ (u.sheafPushforwardContinuous RingCat.{uRing} J𝒟 J𝒞).obj O𝒞)
  [HasSheafify J𝒞 AddCommGrpCat.{uMod}] [J𝒞.WEqualsLocallyBijective AddCommGrpCat.{uMod}]

namespace CategoryTheory.SheafOfModules

variable [HasSheafify J𝒟 AddCommGrpCat.{uMod}] [J𝒟.WEqualsLocallyBijective AddCommGrpCat.{uMod}]

/-- The direct image of sheaves of modules is additive. -/
instance pushforward_additive : (SheafOfModules.pushforward.{uMod} φ).Additive where
  map_add := rfl

end CategoryTheory.SheafOfModules

namespace DCAG.Cohomology.SheafifiedHigherDirectImage

/-- The functor that maps a sheaf of `O_C`-modules `F` to the presheaf of `O_D`-modules
`V ↦ F(u(V))`. -/
@[sga "7 VI 3.1(b)"]
noncomputable def cohFunctor : SheafOfModules.{uMod} O𝒞 ⥤ PresheafOfModules.{uMod} O𝒟.obj :=
  SheafOfModules.forget O𝒞 ⋙ PresheafOfModules.pushforward φ.hom

/-- The functor `cohFunctor` is additive. -/
instance cohFunctor_additive : (cohFunctor.{v₁, u₁, v₂, u₂, uRing, uMod} u O𝒞 O𝒟 φ).Additive where
  map_add := rfl

/-- Restriction of scalars along a homomorphism of rings is exact. -/
@[ega "III 7.1.3" "Exactness of ρ_*", sga "5 X 3.3" "more general"]
theorem restrictScalars_preservesHomology {R S : Type uRing} [Ring R] [Ring S] (f : R →+* S) :
    (ModuleCat.restrictScalars.{uMod} f).PreservesHomology := by
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{uMod} f) := ⟨fun _ ↦ ⟨inferInstance⟩⟩
  have : PreservesFiniteColimits (ModuleCat.restrictScalars.{uMod} f) :=
    ⟨fun _ ↦ ⟨inferInstance⟩⟩
  exact Functor.preservesHomologyOfExact _

section Cohomology

variable [EnoughInjectives (SheafOfModules.{uMod} O𝒞)]

/-- The cohomology `H^i(u(V), F)` of a sheaf of `O_C`-modules, as a module over `O_C(u(V))`. -/
@[ega "0 12.1.1",
  ega "0 12.2.1" "H^p(f⁻¹V",
  ega "0 12.4.2" "special case",
  sga "4 V 2.1.2" "special case",
  sga "4 V 2.4.1",
  sga "4½ Arcata 1.6.5" "more general",
  sga "4½ Cycle 1.1.3" "special case"]
noncomputable def cohomologyOverObject (i : ℕ) (V : Dsite) (F : SheafOfModules.{uMod} O𝒞)
    [(_root_.SheafOfModules.evaluation.{uMod} O𝒞 (op (u.obj V))).Additive] :
    ModuleCat.{uMod} (O𝒞.obj.obj (op (u.obj V))) :=
  ((_root_.SheafOfModules.evaluation O𝒞 (op (u.obj V))).rightDerived i).obj F

/-- The presheaf of `O_D`-modules `V ↦ H^i(u(V), F)`. -/
@[ega "0 12.2.1" "partial",
  ega "0 12.4.6" "special case",
  sga "4 V 2.4.2" "more general",
  sga "7 VI 3.1(b)"]
noncomputable def cohPresheafModule (i : ℕ) (F : SheafOfModules.{uMod} O𝒞) :
    PresheafOfModules.{uMod} O𝒟.obj :=
  ((cohFunctor u O𝒞 O𝒟 φ).rightDerived i).obj F

/-- The value of the presheaf `V ↦ H^i(u(V), F)` at `V` is `H^i(u(V), F)`, with scalars restricted
along `O_D(V) ⟶ O_C(u(V))`. -/
@[sga "4 V 2.4.2" "more general"]
theorem cohPresheafModule_evaluation_iso
    [∀ V : Dsite, (_root_.SheafOfModules.evaluation.{uMod} O𝒞 (op (u.obj V))).Additive]
    (i : ℕ) (F : SheafOfModules.{uMod} O𝒞) (V : Dsite) :
    Nonempty
      ((PresheafOfModules.evaluation O𝒟.obj (op V)).obj (cohPresheafModule u O𝒞 O𝒟 φ i F) ≅
        (ModuleCat.restrictScalars (φ.hom.app (op V)).hom).obj
          (cohomologyOverObject u O𝒞 i V F)) := by
  let ρ : O𝒟.obj.obj (op V) →+* O𝒞.obj.obj (op (u.obj V)) := (φ.hom.app (op V)).hom
  have := restrictScalars_preservesHomology.{uRing, uMod} ρ
  exact ⟨((cohFunctor u O𝒞 O𝒟 φ).rightDerivedCompIso
      (PresheafOfModules.evaluation O𝒟.obj (op V)) i).symm.app F ≪≫
    ((_root_.SheafOfModules.evaluation O𝒞 (op (u.obj V))).rightDerivedCompIso
      (ModuleCat.restrictScalars ρ) i).app F⟩

end Cohomology

variable [HasSheafify J𝒟 AddCommGrpCat.{uMod}] [J𝒟.WEqualsLocallyBijective AddCommGrpCat.{uMod}]

/-- The sheaf of `O_D`-modules associated to a presheaf of `O_D`-modules. -/
noncomputable def moduleSheafification :
    PresheafOfModules.{uMod} O𝒟.obj ⥤ SheafOfModules.{uMod} O𝒟 :=
  PresheafOfModules.sheafification (𝟙 O𝒟.obj)

/-- The functor from presheaves of modules to the associated sheaves is exact. -/
@[sga "4 IV 13.6" "special case", sga "7 VI 3.1(a)" "more general"]
theorem sheafification_preservesHomology :
    (PresheafOfModules.sheafification.{uMod} (𝟙 O𝒟.obj)).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- The functor from presheaves of modules to the associated sheaves is additive. -/
theorem sheafification_additive :
    (PresheafOfModules.sheafification.{uMod} (𝟙 O𝒟.obj)).Additive :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 O𝒟.obj)).left_adjoint_additive

/-- The direct image `f_* F` is the sheaf associated to its underlying presheaf. -/
noncomputable def pushforwardIsoForgetCompSheafification :
    SheafOfModules.pushforward.{uMod} φ ≅
      (SheafOfModules.pushforward φ ⋙ SheafOfModules.forget O𝒟) ⋙
        PresheafOfModules.sheafification (𝟙 O𝒟.obj) :=
  (SheafOfModules.pushforward φ).rightUnitor.symm ≪≫
    (SheafOfModules.pushforward φ).isoWhiskerLeft
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 O𝒟.obj)).counit).symm

/-- The higher direct image `R^i f_* F` is the sheaf associated to the presheaf `V ↦ H^i(u(V), F)`.
Only the continuity of `u` is needed. -/
@[stacks 072W,
  ega "0 12.4.3" "degree-0 complex",
  sga "4 V 5.1" "1)",
  ega "0 12.2.1" "partial",
  sga "4 VIII 5.1" "more general"]
theorem higherDirectImage_iso_sheafify_cohomologyPresheaf
    [EnoughInjectives (SheafOfModules.{uMod} O𝒞)] (i : ℕ) (F : SheafOfModules.{uMod} O𝒞) :
    Nonempty
      (((SheafOfModules.pushforward φ).rightDerived i).obj F ≅
        (moduleSheafification O𝒟).obj (cohPresheafModule u O𝒞 O𝒟 φ i F)) := by
  have := sheafification_preservesHomology.{v₁, u₁, uRing, uMod} O𝒟
  have := sheafification_additive.{v₁, u₁, uRing, uMod} O𝒟
  exact ⟨(Functor.rightDerivedIsoOfNatIso
      (pushforwardIsoForgetCompSheafification u O𝒞 O𝒟 φ) i ≪≫
    (cohFunctor u O𝒞 O𝒟 φ).rightDerivedCompIso
      (PresheafOfModules.sheafification (𝟙 O𝒟.obj)) i).app F⟩

end DCAG.Cohomology.SheafifiedHigherDirectImage

end
