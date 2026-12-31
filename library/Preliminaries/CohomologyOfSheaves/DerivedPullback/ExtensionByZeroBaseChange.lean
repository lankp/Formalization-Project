/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/ExtensionByZeroBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback

/-!
# Base change of extension by zero along a morphism of ringed spaces

Let `f : X ⟶ Y` be a morphism of ringed spaces, `U` an open subspace of `Y` and `U' = f^{-1} U`. For
a sheaf of `O_Y`-modules `F` there is a natural isomorphism
`f^*(j_{U,!} j_U^* F) ≅ j_{U',!} j_{U'}^* (f^* F)`.

## Main definitions

* `DCAG.Cohomology.ExtensionByZeroBaseChange.modulePullbackExtensionRestrictionIso`: the
  isomorphism.

## Main results

* `DCAG.Cohomology.ExtensionByZeroBaseChange.isIso_jStar_map_of_stalk_isIso`,
  `DCAG.Cohomology.ExtensionByZeroBaseChange.isIso_stalk_of_isIso_jStar_map`: the restriction of a
  morphism to `U` is an isomorphism if and only if its stalks in `U` are.
* `DCAG.Cohomology.ExtensionByZeroBaseChange.isIso_counit_modulePullback_extensionRestriction`: the
  counit of `j_{U',!} ⊣ j_{U'}^*` is an isomorphism at `f^*(j_{U,!} j_U^* F)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Topology (openSubspace)
open RingedSpaceModuleAdjunction ExtensionByZeroModules

universe u

namespace DCAG.Cohomology.ExtensionByZeroBaseChange

/-! ### Crossing between module stalks and abelian-group stalks -/

/-- A module stalk vanishes exactly when the stalk of the underlying sheaf of abelian groups
does: the two have the same carrier. -/
lemma isZero_stalkObj_iff {Z : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}) (z : Z)
    (M : SheafOfModules.{u} O) :
    IsZero (AlgebraicGeometry.SheafOfModules.stalkObj O z M) ↔
      IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf z) := by
  rw [ModuleCat.isZero_iff_subsingleton, AddCommGrpCat.isZero_iff_subsingleton]
  exact Iff.rfl

/-- A morphism of sheaves of modules is invertible on the module stalk at `z` exactly when it is
invertible on the stalk at `z` of the underlying sheaves of abelian groups: forgetting the module
structure on stalks is `AlgebraicGeometry.SheafOfModules.stalkFunctorCompForget₂`, which is the
identity, and it reflects isomorphisms. -/
lemma isIso_stalkMap_iff {Z : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}) (z : Z)
    {M N : SheafOfModules.{u} O} (φ : M ⟶ N) :
    IsIso (AlgebraicGeometry.SheafOfModules.stalkMap O z φ) ↔
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map ((toAb O).map φ)) := by
  let R := TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Z) O.obj z
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · exact (Functor.map_isIso _ _ : IsIso ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
      (AlgebraicGeometry.SheafOfModules.stalkMap O z φ)))
  · have : IsIso ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        (AlgebraicGeometry.SheafOfModules.stalkMap O z φ)) := h
    exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

/-! ### Restriction to an open subspace detects isomorphisms on the stalks inside it -/

/-- The stalk of `j_U^*φ` at `u ∈ U` is invertible exactly when the stalk of `φ` at `u` is. -/
private lemma isIso_stalk_jStar_map_iff {Z : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}) (W : Opens Z)
    {M N : SheafOfModules.{u} O} (φ : M ⟶ N) (z : Z) (hz : z ∈ W) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (⟨z, hz⟩ : openSubspace W)).map
      ((toAb (resRing W O)).map ((jStar W O).map φ))) ↔
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map ((toAb O).map φ)) := by
  rw [toAb_jStar_map W O φ]
  exact TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff W _ _ ((toAb O).map φ) ⟨z, hz⟩

/-- If the stalks of a morphism of sheaves of modules at the points of `U` are isomorphisms, then
its restriction to `U` is an isomorphism. -/
lemma isIso_jStar_map_of_stalk_isIso {Z : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}) (W : Opens Z)
    {M N : SheafOfModules.{u} O} (φ : M ⟶ N)
    (h : ∀ z : Z, z ∈ W → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
      ((toAb O).map φ))) :
    IsIso ((jStar W O).map φ) :=
  isIso_of_stalk_isIso (resRing W O) ((jStar W O).map φ) fun u ↦
    (isIso_stalk_jStar_map_iff O W φ (W.inclusion' u) u.2).2 (h _ u.2)

/-- If the restriction of a morphism to `U` is an isomorphism, then so are its stalks at the points
of `U`. -/
lemma isIso_stalk_of_isIso_jStar_map {Z : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}) (W : Opens Z)
    {M N : SheafOfModules.{u} O} (φ : M ⟶ N)
    (hφ : IsIso ((jStar W O).map φ)) (z : Z) (hz : z ∈ W) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map ((toAb O).map φ)) :=
  (isIso_stalk_jStar_map_iff O W φ z hz).1 (Functor.map_isIso _ _)

/-- `j_U^*` of the counit of `j_{U,!} ⊣ j_U^*` is an isomorphism, by the right triangle
identity. -/
lemma isIso_jStar_map_counit {Z : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}) (W : Opens Z)
    (G : SheafOfModules.{u} O) :
    IsIso ((jStar W O).map ((jShriekAdjunction W O).counit.app G)) := by
  have := isIso_jShriekAdjunction_unit W O
  exact isIso_of_hom_comp_eq_id _ ((jShriekAdjunction W O).right_triangle_components G)

/-! ### Stalks of a pullback -/

section Pullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- If the stalk of `N` at `f x` is zero, then the stalk of `f^* N` at `x` is zero. -/
lemma isZero_stalk_modulePullback_obj (N : SheafOfModules.{u} (structureSheafRing Y))
    (x : X.carrier)
    (h : IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.val.presheaf
      (f.hom.base x))) :
    IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      ((modulePullback f).obj N).val.presheaf x) := by
  rw [← isZero_stalkObj_iff]
  refine IsZero.of_iso ?_ (_root_.DCAG.RingedSpace.stalkModulePullbackIso f x N)
  exact Functor.map_isZero _ ((isZero_stalkObj_iff (structureSheafRing Y) (f.hom.base x) N).2 h)

/-- If the stalk of a morphism at `f x` is an isomorphism, then the stalk of its pullback at `x` is
an isomorphism. -/
lemma isIso_stalk_modulePullback_map {M N : SheafOfModules.{u} (structureSheafRing Y)}
    (φ : M ⟶ N) (x : X.carrier)
    (h : IsIso
      (AlgebraicGeometry.SheafOfModules.stalkMap (structureSheafRing Y) (f.hom.base x) φ)) :
    IsIso (AlgebraicGeometry.SheafOfModules.stalkMap (structureSheafRing X) x
      ((modulePullback f).map φ)) := by
  have h2 : IsIso ((_root_.DCAG.RingedSpace.stalkBaseChange f x).map
      (AlgebraicGeometry.SheafOfModules.stalkMap (structureSheafRing Y) (f.hom.base x) φ)) :=
    Functor.map_isIso _ _
  exact (NatIso.isIso_map_iff
    (_root_.DCAG.RingedSpace.stalkModulePullbackFunctorIso f x) φ).2 h2

end Pullback

/-! ### The base change isomorphism -/

section BaseChange

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (U : Opens Y.carrier)

/-- The pullback of `j_{U,!}j_U^*F` has vanishing stalks outside `U' = f^{-1}U`. -/
lemma isZero_stalk_modulePullback_extensionRestriction
    (F : SheafOfModules.{u} (structureSheafRing Y))
    (x : X.carrier) (hx : x ∉ (Opens.map f.hom.base).obj U) :
    IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      ((modulePullback f).obj
        ((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).obj F)).val.presheaf
        x) :=
  isZero_stalk_modulePullback_obj f _ x
    (isZero_stalk_jShriek U (structureSheafRing Y) ((jStar U (structureSheafRing Y)).obj F)
      (f.hom.base x) hx)

/-- The counit of the adjunction `j_{U',!} ⊣ j_{U'}^*` is an isomorphism at
`f^*(j_{U,!} j_U^* F)`. -/
lemma isIso_counit_modulePullback_extensionRestriction
    (F : SheafOfModules.{u} (structureSheafRing Y)) :
    IsIso ((jShriekAdjunction ((Opens.map f.hom.base).obj U) (structureSheafRing X)).counit.app
      ((modulePullback f).obj
        ((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).obj F))) :=
  counit_isIso_of_stalk_isZero _ _ _ fun x hx ↦
    isZero_stalk_modulePullback_extensionRestriction f U F x hx

/-- The functor `j_{U',!} j_{U'}^*` maps the pullback of the counit `j_{U,!} j_U^* F ⟶ F` to an
isomorphism. -/
lemma isIso_extensionRestriction_map_modulePullback_counit
    (F : SheafOfModules.{u} (structureSheafRing Y)) :
    IsIso ((jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
        jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)).map
      ((modulePullback f).map ((jShriekAdjunction U (structureSheafRing Y)).counit.app F))) := by
  have hstar : IsIso ((jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X)).map
      ((modulePullback f).map ((jShriekAdjunction U (structureSheafRing Y)).counit.app F))) := by
    refine isIso_jStar_map_of_stalk_isIso (structureSheafRing X) _ _ fun x hx ↦ ?_
    refine (isIso_stalkMap_iff (structureSheafRing X) x _).1
      (isIso_stalk_modulePullback_map f _ x ?_)
    exact (isIso_stalkMap_iff (structureSheafRing Y) (f.hom.base x) _).2
      (isIso_stalk_of_isIso_jStar_map (structureSheafRing Y) U _
        (isIso_jStar_map_counit (structureSheafRing Y) U F) (f.hom.base x) hx)
  rw [Functor.comp_map]
  infer_instance

/-- The counit of `j_{U',!} ⊣ j_{U'}^*`, whiskered into the pullback of `j_{U,!}j_U^*`. -/
def extensionRestrictionPullbackCounit :
    ((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)) ⋙ modulePullback f) ⋙
        (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
          jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)) ⟶
      (jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)) ⋙ modulePullback f :=
  Functor.whiskerLeft _
    (jShriekAdjunction ((Opens.map f.hom.base).obj U) (structureSheafRing X)).counit

/-- `j_{U',!}j_{U'}^*` of the pullback of the counit of `j_{U,!} ⊣ j_U^*`. -/
def extensionRestrictionPullbackComparison :
    ((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)) ⋙ modulePullback f) ⋙
        (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
          jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)) ⟶
      modulePullback f ⋙ (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
        jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)) :=
  Functor.whiskerRight
    (Functor.whiskerRight (jShriekAdjunction U (structureSheafRing Y)).counit (modulePullback f))
    (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
      jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X))

/-- The transformation `extensionRestrictionPullbackCounit f U` is a natural isomorphism. -/
instance isIso_extensionRestrictionPullbackCounit :
    IsIso (extensionRestrictionPullbackCounit f U) := by
  have h : ∀ F, IsIso ((extensionRestrictionPullbackCounit f U).app F) := fun F ↦
    isIso_counit_modulePullback_extensionRestriction f U F
  exact NatIso.isIso_of_isIso_app _

/-- The transformation `extensionRestrictionPullbackComparison f U` is a natural isomorphism. -/
instance isIso_extensionRestrictionPullbackComparison :
    IsIso (extensionRestrictionPullbackComparison f U) := by
  have h : ∀ F, IsIso ((extensionRestrictionPullbackComparison f U).app F) := fun F ↦
    isIso_extensionRestriction_map_modulePullback_counit f U F
  exact NatIso.isIso_of_isIso_app _

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces, `U` an open subspace of `Y` and `U' = f^{-1} U`.
This is the natural isomorphism `f^*(j_{U,!} j_U^* F) ≅ j_{U',!} j_{U'}^*(f^* F)`. -/
def modulePullbackExtensionRestrictionIso :
    (jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)) ⋙ modulePullback f ≅
      modulePullback f ⋙ (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
        jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)) :=
  (asIso (extensionRestrictionPullbackCounit f U)).symm ≪≫
    asIso (extensionRestrictionPullbackComparison f U)

end BaseChange

end DCAG.Cohomology.ExtensionByZeroBaseChange

end
