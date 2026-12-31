/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ExtensionEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.Localization.Relocalize
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# The extension of a sheaf along a change of base scheme

Let `g : S ⟶ S'` be a morphism of a big fppf site.  The presheaf-level extension of a sheaf `F` on
the big fppf site of `S` sends `T'` over `S'` to `∐_{φ : T' ⟶ S} F(T' →φ S)`, the coproduct over the
factorizations of the structure morphism of `T'` through `S`.  It is a sheaf, and extension is left
adjoint to restriction along `Over.map g`.

## Main definitions

* `AlgebraicGeometry.relocalizeSheafFunctor`: the extension as a functor on sheaves.
* `AlgebraicGeometry.relocalizeSheafAdjunction`: it is left adjoint to restriction.

## Main results

* `AlgebraicGeometry.isSheaf_relocalizePresheafFunctor`: the extension of a sheaf is a sheaf.
* `AlgebraicGeometry.isIso_relocalizeOfRestricted`: the formula for the extension.

## References

* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')

/-- The presheaf-level extension of a sheaf on the big fppf site of `S` along `g : S ⟶ S'` is a
sheaf on the big fppf site of `S'`. -/
theorem isSheaf_relocalizePresheafFunctor (F : Sheaf (B.topology.over S) (Type u)) :
    Presheaf.IsSheaf (B.topology.over S')
      ((OverShriek.relocalizePresheafFunctor g).obj F.obj) := by
  have _ : B.topology.Subcanonical := BigFppfSite.subcanonical_topology B
  have hy (X : B.Schemes) : Presieve.IsSheaf B.topology (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hover {P} (h : Presheaf.IsSheaf B.topology P) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Sheaf.over (⟨P, h⟩ : Sheaf B.topology (Type u)) S').property
  rw [isSheaf_iff_isSheaf_of_type]
  refine OverShriek.isSheaf_fiber (𝟙 (yoneda.obj S'))
    (OverShriek.presheafToYoneda F.obj ≫ yoneda.map g)
    (hover ((isSheaf_iff_isSheaf_of_type _ _).2
      (OverShriek.isSheaf_presheaf B.topology F.obj (hy S)
        ((isSheaf_iff_isSheaf_of_type _ F.obj).1 F.property))))
    (hover ((isSheaf_iff_isSheaf_of_type _ _).2 (hy S'))).isSeparated

/-- The extension of sheaves along `g : S ⟶ S'`, from the big fppf site of `S` to that of `S'`. -/
noncomputable def relocalizeSheafFunctor :
    Sheaf (B.topology.over S) (Type u) ⥤ Sheaf (B.topology.over S') (Type u) where
  obj F := ⟨(OverShriek.relocalizePresheafFunctor g).obj F.obj,
    isSheaf_relocalizePresheafFunctor B S S' g F⟩
  map f := ObjectProperty.homMk ((OverShriek.relocalizePresheafFunctor g).map f.hom)
  map_id F := by ext; rfl
  map_comp f h := by ext; rfl

/-- The extension of sheaves along `g` is left adjoint to restriction along `Over.map g`. -/
noncomputable def relocalizeSheafAdjunction :
    relocalizeSheafFunctor B S S' g ⊣
      (Over.map g).sheafPushforwardContinuous (Type u)
        (B.topology.over S) (B.topology.over S') :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ ObjectProperty.homMk (OverShriek.relocalizeToRestricted g f.hom)
          invFun := fun f ↦ ObjectProperty.homMk (OverShriek.relocalizeOfRestricted g f.hom)
          left_inv := fun f ↦ Sheaf.hom_ext
            (OverShriek.relocalizeOfRestricted_relocalizeToRestricted g f.hom)
          right_inv := fun f ↦ Sheaf.hom_ext
            (OverShriek.relocalizeToRestricted_relocalizeOfRestricted g f.hom) }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- **Part (1) of [Stacks, Tag 03I4].** Let `g : S ⟶ S'` be a morphism of a big fppf site and let
`L` be left adjoint to restriction of sheaves along `Over.map g`.  For a sheaf `F` on the big fppf
site of `S`, the canonical map to `L F` from the presheaf
`T' ↦ ∐_{φ : T' ⟶ S} F(T' →φ S)` is an isomorphism. -/
@[stacks 03I4 "extension_evaluation"]
theorem isIso_relocalizeOfRestricted
    {L : Sheaf (B.topology.over S) (Type u) ⥤ Sheaf (B.topology.over S') (Type u)}
    (adj : L ⊣ (Over.map g).sheafPushforwardContinuous (Type u)
      (B.topology.over S) (B.topology.over S'))
    (F : Sheaf (B.topology.over S) (Type u)) :
    IsIso (OverShriek.relocalizeOfRestricted g (adj.unit.app F).hom) := by
  let adj₀ := relocalizeSheafAdjunction B S S' g
  let e := adj₀.leftAdjointUniq adj
  have h : (adj.unit.app F).hom = OverShriek.relocalizeToRestricted g (e.hom.app F).hom :=
    congrArg (·.hom) ((adj₀.unit_leftAdjointUniq_hom_app adj F).symm.trans
      (adj₀.homEquiv_unit _ _ _).symm)
  rw [h]
  exact (OverShriek.relocalizeOfRestricted_relocalizeToRestricted g (e.hom.app F).hom).symm ▸
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (e.hom.app F)))

end AlgebraicGeometry
