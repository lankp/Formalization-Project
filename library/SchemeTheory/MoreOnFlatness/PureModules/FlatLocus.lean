/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/FlatLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The flat locus of a module

Let `f : X ⟶ S` be a morphism of schemes and `F` an `𝒪_X`-module.  The flat locus of `F` is
the set of points of `X` at which `F` is flat over `S`.

## Main definitions

* `AlgebraicGeometry.flatLocus`: the flat locus.

## Main results

* `AlgebraicGeometry.isFlatOverAt_restrict_iff`: flatness at a point may be tested on an open
  subscheme.

## References

* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The map from the stalk of the restriction of `F` along an open immersion `j` to the stalk of
`F`. -/
noncomputable def restrictStalkMap {W X : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (w : W) :
    (F.restrict j).presheaf.stalk w ⟶ F.presheaf.stalk (j w) :=
  (Scheme.Modules.restrictStalkNatIso j w).hom.app F

/-- The map `restrictStalkMap` sends the germ of a section of the restriction to the germ of the
corresponding section of `F`. -/
private theorem restrictStalkMap_germ {W X : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) {w : W} {T : W.Opens} (hT : w ∈ T) (t : Γ(F.restrict j, T)) :
    restrictStalkMap j F w ((F.restrict j).presheaf.germ T w hT t) =
      F.presheaf.germ (j ''ᵁ T) (j w) ⟨w, hT, rfl⟩ ((F.restrictAppIso j T).hom t) := by
  have h := congrArg (fun z : Γ(F.restrict j, T) ⟶ F.presheaf.stalk (j w) => z t)
    (Scheme.Modules.germ_restrictStalkNatIso_hom_app j w F hT)
  exact h

/-- The map `restrictStalkMap` is semilinear on germs. -/
private theorem restrictStalkMap_germ_smul {W X : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) {w : W} {T : W.Opens} (hT : w ∈ T) (hw : j w ∈ j ''ᵁ T)
    (r : Γ(X, j ''ᵁ T)) (t : Γ(F.restrict j, T)) :
    restrictStalkMap j F w
        ((j.stalkMap w).hom (X.presheaf.germ (j ''ᵁ T) (j w) hw r) •
          (F.restrict j).presheaf.germ T w hT t) =
      X.presheaf.germ (j ''ᵁ T) (j w) hw r •
        restrictStalkMap j F w ((F.restrict j).presheaf.germ T w hT t) := by
  have hr : (j.stalkMap w).hom (X.presheaf.germ (j ''ᵁ T) (j w) hw r) =
      W.presheaf.germ T w hT ((j.appIso T).hom r) := by
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appIso_hom]
    exact (W.presheaf.germ_res_apply _ w hT _).symm
  have ht : (F.restrictAppIso j T).hom ((j.appIso T).hom r • t) =
      r • (F.restrictAppIso j T).hom t :=
    (Scheme.Modules.smul_restrictAppIso_hom_apply j F T _ t).trans (by simp)
  rw [hr, restrictStalkMap_germ]
  exact (congrArg (restrictStalkMap j F w)
    (PresheafOfModules.germ_smul (F.restrict j).val w T hT _ t).symm).trans
      ((restrictStalkMap_germ j F hT _).trans ((congrArg _ ht).trans
        (PresheafOfModules.germ_smul F.val (j w) _ _ r _)))

/-- The map `restrictStalkMap` is semilinear over the stalk map of `j`. -/
theorem restrictStalkMap_smul {W X : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (w : W) (a : X.presheaf.stalk (j w))
    (m : (F.restrict j).presheaf.stalk w) :
    restrictStalkMap j F w ((j.stalkMap w).hom a • m) = a • restrictStalkMap j F w m := by
  obtain ⟨V, hV, r, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨T, hT, t, rfl⟩ := (F.restrict j).presheaf.exists_germ_eq m
  have hT' : w ∈ T ⊓ j ⁻¹ᵁ V := ⟨hT, hV⟩
  have hJ : j ''ᵁ (T ⊓ j ⁻¹ᵁ V) ≤ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hw : j w ∈ j ''ᵁ (T ⊓ j ⁻¹ᵁ V) := ⟨w, hT', rfl⟩
  rw [← X.presheaf.germ_res_apply (homOfLE hJ) (j w) hw r,
    ← (F.restrict j).presheaf.germ_res_apply (homOfLE inf_le_left) w hT' t]
  exact restrictStalkMap_germ_smul j F hT' _ _ _

/-- Let `j` be an open immersion.  The restriction of `F` along `j` is flat over `S` at `w` if and
only if `F` is flat over `S` at `j w`. -/
theorem isFlatOverAt_restrict_iff {W X S : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ S) (F : X.Modules) (w : W) :
    IsFlatOverAt (j ≫ f).toLRSHom.toShHom (F.restrict j) w ↔
      IsFlatOverAt f.toLRSHom.toShHom F (j w) := by
  let G := F.restrict j
  let _ : Module (S.presheaf.stalk (f (j w))) (G.presheaf.stalk w) :=
    Module.compHom _ ((j ≫ f).stalkMap w).hom
  let _ : Module (S.presheaf.stalk (f (j w))) (F.presheaf.stalk (j w)) :=
    Module.compHom _ (f.stalkMap (j w)).hom
  have hsmul (a : S.presheaf.stalk (f (j w))) (m : G.presheaf.stalk w) :
      restrictStalkMap j F w (a • m) = a • restrictStalkMap j F w m := by
    change restrictStalkMap j F w (((j ≫ f).stalkMap w).hom a • m) =
      (f.stalkMap (j w)).hom a • restrictStalkMap j F w m
    rw [Scheme.Hom.stalkMap_comp]
    exact restrictStalkMap_smul j F w ((f.stalkMap (j w)).hom a) m
  have _ : IsIso (restrictStalkMap j F w) :=
    ((Scheme.Modules.restrictStalkNatIso j w).app F).isIso_hom
  let e : G.presheaf.stalk w ≃ₗ[S.presheaf.stalk (f (j w))] F.presheaf.stalk (j w) :=
    LinearEquiv.ofBijective
      { toFun := restrictStalkMap j F w
        map_add' := (restrictStalkMap j F w).hom.map_add
        map_smul' := hsmul }
      (ConcreteCategory.bijective_of_isIso (restrictStalkMap j F w))
  change Module.Flat (S.presheaf.stalk (f (j w))) (G.presheaf.stalk w) ↔
    Module.Flat (S.presheaf.stalk (f (j w))) (F.presheaf.stalk (j w))
  exact Module.Flat.equiv_iff e

/-- The set of points of `X` at which `F` is flat over `S`. -/
abbrev flatLocus {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) : Set X :=
  {x | IsFlatOverAt f.toLRSHom.toShHom F x}

end AlgebraicGeometry
