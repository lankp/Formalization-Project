/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCocycle/Trivialisation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCocycle.Transpose

/-!
# The morphism from the restriction to the direct image on sections

Let `ι : D ⟶ X` be an open immersion, `p : X ⟶ D` a morphism with `p ≫ ι = 𝟙` and `N` a module on
`X`. The morphism from the restriction of `N` along `ι` to `p_* N` is on sections over `T` the
restriction map of `N` for `p⁻¹(T) = ι(T)`.

## Main results

* `twistTrivialisation_app`: on sections over `T`, `twistTrivialisation` is the restriction map of
  `N` for `p⁻¹(T) = ι(T)`.
* `twistTrivialisation_val_app_apply`: the morphism `twistTrivialisation` carries a section over `T`
  to its restriction for `p⁻¹(T) = ι(T)`.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ProjTwistCocycle

universe u

section Trivialisation

variable {X D : Scheme.{u}} (p : X ⟶ D) (ι : D ⟶ X) (hpi : p ≫ ι = 𝟙 X) (N : X.Modules)
  [IsOpenImmersion ι]

/-- A composite of two restriction maps is a restriction map. -/
private theorem presheaf_map_comp_eq {U V W : X.Opens} (f : op V ⟶ op U) (g : op U ⟶ op W)
    (h : op V ⟶ op W) : N.presheaf.map f ≫ N.presheaf.map g = N.presheaf.map h :=
  (Functor.map_comp N.presheaf f g).symm.trans
    (congrArg N.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

/-- On sections over `T`, `twistTrivialisation` is the restriction map of `N` for `p⁻¹(T) = ι(T)`.
-/
theorem twistTrivialisation_app (T : D.Opens) :
    (twistTrivialisation p ι hpi N).app T =
      N.presheaf.map (eqToHom (preimage_eq_image p ι hpi T)).op := by
  have hnat := (twistTrivialisation p ι hpi N).mapPresheaf.naturality
    (eqToHom (ι.preimage_image_eq T).symm).op
  simp only [Scheme.Modules.mapPresheaf_app] at hnat
  have hpre := twistTrivialisation_app_preimage p ι hpi N (ι ''ᵁ T)
  have hid : N.presheaf.map (homOfLE (ι.image_preimage_le (ι ''ᵁ T))).op ≫
      ((Scheme.Modules.restrictFunctor ι).obj N).presheaf.map
        (eqToHom (ι.preimage_image_eq T).symm).op = 𝟙 _ := by
    exact (presheaf_map_comp_eq N _ _ (𝟙 _)).trans (N.presheaf.map_id _)
  refine Eq.trans (Category.id_comp _).symm ?_
  refine Eq.trans (congrArg (fun z ↦ z ≫ (twistTrivialisation p ι hpi N).app T) hid).symm ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun z ↦ N.presheaf.map
    (homOfLE (ι.image_preimage_le (ι ''ᵁ T))).op ≫ z) hnat) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun z ↦ z ≫ ((Scheme.Modules.pushforward p).obj N).presheaf.map
    (eqToHom (ι.preimage_image_eq T).symm).op) hpre) ?_
  rw [Scheme.Modules.pushforwardCongr_inv_app_app,
    Scheme.Modules.pushforward_obj_presheaf_map]
  exact presheaf_map_comp_eq N _ _ _

/-- The morphism `twistTrivialisation` carries a section over `T` to its restriction for `p⁻¹(T) =
ι(T)`. -/
theorem twistTrivialisation_val_app_apply (T : D.Opens)
    (y : ((Scheme.Modules.restrictFunctor ι).obj N).val.obj (op T)) :
    (twistTrivialisation p ι hpi N).val.app (op T) y =
      N.val.map (eqToHom (preimage_eq_image p ι hpi T)).op y :=
  congr($(twistTrivialisation_app p ι hpi N T) y)

end Trivialisation

end DCAG.AlgebraicGeometry.ProjTwistCocycle

end
