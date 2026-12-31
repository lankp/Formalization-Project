/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SliceExtensionExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Preliminaries.ModulesOnSites.Presheaf.SliceAdjunctions

/-!
# The extension by zero of presheaves of modules is exact

Let `O` be a presheaf of rings on a category and `U` an object.

## Main results

* `DCAG.Sites.OverModules.extensionFunctor_preservesMonos`: extension by zero from the slice over
  `U` preserves monomorphisms.

## References

* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 0494](https://stacks.math.columbia.edu/tag/0494)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.OverModules

universe v u w m t a

section Coproducts

/-- A coproduct of monomorphisms of modules is a monomorphism. -/
lemma mono_sigmaMap {R : Type w} [Ring R] {ι : Type v}
    {A B : ι → ModuleCat.{max v t, w} R} [HasCoproduct A] [HasCoproduct B]
    (p : ∀ i, A i ⟶ B i) (hp : ∀ i, Mono (p i)) : Mono (Limits.Sigma.map p) := by
  classical
  let l : DirectSum ι (fun i => A i) →ₗ[R] DirectSum ι (fun i => B i) :=
    DirectSum.lmap (R := R) (M := fun i => A i) (N := fun i => B i) fun i => (p i).hom
  have hl : Function.Injective l :=
    (DirectSum.lmap_injective (R := R) (M := fun i => A i) (N := fun i => B i)
      (f := fun i => (p i).hom)).mpr fun i => (ModuleCat.mono_iff_injective (p i)).1 (hp i)
  have hdecomp : Limits.Sigma.map p =
      (ModuleCat.coprodIsoDirectSum A).hom ≫ ModuleCat.ofHom l ≫
        (ModuleCat.coprodIsoDirectSum B).inv := by
    apply Sigma.hom_ext
    intro i
    have hlof : ModuleCat.ofHom (DirectSum.lof R ι (fun i => A i) i) ≫ ModuleCat.ofHom l =
        p i ≫ ModuleCat.ofHom (DirectSum.lof R ι (fun i => B i) i) :=
      ModuleCat.hom_ext (LinearMap.ext fun x => DirectSum.lmap_lof _ _ _)
    rw [Limits.Sigma.ι_map, ← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom,
      ← Category.assoc, hlof, Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv]
  have : Mono (ModuleCat.ofHom l) := (ModuleCat.mono_iff_injective _).2 hl
  rw [hdecomp]
  infer_instance

end Coproducts

section Construction

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) [UnivLE.{v, a}]

/-- On the summand indexed by `p : X ⟶ U`, the morphism `j_{U!} f` is the component of `f` at
the object `p` of `C/U`, followed by the inclusion of the corresponding summand. -/
lemma ι_comp_extensionFunctor_map_app
    {M M' : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U)}
    (f : M ⟶ M') (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    Sigma.ι (extensionSummands O U M X) p ≫
        ((extensionFunctor.{v, u, w, a} O U).map f).app X =
      f.app (op (Over.mk p)) ≫ Sigma.ι (extensionSummands O U M' X) p :=
  (ι_comp_extensionHomBackward O U M
    (f ≫ extensionHomForward O U M' (𝟙 (extensionPresheaf O U M'))) X p).trans rfl

/-- On sections over `X`, `j_{U!} f` is the coproduct of the components of `f` at the objects
of `C/U` lying over `X`. -/
lemma extensionFunctor_map_app_eq
    {M M' : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf O U)}
    (f : M ⟶ M') (X : Cᵒᵖ) :
    ((extensionFunctor.{v, u, w, a} O U).map f).app X =
      Limits.Sigma.map (f := extensionSummands O U M' X)
        (g := extensionSummands O U M X) fun p => f.app (op (Over.mk p)) :=
  Sigma.hom_ext _ _ fun p => (ι_comp_extensionFunctor_map_app O U f X p).trans
    (Limits.Sigma.ι_map (f := extensionSummands O U M' X) (g := extensionSummands O U M X)
      (fun q => f.app (op (Over.mk q))) p).symm

end Construction

section Exactness

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)

/-- Extension from the slice category preserves monomorphisms: a monomorphism of presheaves of
modules is injective on sections, and a coproduct of injective maps of modules is injective. -/
lemma extensionFunctor_preservesMonos :
    (extensionFunctor.{v, u, w, max v t} O U).PreservesMonomorphisms where
  preserves {M M'} f hf := by
    apply PresheafOfModules.mono_of_injective
    intro X
    have hmono : Mono (Limits.Sigma.map (f := extensionSummands O U M' X)
        (g := extensionSummands O U M X) fun p => f.app (op (Over.mk p))) :=
      mono_sigmaMap _ fun p => (ModuleCat.mono_iff_injective _).2
        (PresheafOfModules.injective_of_mono f (op (Over.mk p)))
    exact (ModuleCat.mono_iff_injective _).1 (extensionFunctor_map_app_eq O U f X ▸ hmono)

end Exactness

end DCAG.Sites.OverModules
