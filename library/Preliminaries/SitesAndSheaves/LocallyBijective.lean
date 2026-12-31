/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/LocallyBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import Preliminaries.Tags.StacksAttribute

/-!
# Injective and surjective maps of sheaves of sets

A map `φ : F ⟶ G` of sheaves of sets is injective if it is injective on sections, and surjective
if every section of `G` is, on a covering, in the image. These are
`CategoryTheory.Sheaf.IsLocallyInjective` and `CategoryTheory.Sheaf.IsLocallySurjective`.

## Main results

* `CategoryTheory.Presheaf.isLocallyInjective_of_hasEnoughObjects_injective` and
  `CategoryTheory.Presheaf.isLocallySurjective_of_hasEnoughObjects_surjective`: a map of
  presheaves is locally injective or surjective if every object has a covering by objects over
  which it is injective or surjective.

## References

* [Stacks Project, Tag 00WM](https://stacks.math.columbia.edu/tag/00WM)
-/

@[expose] public section

open CategoryTheory Opposite

namespace CategoryTheory.Presheaf

universe w v' v u u'

variable {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D] {FD : D → D → Type*} {CD : D → Type w}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{w} D FD]
  (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ D} (φ : F ⟶ G) {B : ObjectProperty C}

/-- Let every object have a covering by objects satisfying `B`. A sieve on `X` is covering if it
contains every morphism that factors through a morphism `V ⟶ X` with `B V`. -/
private theorem mem_of_forall_comp_of_hasEnoughObjects {X : C} (S : Sieve X)
    (hB : J.HasEnoughObjects B)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ X), B V → ∀ ⦃W : C⦄ (a : W ⟶ V), S (a ≫ f)) : S ∈ J X := by
  obtain ⟨I, V, f, hf, hBV⟩ := hB X
  refine J.superset_covering ?_ hf
  rintro W g hg
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
  exact h (f i) (hBV i) a

/-- If every object has a covering by objects over which `φ` is injective, then `φ` is locally
injective. -/
theorem isLocallyInjective_of_hasEnoughObjects_injective
    (hB : J.HasEnoughObjects B) (hinj : ∀ ⦃U : C⦄, B U → Function.Injective (φ.app (op U))) :
    IsLocallyInjective J φ where
  equalizerSieve_mem {X} x y h := by
    refine mem_of_forall_comp_of_hasEnoughObjects J _ hB fun V f hV W a ↦ ?_
    have key : F.map f.op x = F.map f.op y :=
      hinj hV (by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h])
    rw [Presheaf.equalizerSieve_apply, op_comp, F.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, key]

/-- If every object has a covering by objects over which `φ` is surjective, then `φ` is locally
surjective. -/
theorem isLocallySurjective_of_hasEnoughObjects_surjective
    (hB : J.HasEnoughObjects B) (hsurj : ∀ ⦃U : C⦄, B U → Function.Surjective (φ.app (op U))) :
    IsLocallySurjective J φ where
  imageSieve_mem {_} s :=
    mem_of_forall_comp_of_hasEnoughObjects J _ hB fun _ f hV _ a ↦
      (imageSieve φ s).downward_closed (hsurj hV (G.map f.op s)) a

end CategoryTheory.Presheaf

namespace CategoryTheory

add_to_stacks 00WM "(1) A map of sheaves is injective on sections if and only if it is locally
  injective."
  CategoryTheory.Sheaf.isLocallyInjective_iff_injective

add_to_stacks 00WM "(2) Every section of the target is, on a covering, in the image."
  CategoryTheory.Sheaf.IsLocallySurjective

end CategoryTheory
