/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/Mono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Topology.Sheaves.Functors

/-!
# A closed immersion of locally ringed spaces is a monomorphism

A closed immersion `i : Z ⟶ X` of locally ringed spaces is a morphism whose map of spaces is a
closed embedding and whose map of structure sheaves is locally surjective.

## Main results

* `DCAG.ClosedImmersion.mono_of_isClosedEmbedding_of_isLocallySurjective`: a closed immersion is a
  monomorphism.
* `DCAG.ClosedImmersion.presheafedSpaceHom_eq_of_comp_eq`: the cancellation for presheafed spaces;
  the presheaf of the test object is a sheaf.

## Implementation notes

`TopCat.Presheaf.isLocallySurjective_iff` gives local surjectivity in terms of sections.

## References

* [Stacks Project, Tag 01HP](https://stacks.math.columbia.edu/tag/01HP)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.ClosedImmersion

section Presheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]
  {FA : A → A → Type*} {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory A FA]

/-- A locally surjective morphism of presheaves `f : F ⟶ G` can be cancelled on the left: two
morphisms `a b : G ⟶ H` into a `J`-separated presheaf `H` with `f ≫ a = f ≫ b` are equal. -/
theorem eq_of_isLocallySurjective_comp_eq {F G H : Cᵒᵖ ⥤ A} {f : F ⟶ G}
    (hf : Presheaf.IsLocallySurjective J f) (hH : Presheaf.IsSeparated J H) {a b : G ⟶ H}
    (hab : f ≫ a = f ≫ b) : a = b := by
  ext U
  refine DFunLike.ext _ _ fun t ↦ ?_
  refine hH U.unop (Presheaf.imageSieve f t) (hf.imageSieve_mem t) _ _ fun V g hg ↦ ?_
  have key : (f ≫ a).app (op V) (Presheaf.localPreimage f t g hg)
      = (f ≫ b).app (op V) (Presheaf.localPreimage f t g hg) := by rw [hab]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Presheaf.app_localPreimage] at key
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← a.naturality g.op,
    ← b.naturality g.op, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, key]

end Presheaf

section Pushforward

variable {C : Type*} [Category* C]

/-- Pushing forward presheaves along an inducing continuous map is faithful: every open of the
source is the preimage of an open of the target, so a morphism of presheaves is determined by
its components on preimages. -/
theorem pushforward_map_injective {S T : TopCat} {f : S ⟶ T} (hf : Topology.IsInducing f)
    {ℱ 𝒢 : S.Presheaf C} {a b : ℱ ⟶ 𝒢}
    (h : (TopCat.Presheaf.pushforward C f).map a = (TopCat.Presheaf.pushforward C f).map b) :
    a = b := by
  refine NatTrans.ext (funext fun W ↦ ?_)
  obtain ⟨W⟩ := W
  obtain ⟨t, ht, hts⟩ := hf.isOpen_iff.1 W.isOpen
  obtain rfl : (Opens.map f).obj ⟨t, ht⟩ = W := Opens.ext hts
  simpa only [TopCat.Presheaf.pushforward_map_app'] using NatTrans.congr_app h (op ⟨t, ht⟩)

end Pushforward

/-- Let `i : Z ⟶ X` be a morphism of presheafed spaces of commutative rings that is a closed
embedding of spaces and locally surjective on presheaves.  Then `i` can be cancelled on the right
against morphisms out of a presheafed space whose presheaf is a sheaf. -/
theorem presheafedSpaceHom_eq_of_comp_eq {Y Z X : PresheafedSpace.{u} CommRingCat.{u}}
    {i : Z ⟶ X} (hbase : Topology.IsClosedEmbedding i.base)
    (hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) i.c)
    (hY : Y.presheaf.IsSheaf) {g₁ g₂ : Y ⟶ Z} (h : g₁ ≫ i = g₂ ≫ i) : g₁ = g₂ := by
  have : Mono i.base := (TopCat.mono_iff_injective _).2 hbase.injective
  obtain ⟨b₁, c₁⟩ := g₁
  obtain ⟨b₂, c₂⟩ := g₂
  obtain rfl : b₁ = b₂ := (cancel_mono i.base).1 (congrArg PresheafedSpace.Hom.base h)
  have key : (⟨b₁ ≫ i.base, i.c ≫ (TopCat.Presheaf.pushforward _ i.base).map c₁⟩ :
      PresheafedSpace.Hom Y X)
      = ⟨b₁ ≫ i.base, i.c ≫ (TopCat.Presheaf.pushforward _ i.base).map c₂⟩ := h
  injection key with _ hcomp
  have hcc : c₁ = c₂ :=
    pushforward_map_injective hbase.isEmbedding.isInducing
      (eq_of_isLocallySurjective_comp_eq hsurj
        (TopCat.Sheaf.pushforward_sheaf_of_sheaf i.base
          (TopCat.Sheaf.pushforward_sheaf_of_sheaf b₁ hY)).isSeparated hcomp)
  subst hcc
  rfl

/-- A closed immersion of locally ringed spaces is a monomorphism. -/
theorem mono_of_isClosedEmbedding_of_isLocallySurjective {Z X : LocallyRingedSpace.{u}}
    (i : Z ⟶ X) (hbase : Topology.IsClosedEmbedding i.base)
    (hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.toTopCat) i.c) :
    Mono i where
  right_cancellation {Y} g₁ g₂ h := by
    refine LocallyRingedSpace.Hom.ext'
      (presheafedSpaceHom_eq_of_comp_eq (i := i.toHom) hbase hsurj Y.IsSheaf ?_)
    simpa only [LocallyRingedSpace.comp_toHom] using congrArg LocallyRingedSpace.Hom.toHom h

/-- A morphism of locally ringed spaces has at most one factorization through a monomorphism. -/
theorem subsingleton_factorization {Y Z X : LocallyRingedSpace.{u}} (i : Z ⟶ X) [Mono i]
    (f : Y ⟶ X) : Subsingleton {g : Y ⟶ Z // g ≫ i = f} :=
  ⟨fun g₁ g₂ ↦ Subtype.ext ((cancel_mono i).1 (g₁.2.trans g₂.2.symm))⟩

end DCAG.ClosedImmersion
