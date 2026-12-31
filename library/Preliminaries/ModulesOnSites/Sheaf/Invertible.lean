/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.SheavesOfModules.LocallyFree
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Locally trivial sheaves of modules

## Main definitions

* `DCAG.SheafOfModules.Invertible.IsLocallyTrivial`: a sheaf of modules is locally isomorphic to the
  structure sheaf.
* `DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank`: a sheaf of modules is finite locally
  free of a given rank.

## Main results

* `DCAG.SheafOfModules.Invertible.isLocallyTrivial_iff_isFiniteLocallyFreeOfRank_one`: a sheaf of
  modules is locally trivial if and only if it is finite locally free of rank one.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory Limits

universe u v u₁ v₁

namespace DCAG.SheafOfModules.Invertible

section Module

variable (A : Type u) [CommSemiring A] (M : Type v) [AddCommMonoid M] [Module A M]

/-- An invertible module over a local ring is isomorphic to the ring: the Picard group of a
local ring is trivial, so an invertible module is free, and an invertible free module is
isomorphic to the ring. -/
@[ega "I 2.4.8" "partial"]
theorem nonempty_linearEquiv_of_module_invertible [IsLocalRing A] [Module.Invertible A M] :
    Nonempty (M ≃ₗ[A] A) :=
  Module.Invertible.free_iff_linearEquiv.mp inferInstance

end Module

section Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

section Free

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free sheaf of `R`-modules on a type with a unique element is the structure sheaf: the
coproduct of a single copy of `SheafOfModules.unit R` is that copy. -/
noncomputable def freeUniqueIso (I : Type u) [Unique I] :
    SheafOfModules.free (R := R) I ≅ SheafOfModules.unit R :=
  coproductUniqueIso _

end Free

variable [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules is finite locally free of rank `r` if it admits local generators which are
locally free data and whose indexing types are all equivalent to `Fin r`. -/
abbrev IsFiniteLocallyFreeOfRank (M : SheafOfModules.{u} R) (r : ℕ) : Prop :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, v₁, u₁} M r

/-- A sheaf of modules is locally trivial if it is isomorphic to the structure sheaf over each
member of a family of objects that covers the site. -/
class IsLocallyTrivial (M : SheafOfModules.{u} R) : Prop where
  /-- There is a covering of the terminal object trivializing the sheaf of modules. -/
  exists_trivializing_cover :
    ∃ (I : Type u₁) (X : I → C) (_ : J.CoversTop X),
      ∀ i, Nonempty (M.over (X i) ≅ SheafOfModules.unit (R.over (X i)))

/-- A locally trivial sheaf of modules is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial (M : SheafOfModules.{u} R)
    [h : IsLocallyTrivial M] : IsFiniteLocallyFreeOfRank M 1 := by
  obtain ⟨I, X, hX, e⟩ := h.exists_trivializing_cover
  have key i := freeUniqueIso PUnit.{u + 1} ≪≫ (e i).some.symm
  exact ⟨⟨I, X, hX, fun i ↦ ⟨PUnit.{u + 1}, (M.over (X i)).freeHomEquiv (key i).hom,
      by rw [Equiv.symm_apply_apply]; infer_instance⟩⟩,
    ⟨fun i ↦ by simpa [SheafOfModules.GeneratingSections.π] using (key i).isIso_hom⟩,
    fun i ↦ ⟨Equiv.ofUnique _ _⟩⟩

/-- A finite locally free sheaf of modules of rank one is locally trivial: over each member of
the covering, the free module on the one-element basis is the structure sheaf. -/
theorem isLocallyTrivial_of_isFiniteLocallyFreeOfRank_one (M : SheafOfModules.{u} R)
    [h : IsFiniteLocallyFreeOfRank M 1] : IsLocallyTrivial M := by
  obtain ⟨q, hq, hr⟩ := h.exists_isFiniteLocallyFreeOfRankData
  refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
  have := (hr i).some.unique
  exact ⟨(asIso (q.generators i).π).symm ≪≫ freeUniqueIso _⟩

/-- The structure sheaf, viewed as a module over itself, is locally trivial: the identity
covering of the terminal object trivializes it. -/
instance isLocallyTrivial_unit : IsLocallyTrivial (SheafOfModules.unit R) :=
  ⟨C, id, fun _ ↦ GrothendieckTopology.covering_of_eq_top J (by simp), fun _ ↦ ⟨Iso.refl _⟩⟩

/-- The structure sheaf, viewed as a module over itself, is finite locally free of rank one. -/
instance isFiniteLocallyFreeOfRank_one_unit :
    IsFiniteLocallyFreeOfRank (SheafOfModules.unit R) 1 :=
  isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial _

/-- A sheaf of modules is locally trivial if and only if it is finite locally free of rank one. -/
theorem isLocallyTrivial_iff_isFiniteLocallyFreeOfRank_one (M : SheafOfModules.{u} R) :
    IsLocallyTrivial M ↔ IsFiniteLocallyFreeOfRank M 1 :=
  ⟨fun _ ↦ isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial M,
    fun _ ↦ isLocallyTrivial_of_isFiniteLocallyFreeOfRank_one M⟩

end Sheaf

end DCAG.SheafOfModules.Invertible

end
