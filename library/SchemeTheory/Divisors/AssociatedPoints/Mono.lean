/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Mono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated

/-!
# Monomorphisms and weakly associated points

## Main results

* `AlgebraicGeometry.stalk_map_injective_of_mono`: a monomorphism of sheaves of modules is
  injective on stalks.
* `AlgebraicGeometry.weaklyAssociatedPoints_subset_of_mono`: `WeakAss(F) ⊆ WeakAss(G)` for a
  monomorphism `F ⟶ G`.

## References

* [Stacks Project, Tag 0AVP](https://stacks.math.columbia.edu/tag/0AVP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- A monomorphism of sheaves of modules on a scheme is injective on every stalk. -/
lemma stalk_map_injective_of_mono {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G) [Mono f]
    (x : X) :
    Function.Injective (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val)).hom) :=
  (SheafOfModules.mono_iff_injective_stalkMap f).1 ‹_› x

/-- A monomorphism of sheaves of modules carries weakly associated points to weakly associated
points. -/
lemma weaklyAssociatedPoints_subset_of_mono {X : Scheme.{u}} {F G : X.Modules} (i : F ⟶ G)
    [Mono i] :
    DCAG.Divisors.weaklyAssociatedPoints F ⊆ DCAG.Divisors.weaklyAssociatedPoints G := by
  intro x hx
  rw [DCAG.Divisors.mem_weaklyAssociatedPoints_iff] at hx ⊢
  let g : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x →ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x :=
    DCAG.Modules.stalkLinearMap (O := X.presheaf) i.val
  exact Module.weaklyAssociatedPrimes_subset_of_injective (f := g) (stalk_map_injective_of_mono i x)
    hx

end AlgebraicGeometry
