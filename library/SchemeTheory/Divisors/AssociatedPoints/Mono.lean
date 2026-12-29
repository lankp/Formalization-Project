/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Mono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.Tags.StacksAttribute

/-!
# Detecting a monomorphism at the weakly associated points

A map of quasi-coherent modules on a scheme is a monomorphism as soon as its map on stalks is
injective at every weakly associated point of its source.

## Main results

* `AlgebraicGeometry.stalk_map_injective_of_mono`: a monomorphism of sheaves of modules is
  injective on stalks.
* `AlgebraicGeometry.weaklyAssociatedPoints_subset_of_mono`: a monomorphism of sheaves of
  modules induces an inclusion of weakly associated points.

## Implementation notes

Injectivity of the sheaf morphism is the categorical predicate `CategoryTheory.Mono`, and the
stalk map is the map of additive commutative groups induced by the underlying map of presheaves
of modules. The criterion is proved by showing that the kernel, which is again quasi-coherent,
has no weakly associated point, hence is zero by Stacks tag 05AP.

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
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val)).hom) := by
  let g := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val
  have hg : Mono g := @OXModule.mono_val_of_mono _ F G f ‹Mono f›
  have hcomp : ∀ V : X.Opens, Function.Injective (g.app (op V)) := fun V =>
    AddCommGrpCat.mono_iff_injective _ |>.mp ((NatTrans.mono_iff_mono_app g).mp hg (op V))
  exact TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective hcomp x

/-- A monomorphism of sheaves of modules carries weakly associated points to weakly associated
points. -/
lemma weaklyAssociatedPoints_subset_of_mono {X : Scheme.{u}} {F G : X.Modules} (i : F ⟶ G)
    [Mono i] :
    DCAG.Divisors.weaklyAssociatedPoints F ⊆ DCAG.Divisors.weaklyAssociatedPoints G := by
  intro x hx
  rw [DCAG.Divisors.mem_weaklyAssociatedPoints_iff] at hx ⊢
  change IsWeaklyAssociatedPrime _ (OXModule.stalk F x) _ at hx
  change IsWeaklyAssociatedPrime _ (OXModule.stalk G x) _
  exact Module.weaklyAssociatedPrimes_subset_of_injective
    (f := OXModule.stalkLinearMap F G i x) (stalk_map_injective_of_mono i x) hx

end AlgebraicGeometry
