/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/ModelBiduality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.BidualitySameUniverse
public import Preliminaries.Categories.Monoidal.BidualityTransfer

/-!
# Derived Hom into a dualizing complex on morphisms

Let `ω` be a dualizing complex over a Noetherian ring `A` and `K` an object of `D(A)` with finite
cohomology. Then `Hom(X, K) ⟶ Hom(RHom(K, ω), RHom(X, ω))` is bijective for every `X`.

## Main results

* `Dualizing.bijective_derivedHom_map_of_finiteCohomology`: the map is bijective.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace Dualizing

open DCAG.DerivedHom

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]

/-- A morphism `W ⟶ RHom(L, M)` corresponds to its composite with evaluation. -/
private theorem bijective_map_comp_evaluation (d : DerivedHomAdjunction A)
    (L M W : DerivedCategory (ModuleCat.{u} A)) :
    Function.Bijective (fun g : W ⟶ d.hom.obj (Opposite.op L, M) ↦
      ((Functor.curry.obj d.tensor).map g).app L ≫ d.evaluation L M) := by
  convert (d.homEquiv W L M).bijective using 1
  funext g
  change d.tensor.map (g, 𝟙 L) ≫ d.evaluation L M = d.homEquiv W L M g
  rw [DerivedHomAdjunction.evaluation, ← d.homEquiv_naturality_left, Category.comp_id]

/-- The morphism `K ⟶ RHom(RHom(K, ω), ω)` corresponds to evaluation. -/
private theorem bidualityMor_comp_evaluation (d : DerivedHomAdjunction A)
    (ω K : DerivedCategory (ModuleCat.{u} A)) :
    ((Functor.curry.obj d.tensor).map (bidualityMor d ω K)).app (d.hom.obj (Opposite.op K, ω)) ≫
      d.evaluation (d.hom.obj (Opposite.op K, ω)) ω =
        (d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom ≫ d.evaluation K ω := by
  change d.tensor.map (show (K, d.hom.obj (Opposite.op K, ω)) ⟶
      (d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, ω)), ω),
        d.hom.obj (Opposite.op K, ω)) from (bidualityMor d ω K, 𝟙 _)) ≫ _ = _
  rw [DerivedHomAdjunction.evaluation, ← d.homEquiv_naturality_left, Category.comp_id,
    bidualityMor, AddEquiv.apply_symm_apply]

/-- Let `ω` be a dualizing complex and `K` an object with finite cohomology. Then
`Hom(X, K) ⟶ Hom(RHom(K, ω), RHom(X, ω))` is bijective. -/
theorem bijective_derivedHom_map_of_finiteCohomology [IsNoetherianRing A]
    (ω K X : DerivedCategory (ModuleCat.{u} A))
    (hω : IsDualizingComplex ω)
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) :
    Function.Bijective (fun g : X ⟶ K ↦
      (derivedHomAdjunction (R := A)).hom.map
        (show (Opposite.op K, ω) ⟶ (Opposite.op X, ω) from (g.op, 𝟙 ω))) := by
  let d := (derivedHomAdjunction (R := A)).toDerivedHomAdjunction
  have hβ := isIso_bidualityMor_of_isDualizingComplex ω K hω hK
  refine (CategoryTheory.BidualityTransfer.bijective_comp_iff_bijective
    (Functor.curry.obj d.tensor)
    d.tensorSwap
    (fun {Y Y'} f B ↦ by
      change d.tensor.map (show (Y, B) ⟶ (Y', B) from (f, 𝟙 B)) ≫ _ =
        _ ≫ d.tensor.map (show (B, Y) ⟶ (B, Y') from (𝟙 B, f))
      exact d.tensorSwap_naturality f (𝟙 B))
    (d.evaluation K ω) (d.evaluation X ω) (bijective_map_comp_evaluation d X ω)
    (d.evaluation (d.hom.obj (Opposite.op K, ω)) ω)
    (bijective_map_comp_evaluation d _ ω)
    (bidualityMor d ω K)
    (bidualityMor_comp_evaluation d ω K)
    (fun g ↦ d.hom.map (show (Opposite.op K, ω) ⟶ (Opposite.op X, ω) from (g.op, 𝟙 ω)))
    (fun g ↦ d.evaluation_naturality_left g)).1 ?_
  exact ⟨fun _ _ ↦ (cancel_mono _).1,
    fun y ↦ ⟨y ≫ inv (bidualityMor d ω K), by simp⟩⟩

end Dualizing
