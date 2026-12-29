/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/ModelBiduality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.BidualityTransfer
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.Homothety
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.BidualitySameUniverse

/-!
# Canonical biduality for the model-level derived tensor–Hom adjunction

Let `A` be a Noetherian ring and `ω` a dualizing complex for `A` ([stacks 0A7B]). For the
model-level adjunction `DCAG.DerivedHom.derivedHomAdjunction` over `A` itself — the one the
comparison of [Stacks, Tag 0A6H] (3)(a) is stated against — the canonical biduality morphism
`K ⟶ RHom_A(RHom_A(K, ω), ω)` is an isomorphism for every `K` with finite cohomology. This is the
biduality of [stacks 0A7C], read at that adjunction: the biduality criterion
`Dualizing.isIso_bidualityMor` applies to it directly, its homothety hypothesis being
`Dualizing.isIso_derivedHomothety_of_isDualizingComplex` and its evaluation hypothesis
`DCAG.DerivedHom.isIso_internalCurryMor_of_truncLE_pseudoCoherent`.

Consequently `RHom_A(-, ω)` is bijective on morphisms into an object with finite cohomology:
`g ↦ RHom_A(g, ω)`, `Hom(X, K) ⟶ Hom(RHom_A(K, ω), RHom_A(X, ω))`, is a bijection for every `X`.

## Main results

* `Dualizing.isIso_bidualityMor_of_isDualizingComplex` (in `BidualitySameUniverse`): canonical
  biduality at the model-level adjunction.
* `Dualizing.bijective_derivedHom_map_of_finiteCohomology`: the bijection on morphisms.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace Dualizing

open DCAG.DerivedHom

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- **`RHom_A(-, ω)` is bijective on morphisms into an object with finite cohomology.** For `ω` a
dualizing complex and `K` with finite cohomology, `g ↦ RHom_A(g, ω)` is a bijection
`Hom(X, K) ≃ Hom(RHom_A(K, ω), RHom_A(X, ω))` for every `X`: postcomposition with the invertible
biduality morphism of `K` is this map, up to the bijection exchanging the two variables. -/
theorem bijective_derivedHom_map_of_finiteCohomology (ω K X : DerivedCategory (ModuleCat.{u} A))
    (hω : IsDualizingComplex ω)
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) :
    Function.Bijective (fun g : X ⟶ K =>
      (derivedHomAdjunction (R := A)).hom.map
        (show (Opposite.op K, ω) ⟶ (Opposite.op X, ω) from (g.op, 𝟙 ω))) := by
  let d := (derivedHomAdjunction (R := A)).toDerivedHomAdjunction
  have hβ := isIso_bidualityMor_of_isDualizingComplex ω K hω hK
  let T : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) ⥤
      DerivedCategory (ModuleCat.{u} A) := Functor.curry.obj d.tensor
  have hbij : ∀ (L M W : DerivedCategory (ModuleCat.{u} A)),
      Function.Bijective (fun g : W ⟶ d.hom.obj (Opposite.op L, M) =>
        (T.map g).app L ≫ d.evaluation L M) := fun L M W => by
    convert (d.homEquiv W L M).bijective using 1
    funext g
    change d.tensor.map (g, 𝟙 L) ≫ d.evaluation L M = d.homEquiv W L M g
    rw [DerivedHomAdjunction.evaluation, ← d.homEquiv_naturality_left, Category.comp_id]
  have hspec : (T.map (bidualityMor d ω K)).app (d.hom.obj (Opposite.op K, ω)) ≫
      d.evaluation (d.hom.obj (Opposite.op K, ω)) ω =
        (d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom ≫ d.evaluation K ω := by
    change d.tensor.map (show (K, d.hom.obj (Opposite.op K, ω)) ⟶
        (d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, ω)), ω),
          d.hom.obj (Opposite.op K, ω)) from (bidualityMor d ω K, 𝟙 _)) ≫ _ = _
    rw [DerivedHomAdjunction.evaluation, ← d.homEquiv_naturality_left, Category.comp_id,
      bidualityMor, AddEquiv.apply_symm_apply]
  refine (CategoryTheory.BidualityTransfer.bijective_comp_iff_bijective T
    d.tensorSwap
    (fun {Y Y'} f B => by
      change d.tensor.map (show (Y, B) ⟶ (Y', B) from (f, 𝟙 B)) ≫ _ =
        _ ≫ d.tensor.map (show (B, Y) ⟶ (B, Y') from (𝟙 B, f))
      exact d.tensorSwap_naturality f (𝟙 B))
    (d.evaluation K ω) (d.evaluation X ω) (hbij X ω)
    (d.evaluation (d.hom.obj (Opposite.op K, ω)) ω) (hbij _ ω)
    (bidualityMor d ω K) hspec
    (fun g => d.hom.map (show (Opposite.op K, ω) ⟶ (Opposite.op X, ω) from (g.op, 𝟙 ω)))
    (fun g => d.evaluation_naturality_left g)).1 ?_
  exact ⟨fun _ _ => (cancel_mono _).1,
    fun y => ⟨y ≫ inv (bidualityMor d ω K), by simp⟩⟩

end Dualizing
