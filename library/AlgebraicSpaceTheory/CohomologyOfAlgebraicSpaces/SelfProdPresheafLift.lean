/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/SelfProdPresheafLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdOverBase

/-!
# Morphisms to a power in the site of étale algebraic spaces over `X`

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.exists_lift_underlying_selfProd`: morphisms to `U` that agree
  over `X` give a morphism to the power of `U`, also from an `F` that is not étale over `X`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space.SpacesEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- Let `F ⟶ X` be a morphism of presheaves. Morphisms `v 0, …, v n` from `F` to `U` over `X` are
the components of a morphism from `F` to the power `Uⁿ⁺¹` over `X`. -/
theorem exists_lift_underlying_selfProd (U : SpacesEtale B S hS X)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (ξ : F ⟶ X.obj) :
    ∀ (n : ℕ) (v : Fin (n + 1) → (F ⟶ (underlying B S hS X U).obj)),
      (∀ k, v k ≫ U.obj.hom.hom = ξ) →
      ∃ f : F ⟶ (underlying B S hS X (selfProd B S hS X U (n + 1))).obj,
        (∀ k, f ≫ ((toSpaces B S hS X).map (Pi.π (fun _ : Fin (n + 1) ↦ U) k)).hom = v k) ∧
          f ≫ (selfProd B S hS X U (n + 1)).obj.hom.hom = ξ
  | 0, v, hv => by
      refine ⟨v 0 ≫ ((toSpaces B S hS X).map
        (productUniqueIso (fun _ : Fin 1 ↦ U)).inv).hom, fun k ↦ ?_, ?_⟩
      · rw [Category.assoc, ← hom_toSpaces_map_comp]
        simp only [productUniqueIso_inv_π]
        simp only [eqToHom_refl]
        exact congrArg v (Fin.fin_one_eq_zero k).symm
      · rw [Category.assoc, hom_toSpaces_map_comp_structure, hv 0]
  | n + 1, v, hv => by
      obtain ⟨g, hg, hgx⟩ :=
        exists_lift_underlying_selfProd U ξ n (fun k ↦ v k.succ) fun k ↦ hv k.succ
      refine ⟨(isPullback_selfProdSucc B S hS X U (n + 1)).lift (v 0) g
        (by rw [hv 0, hgx]), fun k ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun k ↦ ?_) k
        · exact (isPullback_selfProdSucc B S hS X U (n + 1)).lift_fst _ _ _
        · rw [← selfProdTail_comp_π B S hS X U (n + 1) k, hom_toSpaces_map_comp,
            ← Category.assoc, (isPullback_selfProdSucc B S hS X U (n + 1)).lift_snd]
          exact hg k
      · rw [← hom_toSpaces_map_comp_structure B S hS X (Pi.π (fun _ : Fin (n + 2) ↦ U) 0),
          ← Category.assoc, (isPullback_selfProdSucc B S hS X U (n + 1)).lift_fst]
        exact hv 0

end AlgebraicGeometry.Space.SpacesEtale

end
