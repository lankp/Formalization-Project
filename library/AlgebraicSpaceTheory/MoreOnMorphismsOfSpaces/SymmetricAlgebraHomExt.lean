/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdicFiniteAlgebraization/SymmetricAlgebraEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SymmetricAlgebraSheafLiftSurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraFullness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections

/-!
# Morphisms out of a symmetric algebra

## Main results

* `SymAlgSheaf.hom_ext_of_gen`: for a quasi-coherent module `G`, a morphism of algebras out of `Sym
  G` is determined by its values on `G`.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {W : AlgebraicSpaces B S hS}
  {G : SheafOfModules.{u} (structureRingSheaf B S hS W)}

/-- Let `G` be a quasi-coherent module.  Two morphisms of algebras out of `Sym G` that agree on `G`
are equal. -/
theorem SymAlgSheaf.hom_ext_of_gen (hG : G.IsQuasicoherentOnSite)
    {𝒜 : AlgebraSheaf.{u, u} B S hS W.1 W.2} {ψ χ : symmetricAlgebraSheaf B S hS W G ⟶ 𝒜}
    (h : ∀ (V : (SmallEtale B S hS W.1)ᵒᵖ) (m : G.val.obj V),
      (ψ.right.hom.app V).hom ((symmetricAlgebra B S hS W G).ungradedIncl 1
          ((symmetricAlgebraGen B S hS W G).val.app V m)) =
        (χ.right.hom.app V).hom ((symmetricAlgebra B S hS W G).ungradedIncl 1
          ((symmetricAlgebraGen B S hS W G).val.app V m))) :
    ψ = χ := by
  refine AlgebraSheaf.Hom.ext (sheafHom_eq_of_affineChart B S hS fun V hV ↦ ?_)
  let e := symmetricAlgebraSheafSectionsRingEquiv B S hS W G hG V hV
  let f₁ := (ψ.right.hom.app (op V)).hom.comp e.toRingHom
  let f₂ := (χ.right.hom.app (op V)).hom.comp e.toRingHom
  have hf : f₁ = f₂ := by
    refine RingHom.ext fun y ↦ ?_
    induction y using SymmetricAlgebra.induction with
    | algebraMap r =>
      change (ψ.right.hom.app (op V)).hom (e _) = (χ.right.hom.app (op V)).hom (e _)
      rw [symmetricAlgebraSheafSectionsRingEquiv_algebraMap]
      exact (ψ.comm (op V) r).trans (χ.comm (op V) r).symm
    | ι m =>
      change (ψ.right.hom.app (op V)).hom (e _) = (χ.right.hom.app (op V)).hom (e _)
      rw [symmetricAlgebraSheafSectionsRingEquiv_ι]
      exact h (op V) m
    | mul a b ha hb => rw [map_mul f₁, map_mul f₂, ha, hb]
    | add a b ha hb => rw [map_add f₁, map_add f₂, ha, hb]
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  exact RingHom.congr_fun hf y

end AlgebraicGeometry.Space
