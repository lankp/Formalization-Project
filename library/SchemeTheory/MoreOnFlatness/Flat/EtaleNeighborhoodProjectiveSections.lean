/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/EtaleNeighborhoodProjectiveSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjectiveLocalize
public import SchemeTheory.MoreOnFlatness.Flat.DevissageDecomposition
public import SchemeTheory.MoreOnFlatness.Flat.DevissageProjectiveStages
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian

/-!
# Projectivity from a complete dévissage

Let $N$ be a finite module over an $R$-algebra $S$ of finite type with a complete dévissage over a
prime of $R$. If the maps $α_i$ of the dévissage are injective, then $N$ is projective over $R$.

## Main results

* `Module.CompleteDevissage.projective_of_injective_alpha`

## References

* [Stacks Project, Tag 05IB](https://stacks.math.columbia.edu/tag/05IB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open scoped DirectSum

universe u v w

namespace Module.CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N] {r : Ideal R}
  [r.IsPrime] [Module R N] [IsScalarTower R S N]

/-- A module with a complete dévissage with injective maps `alpha i` is projective over the base. -/
theorem projective_of_injective_alpha (D : CompleteDevissage R S N r)
    (hinj : ∀ i, letI : Module (D.B i) (D.M i) :=
        Module.compHom (D.M i) (D.toLeft i).toRingHom
      Function.Injective (D.alpha i)) :
    Module.Projective R N := by
  obtain ⟨e⟩ := D.nonempty_linearEquiv_directSum hinj
    (fun i => D.projective_lowerAlgebra i)
  have : ∀ i, Module.Projective R (Fin (D.multiplicity i) →₀ D.B i) := fun i =>
    have := D.projective_lowerAlgebra i
    .of_equiv' (DirectSum.linearEquivFunOnFintype R (Fin (D.multiplicity i)) (fun _ => D.B i) ≪≫ₗ
      (Finsupp.linearEquivFunOnFinite R (D.B i) (Fin (D.multiplicity i))).symm)
  exact Module.Projective.of_equiv' e.symm

end Module.CompleteDevissage

end
