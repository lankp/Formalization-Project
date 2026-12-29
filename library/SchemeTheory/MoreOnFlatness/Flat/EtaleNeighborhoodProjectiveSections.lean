/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/EtaleNeighborhoodProjectiveSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.DevissageTail
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjectiveLocalize
public import Preliminaries.CommutativeAlgebra.Module.Kaplansky
public import SchemeTheory.MoreOnFlatness.Flat.DevissageProjectiveStages

/-!
# Projectivity and freeness from a complete dévissage

Let `N` be a finite module over a finite type `R`-algebra `S`, with a complete dévissage
`Module.CompleteDevissage` of `N/S/R` over a prime of `R`. If the maps `alpha i` of the dévissage
are injective, then `N` is a direct sum of finite free modules over the stage algebras, hence
projective over `R`. Over a local ring `R`, with `N` flat over `R` and the dévissage over the
maximal ideal, the maps `alpha i` are injective, and `N` is moreover free over `R`.

## Main results

* `Module.CompleteDevissage.projective_of_injective_alpha` and
  `Module.CompleteDevissage.free_of_injective_alpha_of_isLocalRing`: a module with a complete
  dévissage whose maps `alpha i` are injective is projective, and free over a local base.

## References

* [Stacks Project, Tag 05IB](https://stacks.math.columbia.edu/tag/05IB)
* [Stacks Project, Tag 05IA](https://stacks.math.columbia.edu/tag/05IA)
* [Stacks Project, Tag 05ID](https://stacks.math.columbia.edu/tag/05ID)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
* [Stacks Project, Tag 058P](https://stacks.math.columbia.edu/tag/058P)
* [Stacks Project, Tag 0593](https://stacks.math.columbia.edu/tag/0593)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open scoped DirectSum

universe u v w

namespace Module.CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N] {r : Ideal R}
  [r.IsPrime] [Module R N] [IsScalarTower R S N]

/-- **Projectivity from a complete dévissage with injective maps.** A module with a complete
dévissage whose maps `alpha i` are injective is projective over the base. The injectivity of the
maps `alpha i` is taken as a hypothesis. -/
public theorem projective_of_injective_alpha (D : CompleteDevissage R S N r)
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
