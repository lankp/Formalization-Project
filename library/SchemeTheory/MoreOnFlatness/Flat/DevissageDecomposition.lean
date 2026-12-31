/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.DevissageTail
public import SchemeTheory.MoreOnFlatness.Flat.DevissageFlatTfae
public import SchemeTheory.MoreOnMorphisms.ReducedFibreFromSmoothLocus
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres

/-!
# The decomposition given by a complete dévissage

Let $S$ be an algebra of finite type over a local ring $R$ and let $N$ be a finite $S$-module with a
complete dévissage at a prime of $S$ over the closed point, with maps
$α_i : B_i^{\oplus r_i} → M_i$. The algebras $B_i$ are projective over $R$. If the maps $α_i$ are
injective, then $N$ is of finite presentation over $S$ and isomorphic to
$\bigoplus_i B_i^{\oplus r_i}$ over $R$.

## Main results

* `Module.CompleteDevissage.projective_lowerAlgebra`: the algebras $B_i$ are projective
* `Module.CompleteDevissage.injective_alpha`, `Module.NonemptyCompleteDevissageAt.injective_alpha`:
  the maps $α_i$ are injective if the modules $M_i$ are flat over $R$ at primes over the closed
  point
* `Module.CompleteDevissageAt.nonempty_linearEquiv_directSum`,
  `Module.CompleteDevissageAt.finitePresentation`, `Module.CompleteDevissageAt.free`: the
  decomposition, finite presentation and freeness over $R$

## References

* [Stacks Project, Tag 05I4](https://stacks.math.columbia.edu/tag/05I4)
* [Stacks Project, Tag 05I3](https://stacks.math.columbia.edu/tag/05I3)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open scoped DirectSum

universe u v w

namespace Module

namespace CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {r : Ideal R} [r.IsPrime]

/-- The module `M i` of a complete dévissage is finite over the algebra `B i`. -/
theorem finite_lowerAlgebra_stageModule (D : CompleteDevissage R S N r)
    (i : Fin (D.stepCount + 1)) :
    letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
    Module.Finite (D.B i) (D.M i) := by
  let : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
  let : Algebra (D.B i) (D.A i) := (D.toLeft i).toRingHom.toAlgebra
  have : IsScalarTower (D.B i) (D.A i) (D.M i) := ⟨fun b a m ↦ mul_smul (D.toLeft i b) a m⟩
  have : Module.Finite (D.B i) (D.A i) := RingHom.finite_algebraMap.mp (D.left_finite i)
  exact Module.Finite.trans (D.A i) (D.M i)

/-- The algebras `B i` of a complete dévissage are projective over the base. -/
theorem projective_lowerAlgebra
    (D : CompleteDevissage R S N r) (i : Fin (D.stepCount + 1)) :
    Module.Projective R (D.B i) := by
  have hsmooth : Smooth (Spec.map (ofHom (algebraMap R (D.B i)))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 inferInstance)
  have : GeometricallyReduced (Spec.map (ofHom (algebraMap R (D.B i)))) :=
    geometricallyReduced_of_smooth _
  have : GeometricallyIntegral (Spec.map (ofHom (algebraMap R (D.B i)))) :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  exact Algebra.projective_of_flat_of_geometricallyIntegral_of_isConstructible
    (fun R₀ S₀ _ _ _ _ _ _ =>
      Algebra.isConstructible_geometricallyIntegralFibreLocus_of_finiteType R₀ S₀)

/-- Let `R` be local and let a complete dévissage over the maximal ideal be given. If the algebras
`B i` are projective over `R` and the modules `M i` are flat over `R` at primes `p i` of `B i` over
the maximal ideal, then the maps `alpha i` are injective. -/
theorem injective_alpha [IsLocalRing R]
    (D : CompleteDevissage R S N r) (hr : r = IsLocalRing.maximalIdeal R)
    (hproj : ∀ i, Module.Projective R (D.B i))
    (p : ∀ i, Ideal (D.B i)) (hp : ∀ i, (p i).IsPrime)
    (hp_under : ∀ i, (p i).comap (algebraMap R (D.B i)) = IsLocalRing.maximalIdeal R)
    (hflat : ∀ i,
      letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
      letI : Module R (D.M i) := Module.compHom (D.M i) (algebraMap R (D.A i))
      letI : IsScalarTower R (D.B i) (D.M i) :=
        Module.isScalarTower_compHom R (D.B i) (D.A i) (D.M i) (D.toLeft i)
      Module.Flat R (LocalizedModule (p i).primeCompl (D.M i)))
    (i : Fin (D.stepCount + 1)) :
    letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
    Function.Injective (D.alpha i) := by
  subst hr
  let : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
  let : Module R (D.M i) := Module.compHom (D.M i) (algebraMap R (D.A i))
  have : IsScalarTower R (D.B i) (D.M i) :=
    Module.isScalarTower_compHom R (D.B i) (D.A i) (D.M i) (D.toLeft i)
  have : Module.Finite (D.B i) (D.M i) := D.finite_lowerAlgebra_stageModule i
  have := hproj i
  have := hp i
  have : (Algebra.closedFiberIdeal R (D.B i)).IsPrime := D.map_isPrime i
  exact Module.injective_of_flat_localizedModule_of_projective_finsupp R (D.B i) (p i)
    (hp_under i) (D.M i) (D.multiplicity i) (D.alpha i) (D.fiber_bijective i) (hflat i)

end CompleteDevissage

namespace NonemptyCompleteDevissageAt

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {q : Ideal S} [q.IsPrime]

/-- Let `R` be local and let a nonempty complete dévissage at a prime `q` of `S` over the maximal
ideal be given. If the algebras `B i` are projective over `R` and the modules `M i` are flat over
`R` at the primes of the dévissage, then the maps `alpha i` are injective. -/
theorem injective_alpha [IsLocalRing R] (E : NonemptyCompleteDevissageAt R S N q)
    (hq : q.under R = IsLocalRing.maximalIdeal R)
    (hproj : ∀ i, Module.Projective R (E.toCompleteDevissage.B i))
    (hflat : ∀ i,
      letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
        Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
      letI : Module R (E.toCompleteDevissage.M i) :=
        Module.compHom (E.toCompleteDevissage.M i)
          (algebraMap R (E.toCompleteDevissage.A i))
      letI : IsScalarTower R (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
        Module.isScalarTower_compHom R (E.toCompleteDevissage.B i)
          (E.toCompleteDevissage.A i) (E.toCompleteDevissage.M i)
          (E.toCompleteDevissage.toLeft i)
      Module.Flat R
        (LocalizedModule (E.lowerPrime i).primeCompl (E.toCompleteDevissage.M i)))
    (i : Fin (E.toCompleteDevissage.stepCount + 1)) :
    letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
      Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
    Function.Injective (E.toCompleteDevissage.alpha i) :=
  CompleteDevissage.injective_alpha E.toCompleteDevissage hq hproj E.lowerPrime
    E.lowerPrime_isPrime (fun j => ((E.lowerPrime_liesOver j).over).symm.trans hq) hflat i

end NonemptyCompleteDevissageAt

namespace CompleteDevissageAt

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {q : Ideal S} [q.IsPrime]

/-- Let a complete dévissage of `N` at a prime be given. If the maps `alpha i` are injective and the
algebras `B i` are projective over `R`, then `N` is isomorphic over `R` to the direct sum of the
modules `(B i)^(r i)`. -/
theorem nonempty_linearEquiv_directSum [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissageAt R S N q)
    (hinj : ∀ E : NonemptyCompleteDevissageAt R S N q, D = .nonempty E → ∀ i,
      letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
        Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
      Function.Injective (E.toCompleteDevissage.alpha i))
    (hproj : ∀ i, Module.Projective R (D.lowerAlgebra i)) :
    Nonempty (N ≃ₗ[R] ⨁ i : Fin D.length, (Fin (D.multiplicity i) →₀ D.lowerAlgebra i)) := by
  cases D with
  | empty hN =>
    have := hN
    let : IsEmpty (Fin (CompleteDevissageAt.empty (R := R) (S := S) (N := N) (q := q) hN).length) :=
      show IsEmpty (Fin 0) from inferInstance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | nonempty E =>
    exact CompleteDevissage.nonempty_linearEquiv_directSum E.toCompleteDevissage
      (hinj E rfl) hproj

/-- Let `S` be of finite presentation over `R` and let a complete dévissage of `N` at a prime be
given. If the maps `alpha i` are injective, then `N` is of finite presentation over `S`. -/
theorem finitePresentation [Algebra.FinitePresentation R S]
    (D : CompleteDevissageAt R S N q)
    (hinj : ∀ E : NonemptyCompleteDevissageAt R S N q, D = .nonempty E → ∀ i,
      letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
        Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
      Function.Injective (E.toCompleteDevissage.alpha i)) :
    Module.FinitePresentation S N := by
  cases D with
  | empty hN =>
    have := hN
    exact (LinearEquiv.finitePresentation_iff
      (LinearEquiv.ofSubsingleton (Fin 0 → S) N)).mp inferInstance
  | nonempty E =>
    exact CompleteDevissage.finitePresentation_of_injective_alpha E.toCompleteDevissage
      (hinj E rfl)

/-- Let `R` be local and let a complete dévissage of `N` at a prime be given. If the maps `alpha i`
are injective and the algebras `B i` are projective over `R`, then `N` is free over `R`. -/
theorem free [IsLocalRing R] [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissageAt R S N q)
    (hinj : ∀ E : NonemptyCompleteDevissageAt R S N q, D = .nonempty E → ∀ i,
      letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
        Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
      Function.Injective (E.toCompleteDevissage.alpha i))
    (hproj : ∀ i, Module.Projective R (D.lowerAlgebra i)) :
    Module.Free R N := by
  obtain ⟨e⟩ := nonempty_linearEquiv_directSum D hinj hproj
  let : ∀ i, Module.Projective R (D.lowerAlgebra i) := hproj
  let : ∀ i, Module.Free R (D.lowerAlgebra i) := fun _ =>
    Module.free_of_projective_of_isLocalRing
  exact Module.Free.of_equiv e.symm

end CompleteDevissageAt

end Module

end
