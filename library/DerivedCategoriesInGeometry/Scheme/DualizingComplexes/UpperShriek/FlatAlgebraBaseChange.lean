/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatAlgebraBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Flat algebras: Tor independence and perfectness

A flat `R`-algebra is Tor independent over `R` of every `R`-algebra.  If `R` is Noetherian and `A` a
flat `R`-algebra of finite type, then `A` is a perfect module over the polynomial algebra of each
polynomial presentation.  Both are used for the base change of the upper shriek along a flat algebra
([Stacks, Tag 0BZS]).

## Main results

* `RingTheory.TorIndependence.torIndependent_of_flat_left`: Tor independence.
* `Dualizing.PolynomialPresentation.isPerfectModule_of_flat`: perfectness.

## References

* [Stacks Project, Tag 0BZS](https://stacks.math.columbia.edu/tag/0BZS)
* [Stacks Project, Tag 068Y](https://stacks.math.columbia.edu/tag/068Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace RingTheory.TorIndependence

/-- **A flat `R`-algebra is Tor independent over `R` of every `R`-algebra.** See also
[SGA 6, VIII, 1.4] and [SGA 7, VIII, 1.2]. -/
theorem torIndependent_of_flat_left {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Module.Flat R A] :
    TorIndependent R A S := by
  rw [torIndependent_iff_isZero_tor]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
  exact isZero_Tor_succ_of_flat (ModuleCat.of R A) (ModuleCat.of R S) k

end RingTheory.TorIndependence

namespace Dualizing

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']

/-- **A flat algebra of finite type over a Noetherian ring is a perfect module over the polynomial
algebra of a presentation.** See also [Stacks, Tag 068Y]. -/
theorem PolynomialPresentation.isPerfectModule_of_flat [IsNoetherianRing R]
    (p : PolynomialPresentation (algebraMap R A)) (hflat : (algebraMap R A).Flat) :
    letI : Module p.Poly A := Module.compHom A p.toRingHom
    DCAG.Perfect.IsPerfectModule (R := p.Poly) A := by
  let : Module.Flat R A := RingHom.flat_algebraMap_iff.mp hflat
  let : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp p.finiteType
  let : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := Algebra.Perfect.of_flat_of_finitePresentation R A
  let : Module p.Poly A := Module.compHom A p.toRingHom
  exact (DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution A).mpr
    (Algebra.Perfect.exists_finite_projective_resolution
      p.toAlgHom p.surjective)

end Dualizing

end
