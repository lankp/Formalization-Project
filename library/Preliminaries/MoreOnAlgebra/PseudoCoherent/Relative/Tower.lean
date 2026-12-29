/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.DerivedCategories.Tor.DerivedTensorBoundedAbove
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Locality
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctorLargeUniverse
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Relative pseudo-coherence after derived extension of scalars along a tower

Let `R → A → B` be finite-type maps of commutative rings and suppose `B`, as a `B`-module, is
pseudo-coherent relative to `A`. Then derived extension of scalars from `A` to `B` carries
relative `m`-pseudo-coherence over `R` to relative `m`-pseudo-coherence over `R`, and likewise
for relative pseudo-coherence: the base is unchanged, only the ring over which the complex
lives moves up the tower.

## Main definitions

* `PseudoCoherence.derivedExtensionScalars`: derived extension of scalars along `A → B`, at the
  common universe of the rings and their modules.

## References

* [The Stacks Project, Lemma 15.82.8 (067B)](https://stacks.math.columbia.edu/tag/067B)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
open CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence
open DCAG.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Derived extension of scalars for rings and modules in one universe. -/
public noncomputable def derivedExtensionScalars {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (_hB : IsModuleRelativelyPseudoCoherent (R := A) (A := B) B) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  (derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor

end PseudoCoherence
