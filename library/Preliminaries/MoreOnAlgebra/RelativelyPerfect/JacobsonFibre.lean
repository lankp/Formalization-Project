/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/JacobsonFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.FiniteFree
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Termwise
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.Absolute
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso

/-!
# Tor amplitude at a generization from the derived fibre at a specialization

Let `A` be flat and of finite presentation over `R`, presented by `d` variables, let `q ⊆ q₀` be
primes of `A` and let `M` be a complex of `A`-modules which is pseudo-coherent. Write `p₀` for the
prime of `R` below `q₀`. Suppose that the derived base change of `M_{q₀}`, read over `R_{p₀}`,
along a ring map `h : R_{p₀} → R₀` has Tor amplitude in `[a, b]` over `R₀`, where `R₀` carries a
module `N` which, read over `R_{p₀}`, is the residue field `κ(p₀)`. Then `M_q` has Tor amplitude in
`[a - d, b]` over `R_{q ∩ R}`.

The hypothesis gives the vanishing of the cohomology of `M_{q₀} ⊗ᴸ_{R_{p₀}} κ(p₀)` outside
`[a, b]` by the projection formula, so Stacks 0DJH bounds the Tor amplitude of `M_{q₀}` over `R`
by `[a - d, b]`; the bound passes to the localisation `M_q` of `M_{q₀}`, which is a flat base
change, and then from `R` to `R_{q ∩ R}`.

## References

* [Stacks Project, Lemma 15.85.9 (Tag 0DJH)](https://stacks.math.columbia.edu/tag/0DJH)
* [Stacks Project, Lemma 37.71.3 (Tag 0DJZ)](https://stacks.math.columbia.edu/tag/0DJZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars DCAG.TorAmplitude

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Change-of-rings isomorphisms on derived categories -/

/-- Restricting scalars twice along a composable pair is restricting along the composite, on
derived categories. -/
def restrictScalarsCompObjIso {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (K : DerivedCategory (ModuleCat.{u} T)) :
    (ModuleCat.restrictScalars f).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars g).mapDerivedCategory.obj K) ≅
      (ModuleCat.restrictScalars (g.comp f)).mapDerivedCategory.obj K :=
  let F := ModuleCat.restrictScalars.{u} f
  let G := ModuleCat.restrictScalars.{u} g
  let H := ModuleCat.restrictScalars.{u} (g.comp f)
  let P := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  F.mapDerivedCategory.mapIso (G.mapDerivedCategory.mapIso e.symm) ≪≫
    F.mapDerivedCategory.mapIso (G.mapDerivedCategoryFactors.app P) ≪≫
    F.mapDerivedCategoryFactors.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≪≫
    DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexCompIso
      (ModuleCat.restrictScalarsComp' f g (g.comp f) rfl).symm (ComplexShape.up ℤ)).app P) ≪≫
    (H.mapDerivedCategoryFactors.app P).symm ≪≫ H.mapDerivedCategory.mapIso e

end PseudoCoherence

end
