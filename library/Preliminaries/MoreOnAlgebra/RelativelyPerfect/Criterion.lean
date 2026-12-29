/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Tensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.GlobalDimension
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Termwise
public import Preliminaries.CommutativeAlgebra.MvPolynomial.RegularRing
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.Absolute
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension

@[expose] public noncomputable section

/-!
# Relative perfection is detected by boundedness of the derived fibres

Let `R → A` be a flat ring map of finite presentation and let `K` be a pseudo-coherent object of
`D(A)`. Then `K` is perfect relative to `R` (Stacks 0DHS) if and only if `K` is bounded below and
for every prime `p` of `R` the derived fibre `K ⊗_R^L κ(p)` is bounded below.

## Implementation notes

Both conditions of the criterion are *boundedness below*, of `K` itself and of each derived fibre;
neither asks the fibres to be perfect.

The forward implication reads relative perfection on a bounded representative whose terms are flat
over `R`, which is `PseudoCoherence.exists_bounded_relativelyFlat_representative` of
`Preliminaries.MoreOnAlgebra.RelativelyPerfect.Tensor` in the form produced by pseudo-coherence: a
bounded-above complex `P` of finite free `A`-modules, whose restriction of scalars `E` is a
bounded-above complex of `R`-flat modules. For such an `E` derived Tor amplitude against the
certified derived tensor product is the termwise condition
(`DCAG.TorAmplitude.hasTorAmplitude_iff_termwise_of_flat`, Stacks 0653), and termwise Tor
amplitude in `[a, b]` bounds cohomology below by `a` both for `E` itself — tested against the
tensor unit — and for every extension of scalars of `E`, in particular for the derived fibres,
which `E` computes because it is K-flat (Stacks 064K).

The reverse implication is the source's argument. Writing `A` as a quotient of a polynomial algebra
`B = R[x_1, …, x_n]`, Stacks 0E1T moves pseudo-coherence of `K` over `A` to pseudo-coherence of its
restriction `L` over `B`, and relative perfection of `L` over `R` gives relative perfection of `K`
by Stacks 0DHU together with the restriction-of-scalars comparison. Perfection of `L` over `B` is
Stacks 068W: for a bounded-below pseudo-coherent complex, perfection over `B` follows from the
derived fibres over the primes of `B` being bounded below. That last input is where the polynomial
presentation is used: the fibre of `B` over a prime `p` of `R` is a polynomial algebra over `κ(p)`,
hence of global dimension at most `n` (Stacks 00OQ and 00OE), so by Stacks 066P the base change to
the fibre loses at most `n` in the lower bound, and the assumed bound on the derived fibre over `R`
becomes a bound on the derived fibre over `B`.

Pseudo-coherence over `A` has one spelling in the tree, not two: both Stacks 0DHS and Stacks 068W
are stated with `DCAG.PseudoCoherence.IsPseudoCoherent`. The short name
`PseudoCoherence.IsPseudoCoherent` is not a second notion — it is that same constant, exported
into the root `PseudoCoherence` namespace by
`Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization` — so applying 068W to an object known
to
be pseudo-coherent for 0DHS needs no conversion.

The projective-resolution model of the derived tensor product is compared with the termwise one
here as well, because Stacks 066P records Tor amplitude in that model while the base-change step
needs the termwise one. The comparison is replayed untagged: the providers that own it
(`Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel` and
`Preliminaries.MoreOnAlgebra.RelativelyPerfect.Representative`) keep it private, and it is a dedup
target.

The module structures over `R` obtained by restriction of scalars are recognized behind the
`ModuleCat` wrapper only under a relaxed transparency during unification, so the file sets
`backward.isDefEq.respectTransparency` to `false`, as its providers do.

## References

* [The Stacks Project, Lemma 15.85.9 (0GHJ)](https://stacks.math.columbia.edu/tag/0GHJ)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

open scoped TensorProduct ChangeOfRings

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

/-! ### The projective-resolution model against the termwise one -/

/-- For a K-flat complex `P`, the projective-resolution model
`DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology P M i` of `H^i(P ⊗ᴸ_R M)` is the
  degree-`i` cohomology of the
termwise tensor product complex `P ⊗ M`. -/
def derivedTensorHomologyIsoTermwise {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) (M : ModuleCat.{u} R) (i : ℤ) :
    DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology P M i ≅
      (DCAG.TorAmplitude.Termwise.tensorComplex P M).homology i := by
  have hq : QuasiIso ((tensorLeft P).map (ProjectiveResolution.of M).π') :=
    DCAG.TorAmplitude.quasiIso_tensorLeft_map P hP _
  have hiso : IsIso (HomologicalComplex.homologyMap
      ((tensorLeft P).map (ProjectiveResolution.of M).π') i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance
  exact asIso (HomologicalComplex.homologyMap
      ((tensorLeft P).map (ProjectiveResolution.of M).π') i) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
      (DCAG.TorAmplitude.tensorSwapIso P
          ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) ≪≫
        DCAG.TorAmplitude.FaithfullyFlat.singleTensorLeftMapHomologicalComplexIso M P ≪≫
        (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M)
          (ComplexShape.up ℤ)).app P)

end PseudoCoherence
