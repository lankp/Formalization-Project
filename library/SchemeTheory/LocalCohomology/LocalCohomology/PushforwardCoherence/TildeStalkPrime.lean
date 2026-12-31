/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/PushforwardCoherence/TildeStalkPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# The stalk of the sheaf associated to a module

For a module `M` over a commutative ring `A` and a prime `𝔭` of `A`, the stalk of `M̃` at `𝔭` is the
localization `M_𝔭`.

## References

* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- The stalk of `M̃` at a prime `𝔭` is `M_𝔭`, as a module over the ring. -/
def tildeStalkLinearEquiv (p : PrimeSpectrum (ToType R)) :
    LocalizedModule p.asIdeal.primeCompl M ≃ₗ[ToType R] ((tilde M).presheaf.stalk p) :=
  IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (tilde.toStalk M p).hom

end AlgebraicGeometry
