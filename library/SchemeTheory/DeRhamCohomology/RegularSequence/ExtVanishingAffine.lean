/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/ExtVanishingAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import SchemeTheory.DeRhamCohomology.RegularSequence.ExtVanishing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Vanishing of `Ext` into a free module on an affine scheme

Let `X` be an affine scheme, write `R = Γ(X, 𝒪_X)`, let `N` be an `𝒪_X`-module and let
`E ≅ 𝒪_X^{(ι)}` be a free `𝒪_X`-module. If `r_1, …, r_c ∈ R` is a weakly regular sequence in
`R` all of whose terms annihilate `N`, then `Ext^q_{𝒪_X}(N, E) = 0` for every `q < c`.

The general vanishing statement — `Ext^q(N, E) = 0` whenever the sequence annihilates `N` and is
weakly regular *on `E`* — is proved elsewhere; what is added here is that on an affine scheme a
sequence which is weakly regular in the ring of global functions is weakly regular on a free
module. This is proved by transporting the question to `Spec R`, where a free module is `M^~`
for `M = R^{(ι)}`, a flat `R`-module, so that the sequence is weakly regular on `M`. Each step
of the induction then says two things about multiplication by `r ∈ R` on `M^~`: it is a
monomorphism, and its cokernel is `(M/rM)^~`. The first is checked on sections, which over an
open `U ⊆ Spec R` are a submodule of a product of localizations of `M`, on each of which `r`
acts injectively because localization is flat. The second only needs that `M ↦ M^~` preserves
cokernels, which it does, being a left adjoint.

## Implementation notes

The transfer from `Spec Γ(X, 𝒪_X)` back to `X` moves the *hypothesis* rather than the
conclusion: weak regularity of the sequence on the free module is transported along the
restriction functor of `X.isoSpec`, and the vanishing is then applied on `X` itself. This avoids
having to transport `Ext`-groups along an equivalence of abelian categories. Restriction along
an isomorphism of schemes is an equivalence, which is what makes it preserve both the
monomorphism and the cokernel appearing in the definition of weak regularity.

No declaration here carries a `@[stacks 0G5I]` attribute; see the implementation notes of
`DCAG.RegularSequence.subsingleton_ext_of_isWeaklyRegularOn` for why. What is missing from
[Stacks, Tag 0G5I] is still its step 1, the reduction to the affine case, which is the
local-to-global spectral sequence of `Ext`.

## References

* [Stacks Project, Tag 0G5I](https://stacks.math.columbia.edu/tag/0G5I)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe w v u

namespace DCAG.RegularSequence

attribute [local instance] HasExt.standard

/-- A morphism of `𝒪_X`-modules which is injective on sections over every open is a
monomorphism. -/
theorem mono_of_injective_app {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ U : X.Opens, Function.Injective (φ.app U)) : Mono φ where
  right_cancellation {Z} g₁ g₂ hg := by
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext x
    exact h U (congrArg (fun ψ : Z ⟶ N => ψ.app U x) hg)

/-- Two morphisms out of `M^~` agree as soon as they agree on global sections. -/
theorem tilde_hom_ext {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {N : (Spec R).Modules}
    (φ ψ : (tilde.functor R).obj M ⟶ N)
    (h : moduleSpecΓFunctor.map φ = moduleSpecΓFunctor.map ψ) : φ = ψ :=
  (tilde.adjunction.homEquiv M N).injective (by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h])

end DCAG.RegularSequence

end
