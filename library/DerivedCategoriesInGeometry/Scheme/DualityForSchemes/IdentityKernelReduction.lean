/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityKernelReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityFourierMukaiKernel
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ExternalTensorResolution
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic

/-!
# The identity Fourier-Mukai kernel: reductions used in the proof of Tag 0G0E

Let `X` be a smooth proper scheme over a field `k` and let `K` be a perfect object of
`D(𝒪_{X ×_k X})`. [Stacks, Tag 0G0E] asserts that if the Fourier-Mukai functor `Φ_K` induces on
`D_perf(𝒪_X)` an endofunctor isomorphic to the identity, then `K ≅ Δ_*𝒪_X`. The source's proof has
four steps: `K` is concentrated in degrees `≥ 0` (step 1) and `≤ 0` (step 2), the resulting
coherent module is `s_*𝒪_X` for a section `s` of `pr₂` (step 3), and `s` is the diagonal
(step 4).

This file collects the statements about `K` that the proofs of those steps in
`Duality/IdentityKernelStepOne.lean`, `Duality/IdentityKernelStepTwo.lean`,
`Duality/IdentityKernelStepThree.lean` and their companions are built from, on top of the
vocabulary (`perfectDerivedObjects`, `diagonalFourierMukaiKernel`, `RepresentsIdentityOnPerfect`)
of `Duality/IdentityFourierMukaiKernel.lean`.

## Main results

* `DCAG.Duality.isNoetherian_pullback_self`: `X ×_k X` is Noetherian for `X` proper over `k`.
* `DCAG.Duality.iso_diagonalFourierMukaiKernel_of_isSection`: the half of step 4 that holds for
  an arbitrary morphism of schemes — a morphism sectioning both projections of `X ×_S X` is the
  diagonal, so `K ≅ Rs_*𝒪_X` reads `K ≅ Δ_*𝒪_X`.

## Implementation notes

The model of the derived categories is selected at high priority, as in
`Scheme/DerivedCategoriesOfVarieties/FourierMukai/DiagonalKernel.lean`: the imports
can
bring the locally small model of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean` as a
competing instance of the same priority, and raising the standard model's priority keeps every
statement in the category that `Φ_K` and the diagonal kernel of
`Duality/IdentityFourierMukaiKernel.lean` are stated in.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Duality

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Steps 1 and 2 of the source's proof, reduced to the cohomological computation -/

/-- The product `X ×_k X` of a scheme proper over a field with itself is Noetherian: `X` is
quasi-compact and locally of finite type over `Spec k`, hence Noetherian, and `pr₂` is again
quasi-compact and locally of finite type by base change. -/
theorem isNoetherian_pullback_self {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] :
    IsNoetherian (Limits.pullback f f : Scheme.{u}) :=
  have : IsNoetherian (Spec (CommRingCat.of k)) :=
    isNoetherian_Spec.mpr (inferInstanceAs (IsNoetherianRing k))
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  isNoetherian_of_locallyOfFiniteType (Limits.pullback.snd f f)

/-! ### Half of step 4: a section of both projections is the diagonal -/

/-- **A morphism sectioning both projections of `X ×_S X` is the diagonal**, so a kernel
isomorphic to `Rs_*𝒪_X` is isomorphic to `Δ_*𝒪_X`.  This is the half of step 4 of the proof of
[Stacks, Tag 0G0E] that is proved in this development; it needs nothing from the hypotheses of
that tag, holding for an arbitrary morphism of schemes `f : X ⟶ S`, an arbitrary object `K` of
`D(𝒪_{X ×_S X})` and an arbitrary `s`.

The proof is the universal property of the fibre product: `s` and `Δ` agree after both
projections, hence are equal, and `Rs_*𝒪_X` is then `Δ_*𝒪_X` on the nose. -/
theorem iso_diagonalFourierMukaiKernel_of_isSection {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory (Limits.pullback f f).Modules) (s : X ⟶ Limits.pullback f f)
    (hfst : s ≫ Limits.pullback.fst f f = 𝟙 X) (hsnd : s ≫ Limits.pullback.snd f f = 𝟙 X)
    (e : K ≅ (derivedPushforward s.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf))) :
    Nonempty (K ≅ diagonalFourierMukaiKernel f) := by
  have hs : s = Limits.pullback.diagonal f :=
    Limits.pullback.hom_ext (by simp [hfst]) (by simp [hsnd])
  subst hs
  exact ⟨e⟩

end DCAG.Duality

end
