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
# Kernels supported on the diagonal

Let `X` be a scheme over a field `k`, or over a base `S`. A morphism `s : X ⟶ X ×_S X` that is a
section of both projections is the diagonal. So a kernel `Rs_*𝒪_X` with such an `s` is the kernel
`Δ_*𝒪_X` of the identity Fourier-Mukai functor ([Stacks, Tag 0G0E], the last step of the proof).

## Main results

* `DCAG.Duality.isNoetherian_pullback_self`: `X ×_k X` is Noetherian for `X` proper over `k`.
* `DCAG.Duality.iso_diagonalFourierMukaiKernel_of_isSection`: if `K ≅ Rs_*𝒪_X` and `s` is a section
  of both projections of `X ×_S X`, then `K ≅ Δ_*𝒪_X`.

## Implementation notes

The derived categories are those of `HasDerivedCategory.standard`, with a raised priority of the
local instance, so that the locally small model does not compete.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Duality

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The self-product of a proper scheme over a field -/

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

/-! ### A section of both projections is the diagonal -/

/-- **A morphism sectioning both projections of `X ×_S X` is the diagonal**, so a kernel isomorphic
to `Rs_*𝒪_X` is isomorphic to `Δ_*𝒪_X`.  This holds for every morphism of schemes `f : X ⟶ S`
([Stacks, Tag 0G0E], the last step of the proof).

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
