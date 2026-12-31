/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpaceDualizing/PushforwardTwists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedDirectSums
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import SchemeTheory.CohomologyOfSchemes.Trace

/-!
# The derived direct image of the twists of the structure sheaf on projective space

Let `S` be a scheme, let `n = m + 1 ≥ 1` and let `f : ℙⁿ_S ⟶ S` be the structure morphism. The
higher direct images of the twists `𝒪(d)` are computed by [Stacks, Tag 01XW] over an arbitrary
base: they vanish outside the degrees `0` and `n`, `f_* 𝒪 = 𝒪_S`, every twist in the band
`-n ≤ d ≤ -1` has no higher direct image at all, and `Rⁿ f_* 𝒪(-n-1) ≅ 𝒪_S` is the trace. Read in
the unbounded derived category, through `H^q(Rf_*(ℱ[a])) = R^{q-a} f_* ℱ`, this says:

* `Rf_*(𝒪(d)[a]) = 0` for `-n ≤ d ≤ -1`;
* `Rf_*(𝒪[a]) ≅ 𝒪_S[a]`;
* `Rf_*(𝒪(-n-1)[a]) ≅ 𝒪_S[a - n]`.

These are the three computations the proof of [Stacks, Tag 0A9W] feeds into the right adjoint of
`Rf_*`.

## Implementation notes

The derived categories are at a free model `HasDerivedCategory.{w}`, as for
`DCAG.Duality.derivedPushforward` itself; the identification of the cohomology of
`Rf_*(ℱ[a])` with the classical right derived functors is
`DCAG.Duality.DerivedPushforward.singleCompDerivedPushforwardHomologyIso`, which holds at every
model. The vanishing statements of the higher direct images are stated with
`CategoryTheory.Functor.rightDerivedPlus` at the standard model and are converted to Mathlib's
`ℕ`-indexed right derived functors by `DCAG.DerivedIndexing.rightDerivedIso`, in a section of its
own so that the standard model never meets the free one.

## References

* [Stacks Project, Tag 01XW](https://stacks.math.columbia.edu/tag/01XW)
* [Stacks Project, Tag 0A9W](https://stacks.math.columbia.edu/tag/0A9W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver twistZeroIsoUnit)
open DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

universe w u

namespace DCAG.Duality.ProjectiveSpaceDualizing

variable (m : ℕ) (S : Scheme.{u})

/-! ### The derived direct image -/

variable [HasDerivedCategory.{w} (projectiveSpaceOver (m + 1) S).Modules]
  [HasDerivedCategory.{w} S.Modules]

/-- The cohomology of `Rf_*(ℱ[a])` in a degree `q` vanishes when `R^{q-a} f_* ℱ` does, and below
degree `a` it always vanishes; for an arbitrary morphism of schemes `f`. -/
theorem isZero_homology_derivedPushforward_single {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules] (F : X.Modules)
    (a q : ℤ)
    (h : ∀ k : ℕ, q - a = k → IsZero (((Scheme.Modules.pushforward f).rightDerived k).obj F)) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules q).obj
      ((derivedPushforward f).obj ((DerivedCategory.singleFunctor _ a).obj F))) := by
  rcases lt_or_ge q a with hlt | hle
  · have : ((derivedPushforward f).obj ((DerivedCategory.singleFunctor _ a).obj F)).IsGE a :=
      DCAG.DerivedFunctor.isGE_totalRightDerived_obj _ _ a
    exact DerivedCategory.isZero_of_isGE _ a q hlt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, q - a = (k : ℤ) := ⟨(q - a).toNat, by omega⟩
    exact IsZero.of_iso (h k hk)
      ((DCAG.Duality.DerivedPushforward.singleCompDerivedPushforwardHomologyIso f a q k hk).app F)

/-- An object of the derived category whose cohomology is concentrated in degree `b`, where it is
isomorphic to `M`, is isomorphic to `M[b]`. -/
def isoSingleOfConcentrated {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
    (K : DerivedCategory 𝒜) (b : ℤ) (M : 𝒜)
    (h : ∀ q, q ≠ b → IsZero ((DerivedCategory.homologyFunctor 𝒜 q).obj K))
    (e : (DerivedCategory.homologyFunctor 𝒜 b).obj K ≅ M) :
    K ≅ (DerivedCategory.singleFunctor 𝒜 b).obj M :=
  haveI : K.IsGE b := (DerivedCategory.isGE_iff K b).2 fun q hq => h q (by omega)
  haveI : K.IsLE b := (DerivedCategory.isLE_iff K b).2 fun q hq => h q (by omega)
  let Y := (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K b).choose
  let e₁ : K ≅ (DerivedCategory.singleFunctor 𝒜 b).obj Y :=
    (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K b).choose_spec.some
  e₁ ≪≫ (DerivedCategory.singleFunctor 𝒜 b).mapIso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso 𝒜 b).app Y).symm ≪≫
      (DerivedCategory.homologyFunctor 𝒜 b).mapIso e₁.symm ≪≫ e)

end DCAG.Duality.ProjectiveSpaceDualizing

end
