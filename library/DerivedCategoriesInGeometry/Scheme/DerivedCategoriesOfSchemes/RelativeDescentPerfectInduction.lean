/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentPerfectInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectObjects
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCanonicalCertificate

/-!
# Descent of relatively perfect objects: induction on quasi-compact opens

Consider a relative descent situation (`AlgebraicGeometry.RelativeDescentSituation`, [Stacks, Tag
0DI6]): `S = lim Sᵢ` with affine transition morphisms, `X₀ ⟶ S₀` flat of finite presentation, `Xᵢ`
and `X` its base changes.  Each `S`-perfect object of `D(𝒪_X)` is the derived pullback of an
`Sᵢ`-perfect object of some `D(𝒪_{Xᵢ})` ([Stacks, Tag 0DI8]).  By induction on quasi-compact opens
of `X₀` ([Stacks, Tag 08DR]) this holds if it holds over the affine opens lying over an affine open
of `S₀` and passes from `U₀`, `V₀` and `U₀ ∩ V₀` to `U₀ ∪ V₀`.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.PerfectEssentiallySurjectiveCanonical`: each
  `S`-perfect object of `D(𝒪_X)` comes from a stage.
* `AlgebraicGeometry.RelativeDescentSituation.RestrictPerfectEssentiallySurjective`: this property
  for the restriction to a quasi-compact open of `X₀`.

## Main results

* `restrictPerfectEssentiallySurjective_of_isAffineOpenOverAffine_of_sup` in
  `AlgebraicGeometry.RelativeDescentSituation`: the induction.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry StrictlyPerfect

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

attribute [local implicit_reducible] restrict

/-! ### The derived tensor products on the inverse images of the bases -/

/-- The derived tensor product on each open of the ringed space `(X, f⁻¹𝒪_S)`, for `f : X ⟶ S` the
limit of the situation. -/
def canonicalLimitCertificates : D.LimitCertificates :=
  RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
    (RingedSpace.inverseImage D.descent.limitCone.pt.toRingedSpace D.structureMapLimit.base)

/-- The derived tensor product on each open of the ringed space `(Xᵢ, fᵢ⁻¹𝒪_{Sᵢ})`, for
`fᵢ : Xᵢ ⟶ Sᵢ` a stage of the situation. -/
def canonicalStageCertificates (i : D.LaterIndex) : D.StageCertificates i :=
  RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
    (RingedSpace.inverseImage (D.descent.system.obj (op i.1)).toRingedSpace
      (D.structureMapAt i).base)

/-! ### The property the induction runs on -/

/-- **Each `S`-perfect object of `D(𝒪_X)` is the derived pullback of an `Sᵢ`-perfect object of
`D(𝒪_{Xᵢ})` for some `i`**: the essential surjectivity in [Stacks, Tag 0DI8]. An object is
`S`-perfect if it is pseudo-coherent and locally has finite Tor dimension over `S`
(`AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo`). -/
def PerfectEssentiallySurjectiveCanonical : Prop :=
  D.PerfectEssentiallySurjective D.canonicalLimitCertificates D.canonicalStageCertificates

/-- **Descent of relatively perfect objects over a quasi-compact open `U₀` of `X₀`**:
`PerfectEssentiallySurjectiveCanonical` for the situation restricted to `U₀`. -/
def RestrictPerfectEssentiallySurjective (U₀ : D.X₀.left.Opens)
    (hU₀ : IsCompact (U₀ : Set D.X₀.left)) : Prop :=
  (D.restrict U₀ hU₀).PerfectEssentiallySurjectiveCanonical

/-! ### The induction -/

/-- **Descent of relatively perfect objects by induction on quasi-compact opens.**  Suppose that it
holds over each affine open of `X₀` lying over an affine open of `S₀`, and that it holds over
`U₀ ∪ V₀` if it holds over `U₀`, `V₀` and `U₀ ∩ V₀`, for `U₀` quasi-compact and `V₀` such an affine
open.  Then it holds over each quasi-compact open of `X₀`. -/
theorem restrictPerfectEssentiallySurjective_of_isAffineOpenOverAffine_of_sup
    (haffine : ∀ (V₀ : D.X₀.left.Opens) (hV₀ : IsAffineOpen V₀),
      D.IsAffineOpenOverAffine V₀ → D.RestrictPerfectEssentiallySurjective V₀ hV₀.isCompact)
    (hsup : ∀ (U₀ V₀ : D.X₀.left.Opens) (hU₀ : IsCompact (U₀ : Set D.X₀.left))
      (hV₀ : IsAffineOpen V₀) (_ : D.IsAffineOpenOverAffine V₀)
      (hinf : IsCompact ((U₀ ⊓ V₀ : D.X₀.left.Opens) : Set D.X₀.left))
      (hsupc : IsCompact ((U₀ ⊔ V₀ : D.X₀.left.Opens) : Set D.X₀.left)),
      D.RestrictPerfectEssentiallySurjective U₀ hU₀ →
        D.RestrictPerfectEssentiallySurjective V₀ hV₀.isCompact →
          D.RestrictPerfectEssentiallySurjective (U₀ ⊓ V₀) hinf →
            D.RestrictPerfectEssentiallySurjective (U₀ ⊔ V₀) hsupc)
    (U₀ : D.X₀.left.Opens) (hU₀ : IsCompact (U₀ : Set D.X₀.left)) :
    D.RestrictPerfectEssentiallySurjective U₀ hU₀ := by
  have : QuasiSeparated D.X₀.hom := D.finitePresentation.quasiSeparated
  have : QuasiSeparatedSpace (D.descent.system.obj (op D.descent.base)) :=
    D.descent.quasiSeparated D.descent.base
  have : QuasiSeparatedSpace D.X₀.left := quasiSeparatedSpace_of_quasiSeparated D.X₀.hom
  refine _root_.DCAG.AlgebraicGeometry.CompactOpenInduction.of_isCompact_of_basis
    (P := fun W ↦ ∀ h : IsCompact (W : Set D.X₀.left),
      D.RestrictPerfectEssentiallySurjective W h)
    (Q := fun W ↦ D.IsAffineOpenOverAffine W) D.isAffineOpenOverAffine_bot
    (fun _ _ hle hQ ↦ D.isAffineOpenOverAffine_mono hle hQ)
    D.exists_isAffineOpen_isAffineOpenOverAffine (fun W hW hQ _ ↦ haffine W hW hQ) ?_
    U₀ hU₀ hU₀
  intro W V hW hV hVQ hPW hPV hPinf hsupc
  have hinf : IsCompact ((W ⊓ V : D.X₀.left.Opens) : Set D.X₀.left) :=
    QuasiSeparatedSpace.inter_isCompact (W : Set D.X₀.left) (V : Set D.X₀.left) W.isOpen hW
      V.isOpen hV.isCompact
  exact hsup W V hW hV hVQ hinf hsupc (hPW hW) (hPV hV.isCompact) (hPinf hinf)

/-- **Descent of relatively perfect objects over the whole of `X₀`**, under the same two
assumptions. -/
theorem restrictPerfectEssentiallySurjective_top
    (haffine : ∀ (V₀ : D.X₀.left.Opens) (hV₀ : IsAffineOpen V₀),
      D.IsAffineOpenOverAffine V₀ → D.RestrictPerfectEssentiallySurjective V₀ hV₀.isCompact)
    (hsup : ∀ (U₀ V₀ : D.X₀.left.Opens) (hU₀ : IsCompact (U₀ : Set D.X₀.left))
      (hV₀ : IsAffineOpen V₀) (_ : D.IsAffineOpenOverAffine V₀)
      (hinf : IsCompact ((U₀ ⊓ V₀ : D.X₀.left.Opens) : Set D.X₀.left))
      (hsupc : IsCompact ((U₀ ⊔ V₀ : D.X₀.left.Opens) : Set D.X₀.left)),
      D.RestrictPerfectEssentiallySurjective U₀ hU₀ →
        D.RestrictPerfectEssentiallySurjective V₀ hV₀.isCompact →
          D.RestrictPerfectEssentiallySurjective (U₀ ⊓ V₀) hinf →
            D.RestrictPerfectEssentiallySurjective (U₀ ⊔ V₀) hsupc)
    (hT : IsCompact ((⊤ : D.X₀.left.Opens) : Set D.X₀.left)) :
    D.RestrictPerfectEssentiallySurjective ⊤ hT :=
  D.restrictPerfectEssentiallySurjective_of_isAffineOpenOverAffine_of_sup haffine hsup ⊤ hT

/-- The fixed stage `X₀` is quasi-compact. -/
theorem isCompact_top_X₀ : IsCompact ((⊤ : D.X₀.left.Opens) : Set D.X₀.left) := by
  have : QuasiCompact D.X₀.hom := D.finitePresentation.quasiCompact
  have : CompactSpace (D.descent.system.obj (op D.descent.base)) :=
    D.descent.quasiCompact D.descent.base
  have : CompactSpace D.X₀.left := QuasiCompact.compactSpace_of_compactSpace D.X₀.hom
  rw [TopologicalSpace.Opens.coe_top]
  exact isCompact_univ

end AlgebraicGeometry.RelativeDescentSituation

end
