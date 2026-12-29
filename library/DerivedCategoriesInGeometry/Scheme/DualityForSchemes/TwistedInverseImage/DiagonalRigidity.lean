/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/DiagonalRigidity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpace.StructureSheafPullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChangeLocal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic

/-!
# The twisted inverse image along the diagonal of a proper flat morphism

Let `Y` be a quasi-compact and quasi-separated scheme and `f : X ⟶ Y` a proper, flat morphism of
finite presentation, with diagonal `Δ : X ⟶ X ×_Y X` and projections `pr₁, pr₂`. Let `a`, `c` be
the right adjoints of `Rf_*` and `RΔ_*` on `D_QCoh` ([Stacks, Tag 0A9E]). Equation (0E2Q) of
[Stacks, Tag 0E2P] is

`𝒪_X = c(L pr₁^* ω_{X/Y}^•) = c(L pr₂^* ω_{X/Y}^•)`, where `ω_{X/Y}^• = a(𝒪_Y)`.

The proof is the source's: with `b` the right adjoint for `pr₂` (respectively `pr₁`), flat base
change ([Stacks, Tag 0AAB]) gives `L pr₁^* a(K) ≅ b(Lf^*K)`, and `c ∘ b` is the right adjoint for
`pr₂ ∘ Δ = id`, which is the identity. This holds for every `K`, and `K = 𝒪_Y` is the equation.

## Main results

* `DCAG.Duality.nonempty_twistedInverseImage_diagonal_fst_iso`,
  `DCAG.Duality.nonempty_twistedInverseImage_diagonal_snd_iso`:
  `c(L pr_i^* a(K)) ≅ Lf^*K` for every `K ∈ D_QCoh(𝒪_Y)`.

## References

* [Stacks Project, Tag 0E2P](https://stacks.math.columbia.edu/tag/0E2P)
* [Stacks Project, Tag 0E2Q](https://stacks.math.columbia.edu/tag/0E2Q)
* [Stacks Project, Tag 0AAB](https://stacks.math.columbia.edu/tag/0AAB)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-- The twisted inverse images along two equal morphisms are isomorphic. -/
theorem nonempty_twistedInverseImage_congr {X Y : Scheme.{u}} {g g' : X ⟶ Y} (h : g = g')
    (hg : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward g).obj K.obj)).IsQuasicoherent)
    (hg' : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward g').obj K.obj)).IsQuasicoherent)
    [(quasiCoherentDerivedPushforward g hg).IsLeftAdjoint]
    [(quasiCoherentDerivedPushforward g' hg').IsLeftAdjoint] :
    Nonempty (twistedInverseImage g hg ≅ twistedInverseImage g' hg') := by
  subst h
  exact ⟨Iso.refl _⟩

/-- If `p ∘ Δ = id`, then `c(M) ≅ Lf^*K` whenever `M ≅ p^×(Lf^*K)`: the right adjoints for `Δ` and
`p` compose to the one for `p ∘ Δ = id`. -/
private theorem nonempty_twistedInverseImage_diagonal_iso_of_iso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace ↑(pullback f f)] [QuasiSeparatedSpace ↑(pullback f f)]
    (p : pullback f f ⟶ X) (hp : pullback.diagonal f ≫ p = 𝟙 X) [IsProper p]
    (K : quasiCoherentDerivedCategory Y) (M : quasiCoherentDerivedCategory (pullback f f))
    (e : M ≅ (twistedInverseImage p
      (isQuasicoherent_homology_derivedPushforward_of_qcqs p)).obj
        ((quasiCoherentDerivedPullback' f).obj K)) :
    Nonempty ((twistedInverseImage (pullback.diagonal f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f))).obj M ≅
      (quasiCoherentDerivedPullback' f).obj K) := by
  obtain ⟨e'⟩ := nonempty_twistedInverseImage_congr hp
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f ≫ p))
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X))
  exact ⟨(twistedInverseImage (pullback.diagonal f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f))).mapIso e ≪≫
    ((twistedInverseImageCompIso (pullback.diagonal f) p
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs p)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs
        (pullback.diagonal f ≫ p))).app _).symm ≪≫
    e'.app _ ≪≫ (twistedInverseImageIdIso X _).app _⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsProper f]
  [Flat f] [LocallyOfFinitePresentation f]

/-- **`c(L pr₁^* a(K)) ≅ Lf^*K`** for a proper flat morphism `f` of finite presentation with
quasi-compact quasi-separated target, `c` the twisted inverse image along the diagonal and `a`
the one along `f`: flat base change ([Stacks, Tag 0AAB]) moves `L pr₁^*` past `a`, and the right
adjoints for `Δ` and `pr₂` compose to the one for `pr₂ ∘ Δ = id`. -/
theorem nonempty_twistedInverseImage_diagonal_fst_iso (K : quasiCoherentDerivedCategory Y) :
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f f)
    haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f f)
    Nonempty ((twistedInverseImage (pullback.diagonal f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f))).obj
        ((quasiCoherentDerivedPullback' (pullback.fst f f)).obj
          ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
            K)) ≅
      (quasiCoherentDerivedPullback' f).obj K) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f f)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f f)
  have h0 := isIso_twistedInverseImageBaseChangeMap_app_of_isProper_of_flat
    (IsPullback.of_hasPullback f f) K
  exact nonempty_twistedInverseImage_diagonal_iso_of_iso f (pullback.snd f f)
    (pullback.diagonal_snd f) K _ (@asIso _ _ _ _ _ h0)

end DCAG.Duality
