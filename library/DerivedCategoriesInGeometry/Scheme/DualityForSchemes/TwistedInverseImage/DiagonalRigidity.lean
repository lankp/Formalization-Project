/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/DiagonalRigidity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChangeLocal
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# The twisted inverse image along the diagonal of a proper flat morphism

Let `Y` be a quasi-compact and quasi-separated scheme and `f : X ⟶ Y` proper, flat and of finite
presentation, with diagonal `Δ : X ⟶ X ×_Y X`.  Let `a`, `c` be the right adjoints of `Rf_*`,
`RΔ_*` on `D_QCoh` ([Stacks, Tag 0A9E]).  Then `c(L pr₁^* a(K)) ≅ Lf^*K` for every
`K ∈ D_QCoh(𝒪_Y)`.  For `K = 𝒪_Y` this is an equation of [Stacks, Tag 0E2P].

## Main results

* `DCAG.Duality.nonempty_twistedInverseImage_diagonal_fst_iso`: the isomorphism
  `c(L pr₁^* a(K)) ≅ Lf^*K`.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0E2P](https://stacks.math.columbia.edu/tag/0E2P)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality



/-- Let `p : X ×_Y X ⟶ X` be a proper morphism with `Δ ≫ p = 𝟙 X`, and `p^×` its twisted inverse
image.  If `M ≅ p^×(Lf^*K)`, then `c(M) ≅ Lf^*K`. -/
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
      (quasiCoherentDerivedPullback' f).obj K) :=
  ⟨(twistedInverseImage (pullback.diagonal f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f))).mapIso e ≪≫
    ((twistedInverseImageCompIso (pullback.diagonal f) p
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs p)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs
        (pullback.diagonal f ≫ p))).app _).symm ≪≫
    (twistedInverseImageCongr hp
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (pullback.diagonal f ≫ p))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X))).app _ ≪≫
    (twistedInverseImageIdIso X _).app _⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsProper f]
  [Flat f] [LocallyOfFinitePresentation f]

/-- **The isomorphism `c(L pr₁^* a(K)) ≅ Lf^*K`** for `f` proper, flat and of finite presentation
over a quasi-compact and quasi-separated scheme, `a` the twisted inverse image of `f` and `c` the
one of the diagonal.  See also [Stacks, Tag 0E2P]. -/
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
