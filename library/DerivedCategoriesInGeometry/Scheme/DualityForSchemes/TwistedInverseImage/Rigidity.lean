/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/Rigidity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChangeLocal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition

/-!
# Rigidity of the relative dualizing complex

Let `Y` be a quasi-compact and quasi-separated scheme and `f : X ⟶ Y` proper, flat and of finite
presentation, with relative dualizing complex `ω = a(𝒪_Y)` and `c` the right adjoint of `RΔ_*`
for the diagonal `Δ : X ⟶ X ×_Y X`. Then `c(Lpr₁^*ω) ≅ 𝒪_X ≅ c(Lpr₂^*ω)` and
`ω ≅ c(Lpr₁^*ω ⊗ᴸ Lpr₂^*ω)`: [Stacks, Tag 0E2P].
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-- **The twisted inverse image of a section is a left inverse**: for `s ≫ g = 𝟙`, the composite
`a_s ∘ a_g` of twisted inverse images is the identity, as `a_{s ≫ g} ≅ a_s ∘ a_g`. -/
def twistedInverseImageCompIsoOfCompEqId {X P : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace P] [QuasiSeparatedSpace P] (s : X ⟶ P) (g : P ⟶ X)
    (h : s ≫ g = 𝟙 X) :
    twistedInverseImage g (isQuasicoherent_homology_derivedPushforward_of_qcqs g) ⋙
        twistedInverseImage s (isQuasicoherent_homology_derivedPushforward_of_qcqs s) ≅
      𝟭 (quasiCoherentDerivedCategory X) :=
  (twistedInverseImageCompIso s g _ _
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (s ≫ g))).symm ≪≫
    twistedInverseImageCongr h _ (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X)) ≪≫
      twistedInverseImageIdIso X _

section Rigidity

variable {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- The isomorphism `L(g')^* a(K) ≅ a'(Lg^*K)` of [Stacks, Tag 0AAB], for `f` proper, flat and of
finite presentation. -/
def pullbackTwistedInverseImageIsoOfFlat {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (K : quasiCoherentDerivedCategory Y) :
    (quasiCoherentDerivedPullback' g').obj
        ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K) ≅
      (twistedInverseImage f' (isQuasicoherent_homology_derivedPushforward_of_qcqs f')).obj
        ((quasiCoherentDerivedPullback' g).obj K) :=
  haveI := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq
    (torIndependent_of_flat_left f g)
  haveI := isIso_twistedInverseImageBaseChangeMap_app_of_isProper_of_flat sq K
  asIso ((twistedInverseImageBaseChangeMap g' f' f g
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
    sq).app K)

end Rigidity

end DCAG.Duality
