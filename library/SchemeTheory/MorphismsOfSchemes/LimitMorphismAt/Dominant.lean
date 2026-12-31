/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitMorphismAt/Dominant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The morphism to the scheme-theoretic image

* `AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_toImage`: for a quasi-compact `f : X ⟶
  Y`, the morphism `X ⟶ f.image` is scheme-theoretically dominant.

## References

* [Stacks Project, Tag 01R8](https://stacks.math.columbia.edu/tag/01R8)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y Z W T : Scheme.{u}}

/-- The kernel of the inclusion of the scheme-theoretic image of `f` is the kernel of `f`. -/
lemma Scheme.Hom.ker_imageι (f : X ⟶ Y) : f.imageι.ker = f.ker :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- The affine opens of the scheme-theoretic image of `f` that are preimages of affine opens of the
target. -/
noncomputable def Scheme.Hom.imageAffineOpens (f : X ⟶ Y) (U : Y.affineOpens) :
    f.image.affineOpens :=
  ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩

/-- The affine opens `Scheme.Hom.imageAffineOpens f U` cover the scheme-theoretic image of `f`. -/
lemma Scheme.Hom.iSup_imageAffineOpens (f : X ⟶ Y) :
    ⨆ U : Y.affineOpens, (f.imageAffineOpens U).1 = ⊤ :=
  f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)

/-- The morphism from the source of a quasi-compact morphism to the scheme-theoretic image is
scheme-theoretically dominant. -/
instance Scheme.Hom.isSchemeTheoreticallyDominant_toImage (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top f.imageAffineOpens
    f.iSup_imageAffineOpens fun U ↦ ?_
  simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  rw [← RingHom.injective_iff_ker_eq_bot]
  exact f.toImage_app_injective U

end AlgebraicGeometry
