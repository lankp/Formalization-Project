/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PuncturedSpectrumPicard/PrincipalPowerSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import SchemeTheory.Divisors.DivisorFlatPullback.Basic
import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
import SchemeTheory.Schemes.IdealSheafEqToHom

/-!
# The closed subscheme of an ideal of the base

## Main definitions

* `DCAG.PuncturedSpectrumPicard.baseIdealSubschemeIsoPullback`: the closed subscheme of `I · 𝒪_X` is
  `X ×_{Spec A} Spec (A / I)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace DCAG.PuncturedSpectrumPicard

open DCAG.Cohomology.FormalFunctions (baseIdealSheaf baseIdealSheaf_pow)

variable (A : Type u) [CommRing A] (I : Ideal A) {X : Scheme.{u}} (g : X ⟶ Spec (.of A))

/-- The ideal sheaf `I · 𝒪_X` is the inverse image of that of `I` on `Spec A`. -/
theorem baseIdealSheaf_eq_comap :
    baseIdealSheaf A I g =
      (Scheme.IdealSheafData.ofIdealTop
        (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap g := by
  classical
  apply Scheme.IdealSheafData.ext
  ext U
  let J : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  rw [DCAG.IdealSheaf.ideal_comap_appLE J g
    ⟨⊤, isAffineOpen_top _⟩ U (by simp)]
  simp [baseIdealSheaf, DCAG.Cohomology.FormalFunctions.baseIdeal, J, Ideal.map_map,
    Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl

/-- The ideal sheaf of `Spec (A / I) ⟶ Spec A` is that of `I`. -/
theorem quotientSpec_ker :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker =
      Scheme.IdealSheafData.ofIdealTop
        (I.map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
  rw [Scheme.ker_of_isAffine]
  congr 1
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso (.of (A ⧸ I))).commRingCatIsoToRingEquiv,
    RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
    ← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp, ← RingHom.comap_ker]
  change (RingHom.ker (Ideal.Quotient.mk I)).comap
    (Scheme.ΓSpecIso (.of A)).hom.hom = _
  rw [Ideal.mk_ker]
  exact Ideal.comap_symm (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv

/-- The ideal sheaf of `X ×_{Spec A} Spec (A / I) ⟶ X` is `I · 𝒪_X`. -/
theorem baseIdealSheaf_eq_ker_pullback_fst :
    baseIdealSheaf A I g =
      (pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).ker := by
  let := IsClosedImmersion.spec_of_quotient_mk (R := .of A) I
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, quotientSpec_ker,
    baseIdealSheaf_eq_comap]

/-- The closed subscheme of `I · 𝒪_X` is `X ×_{Spec A} Spec (A / I)`. -/
def baseIdealSubschemeIsoPullback :
    (baseIdealSheaf A I g).subscheme ≅
      pullback g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  letI := IsClosedImmersion.spec_of_quotient_mk (R := .of A) I
  eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (baseIdealSheaf_eq_ker_pullback_fst A I g)) ≪≫
    (asIso (pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).toImage).symm

/-- The isomorphism `baseIdealSubschemeIsoPullback` lies over `X`. -/
theorem baseIdealSubschemeIsoPullback_hom_fst :
    (baseIdealSubschemeIsoPullback A I g).hom ≫
      pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) =
        (baseIdealSheaf A I g).subschemeι := by
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_quotient_mk (R := .of A) I
  let p := pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  change (eqToHom (congrArg Scheme.IdealSheafData.subscheme
    (baseIdealSheaf_eq_ker_pullback_fst A I g)) ≫ inv p.toImage) ≫ p = _
  conv_lhs => rhs; rw [← p.toImage_imageι]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  exact eqToHom_subscheme_comp_subschemeι _ _ (baseIdealSheaf_eq_ker_pullback_fst A I g)

end DCAG.PuncturedSpectrumPicard
