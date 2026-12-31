/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/BlowingUp/FiniteTypeIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Ideal sheaves of finite type and closed subschemes of finite presentation

A quasi-coherent ideal sheaf is of finite type if its ideals on the affine opens are finitely
generated.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType.mul`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType.sup`: products and sums of ideal sheaves of
  finite type are of finite type
* `AlgebraicGeometry.finitePresentation_subschemeι_iff_isFiniteType`: a closed subscheme is of
  finite presentation if and only if its ideal sheaf is of finite type
* `AlgebraicGeometry.finitePresentation_comap_subschemeι`: closed subschemes of finite presentation
  are stable under inverse images of ideal sheaves

## References

* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
* [Stacks Project, Tag 0C3E](https://stacks.math.columbia.edu/tag/0C3E)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The product of two ideal sheaves of finite type is of finite type. -/
theorem Scheme.IdealSheafData.IsFiniteType.mul {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsFiniteType) (hJ : J.IsFiniteType) : (I * J).IsFiniteType := by
  intro U
  simpa only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] using (hI U).mul (hJ U)

/-- The sum of two ideal sheaves of finite type is of finite type. -/
theorem Scheme.IdealSheafData.IsFiniteType.sup {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsFiniteType) (hJ : J.IsFiniteType) : (I ⊔ J).IsFiniteType := fun U =>
  Submodule.FG.sup (hI U) (hJ U)

/-- The ideal of a closed immersion of finite presentation is finitely generated on every affine
open. -/
theorem fg_ker_ideal_of_finitePresentation {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hfp : FinitePresentation i) (U : X.affineOpens) :
    (i.ker.ideal U).FG := by
  rw [i.ker_apply U]
  have hsurj : Function.Surjective (i.app U.1).hom := i.app_surjective U.1 U.2
  have : (i.app U.1).hom.FinitePresentation := by
    rw [← Scheme.Hom.appLE_eq_app]
    exact hfp.1.finitePresentation_appLE U.2 (U.2.preimage i) le_rfl
  algebraize [(i.app U.1).hom]
  exact Algebra.FinitePresentation.ker_fG_of_surjective
    (Algebra.ofId Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1)) hsurj

/-- The ideal sheaf of a closed immersion of finite presentation is of finite type. -/
theorem isFiniteType_ker_of_finitePresentation {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hfp : FinitePresentation i) : i.ker.IsFiniteType :=
  fg_ker_ideal_of_finitePresentation i hfp

/-- A ring map between sections is of finite presentation if and only if the map between the global
sections of the open subschemes is. -/
private theorem finitePresentation_topIso_comp_comp_topIso_inv_iff {X Z : Scheme.{u}}
    {U : X.Opens} {W : Z.Opens} (f : Γ(X, U) ⟶ Γ(Z, W)) :
    (U.topIso.hom ≫ f ≫ W.topIso.inv).hom.FinitePresentation ↔ f.hom.FinitePresentation := by
  rw [← Category.assoc]
  exact (RingHom.finitePresentation_respectsIso.cancel_right_isIso _ _).trans
    (RingHom.finitePresentation_respectsIso.cancel_left_isIso _ _)

/-- A morphism that induces a ring map of finite presentation on two affine opens is locally of
finite presentation between these. -/
theorem locallyOfFinitePresentation_resLE_of_finitePresentation_appLE {X Z : Scheme.{u}}
    (i : Z ⟶ X) {U : X.Opens} {W : Z.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ i ⁻¹ᵁ U) (hfp : (i.appLE U W h).hom.FinitePresentation) :
    LocallyOfFinitePresentation (i.resLE U W h) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine W.toScheme := hW
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  have h2 : (U.topIso.hom ≫ i.appLE U W h ≫ W.topIso.inv).hom.FinitePresentation :=
    (finitePresentation_topIso_comp_comp_topIso_inv_iff _).2 hfp
  simpa [Scheme.Hom.appTop, Scheme.Hom.appLE_eq_app] using h2

/-- A closed immersion whose ideal sheaf is of finite type is locally of finite presentation. -/
theorem locallyOfFinitePresentation_of_isFiniteType_ker {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hI : i.ker.IsFiniteType) : LocallyOfFinitePresentation i := by
  refine ⟨fun U hU {V} hV hVU => ?_⟩
  let W := i ⁻¹ᵁ U
  have hfp : (i.appLE U W le_rfl).hom.FinitePresentation := by
    rw [Scheme.Hom.appLE_eq_app]
    exact RingHom.FinitePresentation.of_surjective _ (i.app_surjective U hU)
      (by simpa using hI ⟨U, hU⟩)
  have : LocallyOfFinitePresentation (i.resLE U W le_rfl) :=
    locallyOfFinitePresentation_resLE_of_finitePresentation_appLE i hU (hU.preimage i) le_rfl hfp
  have hcomp : Z.homOfLE hVU ≫ i.resLE U W le_rfl = i.resLE U V hVU := by simp [W]
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have htop := Scheme.Hom.finitePresentation_appTop (Z.homOfLE hVU ≫ i.resLE U W le_rfl)
  rw [hcomp, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top] at htop
  exact (finitePresentation_topIso_comp_comp_topIso_inv_iff _).1 (by simpa using htop)

/-- The closed subscheme of a quasi-coherent ideal sheaf is of finite presentation if and only if
the ideal sheaf is of finite type ([Stacks, Tag 01TV]). -/
@[ega "IV 8.6.1"]
theorem finitePresentation_subschemeι_iff_isFiniteType {X : Scheme.{u}}
    (I : X.IdealSheafData) : FinitePresentation I.subschemeι ↔ I.IsFiniteType := by
  refine ⟨fun hI U => ?_, fun hI => ⟨?_, inferInstance, inferInstance⟩⟩
  · rw [← I.ker_subschemeι]
    exact fg_ker_ideal_of_finitePresentation I.subschemeι hI U
  · refine locallyOfFinitePresentation_of_isFiniteType_ker I.subschemeι fun U => ?_
    rw [I.ker_subschemeι]
    exact hI U

/-- The closed subscheme of the inverse image of an ideal sheaf is of finite presentation if that of
the ideal sheaf is. -/
theorem finitePresentation_comap_subschemeι {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) (hI : FinitePresentation I.subschemeι) :
    FinitePresentation (I.comap f).subschemeι := by
  have : LocallyOfFinitePresentation I.subschemeι := hI.1
  have : QuasiCompact I.subschemeι := hI.2.1
  have : QuasiSeparated I.subschemeι := hI.2.2
  refine ⟨?_, ?_, ?_⟩ <;> rw [← I.comapIso_hom_fst] <;> infer_instance

end AlgebraicGeometry

end
