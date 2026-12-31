/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/WeakNormalization/TwoGeneratorCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Preliminaries.CohomologyOfSheaves.Locality.DegreeZeroSections
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Classes
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.NoetherianModel
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.Construction
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.MayerVietorisHgroup.RestrictCover
public import SchemeTheory.CohomologyOfSchemes.ProjectiveSpectrum.NoetherianModelClauses
public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.TargetCover
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.ProjRegrading
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# Cohomology of the structure sheaf of a union of two affine opens

## Main results

* `DCAG.AlmostBlowUp.isZero_hgroup_unit_of_two_affine_cover`: let `X` be the union of two affine
  opens with affine intersection. If every function on the intersection is a difference of functions
  on the two opens, then the higher cohomology of `𝒪_X` vanishes.

## References

* [Stacks Project, Tag 0EVJ](https://stacks.math.columbia.edu/tag/0EVJ)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
open DCAG.Cohomology DCAG.Cohomology.AmbientMayerVietoris

namespace DCAG.AlmostBlowUp

universe u

/-- If every function on `U ⊓ V` is a difference of functions on `U` and `V`, then every class of
degree zero on `U ⊓ V` is a difference of restrictions of classes on `U` and `V`. -/
private theorem exists_hrestrict_sub_eq (X : Scheme.{u}) (U V : X.Opens)
    (hglue : ∀ s : Γ(X, U ⊓ V), ∃ (s₀ : Γ(X, U)) (s₁ : Γ(X, V)),
      (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom s₀
        - (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom s₁ = s)
    (θ : (Hgroup X.ringCatSheaf (U ⊓ V) 0 (SheafOfModules.unit X.ringCatSheaf) : Type u)) :
    ∃ a b, Hrestrict X.ringCatSheaf inf_le_left 0 (SheafOfModules.unit X.ringCatSheaf) a -
      Hrestrict X.ringCatSheaf inf_le_right 0 (SheafOfModules.unit X.ringCatSheaf) b = θ := by
  obtain ⟨s₀, s₁, hs⟩ := hglue ((HzeroIso X.ringCatSheaf (U ⊓ V)).hom.app
    (SheafOfModules.unit X.ringCatSheaf) θ)
  obtain ⟨a, ha⟩ := (bijective_Hzero X.ringCatSheaf U (SheafOfModules.unit X.ringCatSheaf)).2 s₀
  obtain ⟨b, hb⟩ := (bijective_Hzero X.ringCatSheaf V (SheafOfModules.unit X.ringCatSheaf)).2 s₁
  refine ⟨a, b, (bijective_Hzero X.ringCatSheaf (U ⊓ V)
    (SheafOfModules.unit X.ringCatSheaf)).1 ?_⟩
  rw [map_sub, Hzero_Hrestrict, Hzero_Hrestrict, ha, hb]
  exact hs

/-- Let `X` be the union of two affine opens `U` and `V` with affine intersection.  If every
function on `U ⊓ V` is a difference of functions on `U` and `V`, then the cohomology of `𝒪_X`
vanishes in positive degrees. -/
theorem isZero_hgroup_unit_of_two_affine_cover (X : Scheme.{u}) (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤)
    (hglue : ∀ s : Γ(X, U ⊓ V), ∃ (s₀ : Γ(X, U)) (s₁ : Γ(X, V)),
      (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom s₀
        - (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom s₁ = s)
    (p : ℕ) (hp : 0 < p) :
    IsZero (Hgroup X.ringCatSheaf ⊤ p (SheafOfModules.unit X.ringCatSheaf)) := by
  have hvan {W : X.Opens} (hW : IsAffineOpen W) (n : ℕ)
      (x : Hgroup X.ringCatSheaf W (n + 1) (SheafOfModules.unit X.ringCatSheaf)) : x = 0 :=
    @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero
      (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X _ W hW (n + 1) n.succ_pos)) _ _
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hzero (x : (Hgroup X.ringCatSheaf ⊤ (q + 1) (SheafOfModules.unit X.ringCatSheaf) :
      Type u)) : x = 0 := by
    have hxU := hvan hU q (Hrestrict X.ringCatSheaf (le_top (a := U)) (q + 1)
      (SheafOfModules.unit X.ringCatSheaf) x)
    have hxV := hvan hV q (Hrestrict X.ringCatSheaf (le_top (a := V)) (q + 1)
      (SheafOfModules.unit X.ringCatSheaf) x)
    obtain ⟨θ, hθ⟩ := exists_ambientDelta_eq X.ringCatSheaf U V
      (SheafOfModules.unit X.ringCatSheaf) ⊤ le_top le_top hcover q x hxU hxV
    rcases q with _ | q'
    · obtain ⟨a, b, h⟩ := exists_hrestrict_sub_eq X U V hglue θ
      rw [← hθ, ← h, ambientDelta_restrict_sub]
    · rw [← hθ, hvan hUV q' θ, map_zero]
  have : Subsingleton (Hgroup X.ringCatSheaf ⊤ (q + 1) (SheafOfModules.unit X.ringCatSheaf)) :=
    ⟨fun a b ↦ by rw [hzero a, hzero b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

end DCAG.AlmostBlowUp
