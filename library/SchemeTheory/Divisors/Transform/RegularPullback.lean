/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/RegularPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Transform.StandardChart
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Pullback of effective Cartier divisors along a blowup

A blowup need not be flat, but every effective Cartier divisor has a pullback along it: on the
affine charts, a nonzerodivisor of `Γ(X, U)` is one of `Γ(X, U)[I(U)/a]`, a subring of a
localization.

## Main results

* `AlgebraicGeometry.isSMulRegular_of_forall_germ`: a function all of whose germs are
  nonzerodivisors is a nonzerodivisor.
* `AlgebraicGeometry.isSMulRegular_germ_blowUpToBase_app`: the germs of the pullback of a
  nonzerodivisor along a blowup are nonzerodivisors.
* `AlgebraicGeometry.isPullbackDefined_blowUpToBase`: the pullback of an effective Cartier divisor
  along a blowup is one.

## References

* [Stacks Project, Tag 0809](https://stacks.math.columbia.edu/tag/0809)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- An element whose image under an injective ring map is a nonzerodivisor is a nonzerodivisor. -/
private theorem isSMulRegular_of_injective {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) {r : R} (h : IsSMulRegular S (φ r)) : IsSMulRegular R r :=
  fun x y hxy ↦ hφ (h (by simpa using congrArg φ hxy))

/-- A nonzerodivisor of `R` is a nonzerodivisor of the affine blowup algebra `R[J/a]`. -/
private theorem isSMulRegular_algebraMap_affineBlowupAlgebra {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] (a : R) [IsLocalization.Away a S] (J : Ideal R) {t : R}
    (ht : IsSMulRegular R t) :
    IsSMulRegular (affineBlowupAlgebra J a S) (algebraMap R (affineBlowupAlgebra J a S) t) :=
  isSMulRegular_of_injective (φ := (affineBlowupAlgebra J a S).val.toRingHom)
    Subtype.val_injective (IsSMulRegular.of_isLocalization (R := R) S (Submonoid.powers a) ht)

/-- A function on an open `U` is a nonzerodivisor if all its germs at points of `U` are. -/
theorem isSMulRegular_of_forall_germ {X : Scheme.{u}} (U : X.Opens) (s : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ U x hx s)) :
    IsSMulRegular Γ(X, U) s := by
  refine IsSMulRegular.of_right_eq_zero_of_smul fun z hz ↦ ?_
  refine TopCat.Presheaf.section_ext
    (⟨X.presheaf, X.IsSheaf⟩ : TopCat.Sheaf CommRingCat.{u} X.toTopCat) U z 0 fun x hx ↦ ?_
  have he : X.presheaf.germ U x hx s * X.presheaf.germ U x hx z = 0 := by
    simpa only [smul_eq_mul, map_mul, map_zero] using congrArg (X.presheaf.germ U x hx) hz
  simpa using (hs x hx).right_eq_zero_of_smul (by simpa [Algebra.smul_def] using he)

/-- Let `g : Spec B ⟶ X` be `Spec` of a ring map `φ : Γ(X, V) → B` followed by the inclusion of the
affine open `V`. If `φ` maps `r` to a nonzerodivisor, then the germs of the pullback of `r` along
`g` are nonzerodivisors. -/
private theorem isSMulRegular_germ_app_of_specMap {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) {B : CommRingCat.{u}} (φ : Γ(X, V) ⟶ B) {g : Spec B ⟶ X}
    (hg : g = Spec.map φ ≫ hV.fromSpec) {r : Γ(X, V)} (hr : IsSMulRegular B (φ r))
    (z : Spec B) (hz : z ∈ g ⁻¹ᵁ V) :
    IsSMulRegular ((Spec B).presheaf.stalk z)
      ((Spec B).presheaf.germ (g ⁻¹ᵁ V) z hz (g.app V r)) := by
  subst hg
  have htop : ⊤ ≤ (Spec.map φ ≫ hV.fromSpec) ⁻¹ᵁ V := by
    simp [hV.fromSpec_preimage_self]
  have happ : (Spec.map φ ≫ hV.fromSpec).appLE V ⊤ htop = φ ≫ (Scheme.ΓSpecIso B).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.comp_appLE, hV.fromSpec_app_self,
      Category.assoc]
    exact congrArg (_ ≫ ·) ((Scheme.Hom.map_appLE _ _ _).trans (Scheme.Hom.appLE_eq_app _))
  have hreg : IsSMulRegular Γ(Spec B, ⊤) ((Spec.map φ ≫ hV.fromSpec).appLE V ⊤ htop r) := by
    refine isSMulRegular_of_injective (φ := (Scheme.ΓSpecIso B).hom.hom)
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).1 ?_
    rw [happ, CommRingCat.comp_apply]
    simpa only [CommRingCat.hom_inv_apply] using hr
  have h := isSMulRegular_germ_of_isAffineOpen _ (isAffineOpen_top _) hreg ⟨z, trivial⟩
  rwa [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply] at h

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The germs of the pullback along a blowup of a nonzerodivisor on an affine open are
nonzerodivisors. -/
theorem isSMulRegular_germ_blowUpToBase_app (V : X.affineOpens) (r : Γ(X, V.1))
    (hr : IsSMulRegular Γ(X, V.1) r) (x : blowUp I) (hx : x ∈ (blowUpToBase I ⁻¹ᵁ V.1)) :
    IsSMulRegular ((blowUp I).presheaf.stalk x)
      ((blowUp I).presheaf.germ (blowUpToBase I ⁻¹ᵁ V.1) x hx
        ((blowUpToBase I).app V.1 r)) := by
  obtain ⟨a, z, rfl⟩ := exists_mem_range_blowUpAffineChart_of_mem I V x hx
  refine isSMulRegular_of_injective (φ := ((blowUpAffineChart I V a).stalkMap z).hom)
    (ConcreteCategory.bijective_of_isIso ((blowUpAffineChart I V a).stalkMap z)).1 ?_
  have h := isSMulRegular_germ_app_of_specMap V.2 (CommRingCat.ofHom (algebraMap _ _))
    (blowUpAffineChart_comp_blowUpToBase I V a)
    (isSMulRegular_algebraMap_affineBlowupAlgebra _ _ hr) z hx
  exact (congrArg (IsSMulRegular _) (Scheme.Hom.germ_stalkMap_apply (blowUpAffineChart I V a)
    (blowUpToBase I ⁻¹ᵁ V.1) z hx _)).mpr h

/-- The pullback of an effective Cartier divisor along the blowup in a quasi-coherent ideal is an
effective Cartier divisor. -/
@[stacks 0809 "effective Cartier divisors", sga "7 X 2.6" "partial"]
theorem isPullbackDefined_blowUpToBase (D : X.IdealSheafData)
    (hD : DCAG.Divisors.IsEffectiveCartierDivisor D) :
    DCAG.Divisors.IsPullbackDefined (blowUpToBase I) D := by
  change DCAG.Divisors.IsEffectiveCartierDivisor (D.comap (blowUpToBase I))
  refine DCAG.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x ↦ ?_
  set b : blowUp I ⟶ X := blowUpToBase I
  obtain ⟨V, hV, hxV, t, ht, hDt⟩ :=
    DCAG.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD (b x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    (blowUp I).isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ b ⁻¹ᵁ V from hxV) (b ⁻¹ᵁ V).isOpen
  have hreg : IsSMulRegular Γ(blowUp I, U) (b.appLE V U hUV t) := by
    refine isSMulRegular_of_forall_germ U _ fun y hy ↦ ?_
    rw [show (blowUp I).presheaf.germ U y hy (b.appLE V U hUV t) =
        (blowUp I).presheaf.germ (b ⁻¹ᵁ V) y (hUV hy) (b.app V t) from
      (blowUp I).presheaf.germ_res_apply (homOfLE hUV) y hy (b.app V t)]
    exact isSMulRegular_germ_blowUpToBase_app I ⟨V, hV⟩ t ht.left.isSMulRegular y (hUV hy)
  refine ⟨U, hU, hxU, b.appLE V U hUV t,
    (Commute.isRegular_iff fun z ↦ mul_comm _ z).2 (isLeftRegular_iff.2 hreg), ?_⟩
  rw [DCAG.IdealSheaf.ideal_comap_appLE D b ⟨V, hV⟩ ⟨U, hU⟩ hUV, hDt, Ideal.map_span,
    Set.image_singleton]

end AlgebraicGeometry

end
