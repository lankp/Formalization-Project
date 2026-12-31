/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/EtaleAffineSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Smooth morphisms are étale over affine space, locally on the source

## Main results

* `AlgebraicGeometry.exists_affine_open_etale_affineSpace`: locally at a point where it is smooth, a
  morphism is an étale morphism to an affine space over the base.
* `AlgebraicGeometry.exists_etale_affineSpace_of_isStandardSmooth`: the case of a morphism of affine
  schemes with standard smooth ring map.

## References

* [Stacks Project, Tag 054L](https://stacks.math.columbia.edu/tag/054L)
* [Stacks Project, Tag 039Q](https://stacks.math.columbia.edu/tag/039Q)
* [EGA IV, Corollaire 17.11.4]
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism of affine schemes with standard smooth ring map is an étale morphism to an affine
space over the target followed by the projection. -/
theorem exists_etale_affineSpace_of_isStandardSmooth
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S)
    (hf : f.appTop.hom.IsStandardSmooth) :
    ∃ (d : ℕ) (π : X ⟶ AffineSpace (ULift.{u} (Fin d)) S),
      Etale π ∧ π ≫ (AffineSpace (ULift.{u} (Fin d)) S ↘ S) = f := by
  obtain ⟨d, g, hgC, hgE⟩ := hf.exists_etale_mvPolynomial
  set n := ULift.{u} (Fin d) with hn
  let ρ : MvPolynomial n Γ(S, ⊤) ≃ₐ[Γ(S, ⊤)] MvPolynomial (Fin d) Γ(S, ⊤) :=
    MvPolynomial.renameEquiv _ Equiv.ulift
  let g' : MvPolynomial n Γ(S, ⊤) →+* Γ(X, ⊤) := g.comp ρ.toRingHom
  have hg'E : g'.Etale :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective ρ.bijective) hgE
  have hg'C : g'.comp MvPolynomial.C = f.appTop.hom := by
    refine .trans ?_ hgC
    ext a
    simp [g', ρ]
  let φ : CommRingCat.of (MvPolynomial n Γ(S, ⊤)) ⟶ Γ(X, ⊤) := CommRingCat.ofHom g'
  refine ⟨d, X.isoSpec.hom ≫ Spec.map φ ≫ (AffineSpace.isoOfIsAffine n S).inv, ?_, ?_⟩
  · have : Etale (Spec.map φ) := HasRingHomProperty.Spec_iff (P := @Etale).mpr hg'E
    infer_instance
  · have hC : CommRingCat.ofHom (MvPolynomial.C (σ := n) (R := Γ(S, ⊤))) ≫ φ = f.appTop :=
      CommRingCat.hom_ext hg'C
    calc X.isoSpec.hom ≫ Spec.map φ ≫ (AffineSpace.isoOfIsAffine n S).inv ≫
          (AffineSpace n S ↘ S)
        = X.isoSpec.hom ≫ (Spec.map φ ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)) ≫
            S.isoSpec.inv := by
          rw [AffineSpace.isoOfIsAffine_inv_over]; simp only [Category.assoc]
      _ = X.isoSpec.hom ≫ Spec.map f.appTop ≫ S.isoSpec.inv := by
          rw [← Spec.map_comp, hC]
      _ = f := by
          rw [← Category.assoc, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality]
          simp [Scheme.isoSpec]

/-- **Stacks 054L.** Let `f : X ⟶ Y` be smooth at `x`, and `V` an affine open neighbourhood of `f
x`. There is an affine open neighbourhood `U` of `x` over `V` such that `U ⟶ V` is an étale morphism
to an affine space over `V` followed by the projection. -/
@[stacks 054L,
  stacks 039Q "smooth at a point is étale-locally an affine space",
  ega "IV 17.11.4" "smooth ⇒ étale/A^d"]
theorem exists_affine_open_etale_affineSpace {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (V : Y.Opens) (hV : IsAffineOpen V) (hxV : x ∈ f ⁻¹ᵁ V)
    (hf : InfinitesimalLifting.SmoothAt f x) :
    ∃ (d : ℕ) (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (hUV : U ≤ f ⁻¹ᵁ V)
      (π : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) V.toScheme),
      Etale π ∧
        π ≫ (AffineSpace (ULift.{u} (Fin d)) V.toScheme ↘ V.toScheme) =
          f.resLE V U hUV := by
  obtain ⟨U, hU, hxU, hUV, hstd⟩ :=
    (InfinitesimalLifting.smoothAt_iff_exists_affine_isStandardSmooth f x V hV hxV).mp hf
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  obtain ⟨d, π, hπ, hcomp⟩ :=
    exists_etale_affineSpace_of_isStandardSmooth (f.resLE V U hUV) hstd
  exact ⟨d, U, hU, hxU, hUV, π, hπ, hcomp⟩

end AlgebraicGeometry
