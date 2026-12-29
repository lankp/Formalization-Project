/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/AffineRestrictSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.RestrictSections

/-!
# A morphism over an affine open is a linear map on the sections over it

Let `X` be a scheme, let `M` and `N` be quasi-coherent `𝒪_X`-modules and let `O` be an
**affine** open of `X`.  This file proves that a morphism `M|_O ⟶ N|_O` is the same datum as a
`Γ(X, O)`-linear map `Γ(M, O) → Γ(N, O)`: the comparison
`DCAG.AlgebraicGeometry.ModuleLimits.restrictSections`, which reads a morphism of the
restrictions on the sections over each open `U ≤ O`, is injective and its value at `U = O` may
be prescribed arbitrarily. This is the comparison
`Hom_{𝒪_O}(M|_O, N|_O) ≅ Hom_{Γ(X,O)}(Γ(M, O), Γ(N, O))`.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.restrictTopLinearMap`: a `Γ(X, O)`-linear map on the
  sections over `O`, read as a linear map on the global sections of the restrictions to the open
  subscheme `O`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_restrictSections_eq_of_isAffineOpen`:
  **fullness.** Every `Γ(X, O)`-linear map `Γ(M, O) → Γ(N, O)` is the value at `O` of the
  sectionwise family of a morphism `M|_O ⟶ N|_O`.
* `DCAG.AlgebraicGeometry.ModuleLimits.restrictSections_ext_of_isAffineOpen`:
  **faithfulness.** Two morphisms `M|_O ⟶ N|_O` whose sectionwise families agree at `O` are
  equal.

## Implementation notes

The affine input is `DCAG.AlgebraicGeometry.ModuleLimits.exists_hom_app_top_eq` and
`DCAG.AlgebraicGeometry.ModuleLimits.hom_ext_of_app_top`, the fullness and faithfulness of
global sections on an affine scheme, applied to the affine scheme `O` and to the restrictions
`M|_O` and `N|_O`, which are quasi-coherent. The global sections of `M|_O` are the sections of
`M` over `O.ι ''ᵁ ⊤`, which is `O` only up to `AlgebraicGeometry.Scheme.Opens.ι_image_top`. No
`eqToHom` is needed to pass between the two: both inclusions between `O` and `O.ι ''ᵁ ⊤` exist,
so the two restriction maps of the presheaf along them are mutually inverse by
`DCAG.AlgebraicGeometry.ModuleLimits.modules_presheaf_map_homOfLE_self`.

The map `restrictTopLinearMap` is defined through
`AlgebraicGeometry.Scheme.Modules.restrictAppIso`; its homogeneity compares the scalar actions
of `Γ(O, ⊤)` and of `Γ(X, O.ι ''ᵁ ⊤)` through `AlgebraicGeometry.Scheme.Opens.ι_appIso`.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

variable {X : Scheme.{u}} {M N : X.Modules}

/-! ### A linear map on the sections over an open, read on the open subscheme -/

/-- A `Γ(X, O)`-linear map on the sections of `M` and `N` over `O`, read as a linear map on the
global sections of the restrictions of `M` and `N` to the open subscheme `O`.  The two
hom-modules have different scalars — `Γ(X, O)` on one side and `Γ(O, ⊤) = Γ(X, O.ι ''ᵁ ⊤)` on
the other — so the map is conjugated by the restriction maps between `O` and `O.ι ''ᵁ ⊤`. -/
noncomputable def restrictTopLinearMap (O : X.Opens) (f : Γ(M, O) →ₗ[Γ(X, O)] Γ(N, O)) :
    Γ(Scheme.Modules.restrict M O.ι, ⊤) →ₗ[Γ(O.toScheme, ⊤)]
      Γ(Scheme.Modules.restrict N O.ι, ⊤) where
  toFun x := (Scheme.Modules.restrictAppIso O.ι N ⊤).inv
    (N.presheaf.map (homOfLE O.ι_image_top.le).op
      (f (M.presheaf.map (homOfLE O.ι_image_top.ge).op
        ((Scheme.Modules.restrictAppIso O.ι M ⊤).hom x))))
  map_add' x y := by
    simp only [map_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [smul_restrictAppIso_hom_apply, Scheme.Modules.map_smul, LinearMap.map_smul,
      Scheme.Modules.map_smul, structure_presheaf_map_homOfLE_self,
      smul_restrictAppIso_inv_apply, CommRingCat.hom_inv_apply]

/-- The value of `restrictTopLinearMap O f` at a global section `x` of `M|_O`: transport `x` to
`Γ(M, O)`, apply `f`, and transport back. -/
theorem restrictTopLinearMap_apply (O : X.Opens) (f : Γ(M, O) →ₗ[Γ(X, O)] Γ(N, O))
    (x : Γ(Scheme.Modules.restrict M O.ι, ⊤)) :
    restrictTopLinearMap O f x = (Scheme.Modules.restrictAppIso O.ι N ⊤).inv
      (N.presheaf.map (homOfLE O.ι_image_top.le).op
        (f (M.presheaf.map (homOfLE O.ι_image_top.ge).op
          ((Scheme.Modules.restrictAppIso O.ι M ⊤).hom x)))) := rfl

/-! ### The sectionwise family at the open itself -/

/-- The value at `O` of the sectionwise family of a morphism of the restrictions to `O`, in
terms of its action on global sections. -/
theorem restrictSections_self (O : X.Opens)
    (θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι) (m : Γ(M, O)) :
    restrictSections θ O le_rfl m
      = N.presheaf.map (homOfLE O.ι_image_top.ge).op
          ((Scheme.Modules.restrictAppIso O.ι N ⊤).hom
            (θ.app ⊤ ((Scheme.Modules.restrictAppIso O.ι M ⊤).inv
              (M.presheaf.map (homOfLE O.ι_image_top.le).op m)))) := by
  have h := restrictSections_res θ O (O.ι ''ᵁ ⊤) O.ι_image_top.ge O.ι_image_top.le
    (M.presheaf.map (homOfLE O.ι_image_top.le).op m)
  rw [modules_presheaf_map_homOfLE_self O.ι_image_top.le O.ι_image_top.ge m] at h
  rw [h, restrictSections_image θ ⊤ O.ι_image_top.le]
  unfold restrictHomApp
  simp only [ConcreteCategory.comp_apply]

/-! ### Fullness and faithfulness over an affine open -/

/-- **Fullness over an affine open.** Every `Γ(X, O)`-linear map `Γ(M, O) → Γ(N, O)` between
the sections of two quasi-coherent modules over an affine open is the value at `O` of the
sectionwise family of a morphism `M|_O ⟶ N|_O`. -/
theorem exists_restrictSections_eq_of_isAffineOpen [M.IsQuasicoherent] [N.IsQuasicoherent]
    {O : X.Opens} (hO : IsAffineOpen O) (f : Γ(M, O) →ₗ[Γ(X, O)] Γ(N, O)) :
    ∃ θ : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι,
      ∀ m : Γ(M, O), restrictSections θ O le_rfl m = f m := by
  have : IsAffine O.toScheme := hO
  obtain ⟨θ, hθ⟩ := exists_hom_app_top_eq (X := O.toScheme)
    (F := Scheme.Modules.restrict M O.ι) (G := Scheme.Modules.restrict N O.ι)
    (restrictTopLinearMap O f)
  refine ⟨θ, fun m => ?_⟩
  rw [restrictSections_self, hθ, restrictTopLinearMap_apply]
  simp only [Iso.inv_hom_id_apply, modules_presheaf_map_homOfLE_self]

/-- Two morphisms `M|_O ⟶ N|_O` whose sectionwise families agree at `O` agree on global
sections. -/
theorem app_top_eq_of_restrictSections_self {O : X.Opens}
    {θ θ' : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι}
    (h : ∀ m : Γ(M, O), restrictSections θ O le_rfl m = restrictSections θ' O le_rfl m)
    (a : Γ(Scheme.Modules.restrict M O.ι, ⊤)) : θ.app ⊤ a = θ'.app ⊤ a := by
  have ha := h (M.presheaf.map (homOfLE O.ι_image_top.ge).op
    ((Scheme.Modules.restrictAppIso O.ι M ⊤).hom a))
  rw [restrictSections_self, restrictSections_self] at ha
  simp only [modules_presheaf_map_homOfLE_self, Iso.hom_inv_id_apply] at ha
  have hb := congrArg (N.presheaf.map (homOfLE O.ι_image_top.le).op) ha
  simp only [modules_presheaf_map_homOfLE_self] at hb
  exact (ConcreteCategory.bijective_of_isIso
    (Scheme.Modules.restrictAppIso O.ι N ⊤).hom).injective hb

/-- **Faithfulness over an affine open.** Two morphisms `M|_O ⟶ N|_O` between the restrictions
of two quasi-coherent modules to an affine open whose sectionwise families agree at `O` are
equal. -/
theorem restrictSections_ext_of_isAffineOpen [M.IsQuasicoherent] [N.IsQuasicoherent]
    {O : X.Opens} (hO : IsAffineOpen O)
    {θ θ' : Scheme.Modules.restrict M O.ι ⟶ Scheme.Modules.restrict N O.ι}
    (h : ∀ m : Γ(M, O), restrictSections θ O le_rfl m = restrictSections θ' O le_rfl m) :
    θ = θ' :=
  let : IsAffine O.toScheme := hO
  hom_ext_of_app_top (X := O.toScheme) (app_top_eq_of_restrictSections_self h)

end DCAG.AlgebraicGeometry.ModuleLimits

end
