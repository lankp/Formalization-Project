/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/OfSchemeHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Germ.Etale

/-!
# The morphism of germs of a morphism of schemes

A morphism of schemes `f : X ⟶ Y` and a point `x` of `X` give a morphism of germs
`(X, x) ⟶ (Y, f x)`.

## Main definitions

* `AlgebraicGeometry.MorphismOfGerms.ofSchemeHom`: this morphism.
* `AlgebraicGeometry.MorphismOfGerms.ofSchemeHomOfEq`: the same for a point `y` of `Y` with
  `f x = y`.

## Main results

* `AlgebraicGeometry.MorphismOfGerms.ofSchemeHomOfEq_comp`: it is compatible with composition.
* `AlgebraicGeometry.MorphismOfGerms.isEtale_ofSchemeHomOfEq`: it is étale if `f` is.

## References

* [Stacks Project, Tag 04QR](https://stacks.math.columbia.edu/tag/04QR)
* [Stacks Project, Tag 04R7](https://stacks.math.columbia.edu/tag/04R7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.MorphismOfGerms

/-- The morphism of germs `(X, x) ⟶ (Y, y)` of a morphism of schemes `f : X ⟶ Y` with `f x = y`. -/
noncomputable def ofSchemeHomOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y)
    (hxy : f x = y) : MorphismOfGerms ⟨X, x⟩ ⟨Y, y⟩ :=
  mk { source := ⊤
       mem_source := by simp
       hom := X.topIso.hom ≫ f
       map_point := by change f x = y; exact hxy }

/-- The morphism of germs `(X, x) ⟶ (Y, f x)` of a morphism of schemes `f : X ⟶ Y`. -/
noncomputable abbrev ofSchemeHom {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    MorphismOfGerms ⟨X, x⟩ ⟨Y, f x⟩ :=
  ofSchemeHomOfEq f x (f x) rfl

private theorem homOfLE_comp_isoImage_inv {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (e : ⊤ ≤ (⊤ : X.Opens).ι ''ᵁ (X.topIso.hom ≫ f) ⁻¹ᵁ ⊤) :
    X.homOfLE e ≫ ((⊤ : X.Opens).ι.isoImage ((X.topIso.hom ≫ f) ⁻¹ᵁ ⊤)).inv ≫
        (X.topIso.hom ≫ f) ∣_ ⊤ ≫ Y.topIso.hom ≫ g =
      X.homOfLE le_rfl ≫ X.topIso.hom ≫ f ≫ g := by
  simp only [Scheme.topIso_hom, morphismRestrict_ι_assoc, Category.assoc,
    Scheme.Opens.isoImage_ι_inv_ι_assoc, Scheme.homOfLE_ι_assoc]

/-- The composite of the morphisms of germs of `f` and `g` is that of `f ≫ g`. -/
theorem ofSchemeHomOfEq_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) (y : Y) (z : Z) (hxy : f x = y) (hyz : g y = z) :
    comp (ofSchemeHomOfEq f x y hxy) (ofSchemeHomOfEq g y z hyz) =
      ofSchemeHomOfEq (f ≫ g) x z (by rw [Scheme.Hom.comp_apply, hxy, hyz]) := by
  refine (comp_mk _ _).trans (mk_eq_mk_iff.mpr
    ⟨⊤, trivial, fun p _ ↦ ⟨⟨p, trivial⟩, trivial, rfl⟩, le_rfl, ?_⟩)
  exact homOfLE_comp_isoImage_inv f g _

/-- An étale morphism of schemes induces an étale morphism of germs. -/
theorem isEtale_ofSchemeHomOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y)
    (hxy : f x = y) (hf : Etale f) : IsEtale (ofSchemeHomOfEq f x y hxy) := by
  let _ : Etale X.topIso.hom := inferInstance
  have hcomp : Etale (X.topIso.hom ≫ f) := Etale.etale_comp _ _
  refine ⟨{ source := ⊤
            mem_source := by simp
            hom := X.topIso.hom ≫ f
            map_point := by change f x = y; exact hxy }, ?_, hcomp⟩
  rfl

end AlgebraicGeometry.MorphismOfGerms
