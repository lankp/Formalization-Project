/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RefinedValuativeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements, proofs and
docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria

/-!
# Morphisms of affine objects of the big fppf site as ring homomorphisms

Let `B` be a big fppf site containing a scheme `S`.  A morphism between the spectra of two rings, as
objects of the site of `S`, is a ring homomorphism which is compatible with the structure morphisms.
Identities between such morphisms are identities between ring homomorphisms.  The morphisms of a
valuative square and of its dominating extensions are of this kind.

## Main definitions

* `AlgebraicGeometry.siteObjectSpecMap`: the morphism of a ring homomorphism.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A'']
  {hA : B.Contains (Spec (.of A))} {hA' : B.Contains (Spec (.of A'))}
  {hA'' : B.Contains (Spec (.of A''))}
  {b : Spec (.of A) ⟶ S} {b' : Spec (.of A') ⟶ S} {b'' : Spec (.of A'') ⟶ S}

/-- Compatibility with the structure morphisms passes to composites of ring homomorphisms. -/
theorem eq_specMap_comp {φ : A →+* A'} {ψ : A' →+* A''} {χ : A →+* A''} (hχ : ψ.comp φ = χ)
    (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b) (h' : b'' = Spec.map (CommRingCat.ofHom ψ) ≫ b') :
    b'' = Spec.map (CommRingCat.ofHom χ) ≫ b := by
  rw [h', h, ← hχ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- The morphism of objects of the site of `S` given by a ring homomorphism which is compatible with
the structure morphisms. -/
noncomputable def siteObjectSpecMap (φ : A →+* A')
    (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b) :
    siteObject B S hS hA' b' ⟶ siteObject B S hS hA b :=
  Over.homMk (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom φ)))
    (B.inclusion.map_injective h.symm)

/-- The morphism of schemes underlying `siteObjectSpecMap φ h` is the spectrum of `φ`. -/
theorem inclusion_map_siteObjectSpecMap_left (φ : A →+* A')
    (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b) :
    B.inclusion.map (siteObjectSpecMap (hS := hS) (hA := hA) (hA' := hA') φ h).left =
      Spec.map (CommRingCat.ofHom φ) :=
  rfl

/-- A morphism whose underlying morphism of schemes is the spectrum of `φ` is the morphism of `φ`.
-/
theorem eq_siteObjectSpecMap {g : siteObject B S hS hA' b' ⟶ siteObject B S hS hA b}
    {φ : A →+* A'} (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b)
    (hg : B.inclusion.map g.left = Spec.map (CommRingCat.ofHom φ)) :
    g = siteObjectSpecMap φ h :=
  Over.OverMorphism.ext (B.inclusion.map_injective hg)

/-- Every morphism between spectra in the site is the morphism of a ring homomorphism. -/
theorem exists_eq_siteObjectSpecMap (g : siteObject B S hS hA' b' ⟶ siteObject B S hS hA b) :
    ∃ (φ : A →+* A') (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b), g = siteObjectSpecMap φ h := by
  have hφ : Spec.map (Spec.preimage (B.inclusion.map g.left)) = B.inclusion.map g.left :=
    Spec.map_preimage _
  refine ⟨(Spec.preimage (B.inclusion.map g.left)).hom, ?_, eq_siteObjectSpecMap _ hφ.symm⟩
  exact (congrArg B.inclusion.map (Over.w g)).symm.trans (congrArg (· ≫ b) hφ.symm)

/-- The morphism of a composite of ring homomorphisms is the composite of the morphisms. -/
theorem siteObjectSpecMap_comp (φ : A →+* A') (ψ : A' →+* A'')
    (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b) (h' : b'' = Spec.map (CommRingCat.ofHom ψ) ≫ b') :
    siteObjectSpecMap (hS := hS) (hA := hA') (hA' := hA'') ψ h' ≫
        siteObjectSpecMap (hA := hA) φ h =
      siteObjectSpecMap (ψ.comp φ) (eq_specMap_comp rfl h h') :=
  Over.OverMorphism.ext (B.inclusion.map_injective
    ((Functor.map_comp _ _ _).trans (Spec.map_comp _ _).symm))

/-- The morphisms of two ring homomorphisms are equal if and only if these are. -/
@[simp]
theorem siteObjectSpecMap_inj {φ ψ : A →+* A'} (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b)
    (h' : b' = Spec.map (CommRingCat.ofHom ψ) ≫ b) :
    siteObjectSpecMap (hS := hS) (hA := hA) (hA' := hA') φ h = siteObjectSpecMap ψ h' ↔ φ = ψ := by
  refine ⟨fun e ↦ ?_, fun e ↦ by subst e; rfl⟩
  have e' : Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom ψ) :=
    congrArg (fun g ↦ B.inclusion.map (Over.Hom.left g)) e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e')

/-- Restricting along the morphisms of `ψ` and `φ` is restricting along that of `ψ.comp φ`. -/
theorem yoneda_map_siteObjectSpecMap_comp {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {φ : A →+* A'}
    {ψ : A' →+* A''} {χ : A →+* A''} (hχ : ψ.comp φ = χ)
    (h : b' = Spec.map (CommRingCat.ofHom φ) ≫ b) (h' : b'' = Spec.map (CommRingCat.ofHom ψ) ≫ b')
    (h'' : b'' = Spec.map (CommRingCat.ofHom χ) ≫ b)
    (t : yoneda.obj (siteObject B S hS hA b) ⟶ F) :
    yoneda.map (siteObjectSpecMap (hA := hA') (hA' := hA'') ψ h') ≫
        yoneda.map (siteObjectSpecMap φ h) ≫ t = yoneda.map (siteObjectSpecMap χ h'') ≫ t := by
  subst hχ
  rw [← siteObjectSpecMap_comp φ ψ h h', yoneda.map_comp, Category.assoc]

namespace Space.ValuativeSquare

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} (q : ValuativeSquare f)

/-- The left column of a valuative square is the morphism of the inclusion of the valuation ring. -/
theorem fracHom_eq_siteObjectSpecMap : q.fracHom = siteObjectSpecMap (algebraMap q.R q.K) rfl :=
  rfl

variable {q}

/-- The morphism of the generic points of a dominating extension is the morphism of the homomorphism
of fraction fields. -/
theorem DominatingExtension.genericOver_eq_siteObjectSpecMap (e : q.DominatingExtension) :
    e.genericOver = siteObjectSpecMap e.fieldMap (by
      rw [e.base_comm, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, e.fraction_comm]) :=
  eq_siteObjectSpecMap _ e.genericOver_left

/-- The morphism of the closed points of a dominating extension is the morphism of the
homomorphism of valuation rings. -/
theorem DominatingExtension.specialOver_eq_siteObjectSpecMap (e : q.DominatingExtension) :
    e.specialOver = siteObjectSpecMap e.ringMap e.base_comm :=
  eq_siteObjectSpecMap _ e.specialOver_left

end Space.ValuativeSquare

end AlgebraicGeometry

end
