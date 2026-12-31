/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemePointsUnit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import Preliminaries.Categories.PullbackData.LimitHomSystem
public import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineRingMaps

/-!
# Spectra of algebras as objects of the site

Let `T` be an object of the site whose scheme is identified with the spectrum of a ring `R`.  The
spectrum of an `R`-algebra `C` is then an object of the site over `T`, and homomorphisms of algebras
are morphisms over `T`.  A directed system of `R`-algebras with colimit `A` gives a directed system
of affine schemes over `T` with vertex the spectrum of `A`.

## Main definitions

* `DCAG.DirectImageLocalization.specAlg`: the spectrum of an `R`-algebra over `T`.
* `DCAG.DirectImageLocalization.spectraSystem`: the system of the spectra of a directed
  system of algebras.

## Main results

* `DCAG.DirectImageLocalization.exists_comp_specAlgHom_eq`: a morphism over
  `R ⟶ C ⟶ A` factors through the spectrum of `C`.
* `DCAG.DirectImageLocalization.isStagesColimit_spectraSystem`: the global functions of the
  vertex are the colimit of those of the stages.

## Tags

spectrum, affine scheme, directed system
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open CategoryTheory.PullbackData

universe u w

namespace DCAG.DirectImageLocalization

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {R : Type u} [CommRing R]

/-- The identification of a ring with the global functions of a scheme isomorphic to its
spectrum. -/
def functionsEquiv {X : Scheme.{u}} {C : Type u} [CommRing C] (e : X ≅ Spec (.of C)) :
    C ≃+* Γ(X, ⊤) :=
  Iso.commRingCatIsoToRingEquiv (R := .of C) (S := Γ(X, ⊤))
    ((Scheme.ΓSpecIso (.of C)).symm ≪≫ Scheme.Γ.mapIso e.op)

section Object

variable {T : BigFppfOver B S hS} (e : (toScheme B S hS).obj T ≅ Spec (.of R))

/-- The spectrum of an `R`-algebra `C`, as an object of the site over `T`, where the scheme of `T`
is the spectrum of `R`: the object `DCAG.Perfectness.specOver` of the homomorphism from the
ring of `T` to `C`. -/
def specAlg (C : Type u) [CommRing C] [Algebra R C] (hC : B.Contains (Spec (.of C))) :
    BigFppfOver B S hS :=
  have : IsAffine ((toScheme B S hS).obj T) := .of_isIso e.hom
  Perfectness.specOver T hC ((algebraMap R C).comp (functionsEquiv e).symm.toRingHom)

variable {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
  (hC : B.Contains (Spec (.of C))) (hC' : B.Contains (Spec (.of C')))

/-- The scheme of the object `specAlg e C hC` is the spectrum of `C`. -/
def specAlgIso : (toScheme B S hS).obj (specAlg e C hC) ≅ Spec (.of C) :=
  Iso.refl _

/-- The structure morphism of `specAlg e C hC` to `T`. -/
def specAlgHom : specAlg e C hC ⟶ T :=
  have : IsAffine ((toScheme B S hS).obj T) := .of_isIso e.hom
  Perfectness.specOverHom T hC ((algebraMap R C).comp (functionsEquiv e).symm.toRingHom)

/-- The morphism of schemes of `specAlgHom` is the spectrum of the structure map `R ⟶ C`. -/
theorem toScheme_map_specAlgHom : (toScheme B S hS).map (specAlgHom e hC) ≫ e.hom =
    (specAlgIso e hC).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  have : IsAffine ((toScheme B S hS).obj T) := .of_isIso e.hom
  have h₁ : ((toScheme B S hS).obj T).isoSpec.inv ≫ e.hom =
      Spec.map (CommRingCat.ofHom (functionsEquiv e : R →+* _)) :=
    (Scheme.isoSpec_inv_naturality e.hom).symm.trans
      ((congrArg _ (Scheme.isoSpec_Spec_inv (.of R))).trans (Spec.map_comp _ _).symm)
  have h₂ : CommRingCat.ofHom (functionsEquiv e : R →+* _) ≫
      CommRingCat.ofHom ((algebraMap R C).comp (functionsEquiv e).symm.toRingHom) =
        CommRingCat.ofHom (algebraMap R C) := by
    ext r
    exact congrArg (algebraMap R C) ((functionsEquiv e).symm_apply_apply r)
  refine (Category.assoc _ _ _).trans ((congrArg _ h₁).trans ?_)
  exact (Spec.map_comp _ _).symm.trans ((congrArg _ h₂).trans (Category.id_comp _).symm)

section Lift

variable {A : Type u} [CommRing A] [Algebra R A] {T' : BigFppfOver B S hS} {c : T' ⟶ T}
  (e' : (toScheme B S hS).obj T' ≅ Spec (.of A)) (hc : (toScheme B S hS).map c ≫ e.hom =
    e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) (φ : C →ₐ[R] A)

/-- A morphism `T' ⟶ T` over the ring map `R ⟶ A`, where the scheme of `T'` is the spectrum of `A`,
factors through `specAlg e C hC` for every homomorphism of `R`-algebras `C ⟶ A`. -/
def specAlgLift : T' ⟶ specAlg e C hC :=
  homOfCompEq B S hS (e'.hom ≫ Spec.map (CommRingCat.ofHom (φ : C →+* A)) ≫
    (specAlgIso e hC).inv) (by
      have h {V V' : BigFppfOver B S hS} (g : V' ⟶ V) :
          (toScheme B S hS).map g ≫ B.inclusion.map V.hom = B.inclusion.map V'.hom :=
        (B.inclusion.map_comp _ _).symm.trans (congrArg _ (Over.w g))
      have h₁ := (Iso.eq_comp_inv _).2 hc
      have h₂ := (Iso.eq_comp_inv _).2 (toScheme_map_specAlgHom e hC)
      rw [← h c, ← h (specAlgHom e hC), h₁, h₂, ← φ.comp_algebraMap, CommRingCat.ofHom_comp,
        Spec.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])

/-- The morphism of schemes of `specAlgLift` is the spectrum of `φ : C ⟶ A`. -/
theorem toScheme_map_specAlgLift :
    (toScheme B S hS).map (specAlgLift e hC e' hc φ) ≫ (specAlgIso e hC).hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (φ : C →+* A)) := by
  have h : (toScheme B S hS).map (specAlgLift e hC e' hc φ) = _ :=
    toScheme_map_homOfCompEq B S hS _ _
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A morphism to `specAlg e C hC` is determined by the morphism to the spectrum of `C`. -/
theorem specAlg_hom_ext {g g' : T' ⟶ specAlg e C hC}
    (h : (toScheme B S hS).map g ≫ (specAlgIso e hC).hom =
      (toScheme B S hS).map g' ≫ (specAlgIso e hC).hom) : g = g' :=
  map_toScheme_injective B S hS ((cancel_mono _).1 h)

/-- The lift is a morphism over `T`: followed by `specAlgHom` it is the given `T' ⟶ T`. -/
theorem specAlgLift_comp_specAlgHom : specAlgLift e hC e' hc φ ≫ specAlgHom e hC = c := by
  have h : (toScheme B S hS).map (specAlgLift e hC e' hc φ ≫ specAlgHom e hC) ≫ e.hom =
      (toScheme B S hS).map c ≫ e.hom := by
    rw [hc, Functor.map_comp, Category.assoc, toScheme_map_specAlgHom, ← Category.assoc,
      toScheme_map_specAlgLift, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      φ.comp_algebraMap]
  exact map_toScheme_injective B S hS ((cancel_mono _).1 h)

/-- The lifts are compatible with a homomorphism `ψ : C ⟶ C'`: the lift along `φ'` followed by the
morphism of `ψ` is the lift along `φ' ∘ ψ`. -/
theorem specAlgLift_comp_specAlgLift {φ' : C' →ₐ[R] A} (ψ : C →ₐ[R] C') (h : φ'.comp ψ = φ) :
    specAlgLift e hC' e' hc φ' ≫
      specAlgLift e hC (specAlgIso e hC') (toScheme_map_specAlgHom e hC') ψ =
        specAlgLift e hC e' hc φ := by
  apply specAlg_hom_ext
  rw [Functor.map_comp, Category.assoc, toScheme_map_specAlgLift, toScheme_map_specAlgLift,
    ← Category.assoc, toScheme_map_specAlgLift, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← h, AlgHom.comp_toRingHom]

end Lift

/-- A morphism `T' ⟶ T` over a ring map `R ⟶ C ⟶ A` factors through the spectrum of `C`, by a
morphism over `C ⟶ A`. -/
theorem exists_comp_specAlgHom_eq {A : Type u} [CommRing A] {T' : BigFppfOver B S hS}
    {c : T' ⟶ T} (e' : (toScheme B S hS).obj T' ≅ Spec (.of A)) (ψ : C →+* A)
    (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap R C)))) :
    ∃ d : T' ⟶ specAlg e C hC, d ≫ specAlgHom e hC = c ∧
      (toScheme B S hS).map d ≫ (specAlgIso e hC).hom =
        e'.hom ≫ Spec.map (CommRingCat.ofHom ψ) :=
  let := (ψ.comp (algebraMap R C)).toAlgebra
  let φ : C →ₐ[R] A := { ψ with commutes' := fun _ ↦ rfl }
  ⟨specAlgLift e hC e' hc φ, specAlgLift_comp_specAlgHom e hC e' hc φ,
    toScheme_map_specAlgLift e hC e' hc φ⟩

/-- The lift along the identity of `C` is the identity. -/
theorem specAlgLift_id :
    specAlgLift e hC (specAlgIso e hC) (toScheme_map_specAlgHom e hC) (AlgHom.id R C) = 𝟙 _ := by
  apply specAlg_hom_ext
  rw [toScheme_map_specAlgLift, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)

end Object

section System

variable {T T' : BigFppfOver B S hS} (e : (toScheme B S hS).obj T ≅ Spec (.of R)) {A : Type u}
  [CommRing A] [Algebra R A] (e' : (toScheme B S hS).obj T' ≅ Spec (.of A)) {c : T' ⟶ T}
  (hc : (toScheme B S hS).map c ≫ e.hom =
    e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
  {J : Type w} [Preorder J] {C : J → Type u} [∀ j, CommRing (C j)] [∀ j, Algebra R (C j)]
  (hC : ∀ j, B.Contains (Spec (.of (C j)))) (map : ∀ {i j}, i ≤ j → C i →ₐ[R] C j)
  (map_comp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (map h').comp (map h) = map (h.trans h'))
  (φ : ∀ j, C j →ₐ[R] A) (hφ : ∀ i j (h : i ≤ j), (φ j).comp (map h) = φ i)

/-- The system of the spectra of a directed system of `R`-algebras `C j` with compatible
homomorphisms to an `R`-algebra `A`, over an object `T` with scheme the spectrum of `R`, with vertex
an object `T'` over `T` with scheme the spectrum of `A`. -/
def spectraSystem : LimitSystem T J where
  stage j := specAlg e (C j) (hC j)
  toBase j := specAlgHom e (hC j)
  transition {i j} h :=
    specAlgLift e (hC i) (specAlgIso e (hC j)) (toScheme_map_specAlgHom e (hC j)) (map h)
  transition_toBase _ := specAlgLift_comp_specAlgHom e _ _ _ _
  transition_comp h h' := specAlgLift_comp_specAlgLift e _ _ _ _ _ _ (map_comp _ _ _ h h')
  limit := T'
  limitToBase := c
  proj j := specAlgLift e (hC j) e' hc (φ j)
  proj_toBase _ := specAlgLift_comp_specAlgHom e _ _ _ _
  proj_transition h := specAlgLift_comp_specAlgLift e _ _ _ _ _ _ (hφ _ _ h)

/-- The transition of the system of spectra from an index to itself is the identity. -/
theorem spectraSystem_transition_self (h₀ : ∀ j, map (le_refl j) = AlgHom.id R (C j)) (j : J) :
    (spectraSystem e e' hc hC map map_comp φ hφ).transition (le_refl j) = 𝟙 _ :=
  (congrArg (specAlgLift e _ _ (toScheme_map_specAlgHom e (hC j))) (h₀ j)).trans
    (specAlgLift_id e (hC j))

/-- If a morphism of schemes corresponds to the spectrum of `ψ : C ⟶ D`, then its pullback of global
functions corresponds to `ψ`. -/
theorem appTop_functionsEquiv {X Y : Scheme.{u}} {C D : Type u} [CommRing C] [CommRing D]
    (e : X ≅ Spec (.of C)) (e' : Y ≅ Spec (.of D)) (g : Y ⟶ X) (ψ : C →+* D)
    (h : g ≫ e.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom ψ)) (x : C) :
    g.appTop.hom (functionsEquiv e x) = functionsEquiv e' (ψ x) := by
  have h₁ : ((Scheme.ΓSpecIso (.of C)).inv ≫ e.hom.appTop) ≫ g.appTop =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of D)).inv ≫ e'.hom.appTop := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, h, Scheme.Hom.comp_appTop,
      Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun f ↦ f.hom x) h₁

/-- The homomorphism of the rings of global functions of a morphism of affine schemes is flat if the
corresponding homomorphism of rings is flat. -/
theorem flat_representedAffineCommRingCatHom {V V' : BigFppfOver B S hS} {C D : Type u}
    [CommRing C] [CommRing D] (e : (toScheme B S hS).obj V ≅ Spec (.of C))
    (e' : (toScheme B S hS).obj V' ≅ Spec (.of D)) (g : V' ⟶ V) {ψ : C →+* D} (hψ : ψ.Flat)
    (h : (toScheme B S hS).map g ≫ e.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom ψ)) :
    (representedAffineCommRingCatHom B S hS g).hom.Flat := by
  have h₁ : (representedAffineCommRingCatHom B S hS g).hom.comp (functionsEquiv e : C →+* _) =
      (functionsEquiv e' : D →+* _).comp ψ :=
    RingHom.ext (appTop_functionsEquiv e e' _ ψ h)
  refine (RingHom.Flat.comp_iff_of_bijective_right (functionsEquiv e).bijective).1 ?_
  exact h₁ ▸ hψ.comp (.of_bijective (functionsEquiv e').bijective)

/-- The rings of global functions of the system of spectra have the colimit `Γ(T', 𝒪)` if the
algebras `C j` have the colimit `A`. -/
theorem isStagesColimit_spectraSystem
    (h : DCAG.IsStagesColimit (fun _ _ h x ↦ map h x) (fun j x ↦ φ j x)) :
    DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS
        ((spectraSystem e e' hc hC map map_comp φ hφ).transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS
        ((spectraSystem e e' hc hC map map_comp φ hφ).proj j)).hom x) := by
  refine h.of_equiv _ _ (fun j ↦ (functionsEquiv (specAlgIso e (hC j))).symm.toEquiv)
    (functionsEquiv e').symm.toEquiv (fun i j h s ↦ ?_) fun i s ↦ ?_
  · obtain ⟨x, rfl⟩ := (functionsEquiv (specAlgIso e (hC i))).surjective s
    refine (congrArg (functionsEquiv (specAlgIso e (hC j))).symm
      (appTop_functionsEquiv _ _ _ _
        (toScheme_map_specAlgLift e _ _ (toScheme_map_specAlgHom e (hC j)) (map h)) x)).trans ?_
    exact (RingEquiv.symm_apply_apply _ _).trans
      (congrArg (map h) (RingEquiv.symm_apply_apply _ _).symm)
  · obtain ⟨x, rfl⟩ := (functionsEquiv (specAlgIso e (hC i))).surjective s
    refine (congrArg (functionsEquiv e').symm
      (appTop_functionsEquiv _ _ _ _ (toScheme_map_specAlgLift e _ _ hc (φ i)) x)).trans ?_
    exact (RingEquiv.symm_apply_apply _ _).trans
      (congrArg (φ i) (RingEquiv.symm_apply_apply _ _).symm)

end System

end DCAG.DirectImageLocalization
