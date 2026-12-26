/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.TStructure.TorsionMorphisms
public import FourierMukai.Perfectness.AffineGenerator
public import FourierMukai.Perfectness.AffinePushforward
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
public import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite

/-!
# Spectra of algebras over the ring of an affine space

Let `T = Spec R` be an affine object of the site.  A ring map `R ⟶ A` whose spectrum lies in the
site is given by a morphism `Spec A ⟶ T`, and the direct image of an `A`-module is the same module,
read over `R`.  At a prime `p` of `R` this gives the residue field, and passing from the residue
field to `R ⧸ p` costs a denominator.

## Main definitions

* `FourierMukai.Perfectness.specOver`, `FourierMukai.Perfectness.specOverHom`: the
  spectrum of `A` as an object of the site, and its morphism to `T`.
* `FourierMukai.Perfectness.specOverPoint`: the point of `T` given by a ring map to a field.
* `FourierMukai.Perfectness.residueHom`: the morphism of the residue field of a prime.

## Main results

* `FourierMukai.Perfectness.representedAffineCommRingCatHom_specOverHom`: the morphism of a
  ring map is given on global sections by the ring map.
* `FourierMukai.Perfectness.nonempty_push_moduleObj_iso`: the direct image of a module.
* `FourierMukai.Perfectness.comp_eq_zero_of_pull_map_eq_zero`: a morphism to `𝒪_X` whose
  inverse image vanishes is zero after every morphism from `𝒪_X` to a direct image.
* `FourierMukai.Perfectness.exists_shortExact_quotient_residueHom`: the short exact sequence
  `0 ⟶ R ⧸ p ⟶ κ(p) ⟶ C ⟶ 0`, every element of `C` being killed by some `s ∉ p`.
* `FourierMukai.Perfectness.triangEnvelope_moduleObj_of_perf`: on `T = Spec R`, every perfect
  object lies in the triangulated envelope of `R`.
* `FourierMukai.Perfectness.exists_comp_moduleObj_smul_mkQ_eq_zero`: a morphism from a perfect
  object to `𝒪_T` that vanishes at the residue field of `p` is killed in `R ⧸ p` by some `s ∉ p`.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Theorem 1.1.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism between affine spaces is affine. -/
theorem isAffineHom_representedSpaceMap {V T : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] (g : V ⟶ T) :
    Space.IsAffineHom B S hS (representedSpaceMap B S hS g).hom :=
  isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS V inferInstance)
    (isAffineSpace_yoneda B S hS T inferInstance)

/-- The spectrum of the ring of an affine object of the site lies in the site. -/
theorem contains_spec_top (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    B.Contains (Spec (.of Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))) :=
  (Scheme.size_le_of_locallyOfFiniteType
    ((BigFppfOver.toScheme B S hS).obj T).isoSpec.inv).trans_lt T.left.2

section SpecOver

variable (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] {A : Type u}
  [CommRing A] (hA : B.Contains (Spec (.of A)))
  (a : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* A)

/-- The morphism of schemes `Spec A ⟶ T` given by a ring map `Γ(T, 𝒪) ⟶ A`, for `T` affine. -/
def specOverMap : Spec (.of A) ⟶ (BigFppfOver.toScheme B S hS).obj T :=
  Spec.map (CommRingCat.ofHom a) ≫ ((BigFppfOver.toScheme B S hS).obj T).isoSpec.inv

/-- The spectrum of `A` as an object of the site, by a ring map `Γ(T, 𝒪) ⟶ A` for `T` affine. -/
def specOver : BigFppfOver B S hS :=
  Over.mk ((ObjectProperty.homMk (specOverMap T a) : B.obj hA ⟶ T.left) ≫ T.hom)

/-- The spectrum of `A`, as an object of the site, is affine. -/
instance isAffine_specOver : IsAffine ((BigFppfOver.toScheme B S hS).obj (specOver T hA a)) :=
  inferInstanceAs (IsAffine (Spec (.of A)))

/-- The morphism `Spec A ⟶ T` of the site given by a ring map `Γ(T, 𝒪) ⟶ A`, for `T` affine. -/
def specOverHom : specOver T hA a ⟶ T :=
  Over.homMk (ObjectProperty.homMk (specOverMap T a)) rfl

/-- The ring of the spectrum of `A` is `A`. -/
def specOverRingEquiv : A ≃+* Γ((BigFppfOver.toScheme B S hS).obj (specOver T hA a), ⊤) :=
  (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv

/-- **The morphism of a ring map** `a : Γ(T, 𝒪) ⟶ A` is given on global sections by `a`. -/
theorem representedAffineCommRingCatHom_specOverHom :
    (representedAffineCommRingCatHom B S hS (specOverHom T hA a)).hom =
      (specOverRingEquiv T hA a).toRingHom.comp a := by
  have h₁ : (specOverMap T a).appTop = CommRingCat.ofHom a ≫ (Scheme.ΓSpecIso (.of A)).inv := by
    have h (Z : Scheme.{u}) [IsAffine Z] :
        Z.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(Z, ⊤)).hom = 𝟙 _ := by
      have h' : Z.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Z, ⊤)).hom := Scheme.toSpecΓ_appTop Z
      rw [← h', ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    rw [specOverMap, Scheme.Hom.comp_appTop, ← cancel_mono (Scheme.ΓSpecIso _).hom,
      Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ CommRingCat.ofHom a) (h _)).trans (Category.id_comp _)
  exact congrArg CommRingCat.Hom.hom h₁

end SpecOver

/-- The point of `T` with values in a field `k` given by a ring map `Γ(T, 𝒪) ⟶ k`. -/
def specOverPoint (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (a : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* k) :
    AlgebraicSpace.Representative (AlgebraicGeometry.yonedaSpace B S hS T) where
  carrier := k
  contained := hk
  toBase := specOverMap T a ≫ T.hom.hom
  value := specOverHom T hk a

/-- The morphism of the point given by a ring map `Γ(T, 𝒪) ⟶ k`. -/
theorem specOverPoint_hom (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (a : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* k) :
    (specOverPoint T hk a).hom = representedSpaceMap B S hS (specOverHom T hk a) :=
  ObjectProperty.hom_ext _ (yonedaEquiv.injective (by
    simp only [AlgebraicSpace.Representative.hom, ObjectProperty.homMk_hom, Equiv.apply_symm_apply]
    exact (yonedaEquiv_yoneda_map _).symm))

/-- **The direct image of a module** along a morphism `g : V ⟶ T` of affine spaces, `V = Spec A` and
`T = Spec R`, is the same module, read over `R`. -/
theorem nonempty_push_moduleObj_iso {V T : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] (g : V ⟶ T)
    (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    Nonempty ((push (representedSpaceMap B S hS g)).obj ((moduleObj V).obj N) ≅
      (moduleObj T).obj ((ModuleCat.restrictScalars
        (representedAffineCommRingCatHom B S hS g).hom).obj N)) := by
  obtain ⟨e⟩ := nonempty_push_representedAffineDerivedAssociated_iso g
    (isAffineHom_representedSpaceMap g) ((DerivedCategory.singleFunctor _ 0).obj N)
  exact ⟨(push (representedSpaceMap B S hS g)).mapIso
      (((representedAffineAssociated B S hS V).mapDerivedCategorySingleFunctor 0).app N).symm ≪≫
    e ≪≫ (representedAffineDerivedAssociated B S hS T).mapIso
      (((ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS
        g).hom).mapDerivedCategorySingleFunctor 0).app N) ≪≫
    ((representedAffineAssociated B S hS T).mapDerivedCategorySingleFunctor 0).app _⟩

/-- Let `f : Y ⟶ X` be a morphism of spaces and `h : M ⟶ E` a morphism with `Lf^* h = 0`.  Then `h`
is zero after every morphism from `E` to a direct image `Rf_* N`. -/
theorem comp_eq_zero_of_pull_map_eq_zero {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    {M E : D B S hS X} {h : M ⟶ E} (h0 : (pull f).map h = 0) {N : D B S hS Y}
    (u : E ⟶ (push f).obj N) : h ≫ u = 0 := by
  have : (pull f).IsLeftAdjoint := (pullPushAdj f).isLeftAdjoint
  have : (pull f).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  apply ((pullPushAdj f).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, h0, zero_comp]
  simp [Adjunction.homEquiv_counit]

section ResidueField

/-- If `h` is zero after every morphism to `Z`, then it is zero after every composite to an object
isomorphic to `Z`. -/
private theorem comp_comp_eq_zero_of_iso {C : Type*} [Category* C] [HasZeroMorphisms C]
    {M A X Y Z : C} (h : M ⟶ A) (v : A ⟶ X) (f : X ⟶ Y) (e : Z ≅ Y)
    (H : ∀ w : A ⟶ Z, h ≫ w = 0) : (h ≫ v) ≫ f = 0 := by
  have h₁ : (h ≫ v) ≫ f = (h ≫ v ≫ f ≫ e.inv) ≫ e.hom := by simp
  rw [h₁, H, zero_comp]

variable (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

/-- A morphism is zero if it corresponds to zero under isomorphisms of source and target. -/
private theorem eq_zero_of_iso {C : Type*} [Category* C] [HasZeroMorphisms C] {A A' Y Y' : C}
    (a : A ≅ A') (b : Y ≅ Y') (x : A' ⟶ Y') (hx : a.hom ≫ x ≫ b.inv = 0) : x = 0 := by
  have h₁ : x = a.inv ≫ (a.hom ≫ x ≫ b.inv) ≫ b.hom := by simp
  rw [h₁, hx, zero_comp, comp_zero]

/-- The functor from modules to `D(𝒪_T)` is full. -/
instance full_moduleObj : (moduleObj T).Full :=
  have := (representedAffineAssociatedFullyFaithful B S hS T).full
  inferInstanceAs (representedAffineAssociated B S hS T ⋙ DerivedCategory.singleFunctor _ 0).Full

/-- There are no morphisms from the structure sheaf of an affine space to the positive shifts of a
quasi-coherent module. -/
theorem moduleObj_hom_shift_eq_zero (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    (i : ℤ) (hi : 0 < i)
    (x : (moduleObj T).obj (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) ⟶
      ((moduleObj T).obj N)⟦i⟧) : x = 0 := by
  let F := representedAffineDerivedAssociated B S hS T
  let ι := (representedAffineAssociated B S hS T).mapDerivedCategorySingleFunctor 0
  let K := (DerivedCategory.singleFunctor (ModuleCat Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) 0)
  let e : F.obj ((K.obj N)⟦i⟧) ≅ ((moduleObj T).obj N)⟦i⟧ :=
    (F.commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso (ι.app N)
  have : ((K.obj N)⟦i⟧).IsLE (-i) :=
    DerivedCategory.TStructure.t.isLE_shift (K.obj N) 0 i (-i) (by lia)
  obtain ⟨y, hy⟩ := (representedAffineDerivedAssociatedFullyFaithful B S hS T).map_surjective
    ((ι.app _).hom ≫ x ≫ e.inv)
  have hy0 : y = 0 :=
    DerivedCategory.from_singleFunctor_obj_eq_zero_of_isLE_of_projective (n := -i) (by lia) _ y
  rw [hy0, Functor.map_zero] at hy
  exact eq_zero_of_iso (ι.app _) e x hy.symm

attribute [local instance] instMonoidalCategoryDYonedaSpace

/-- The spectrum of the residue field of a prime of the ring of `T` lies in the site. -/
theorem contains_spec_residueField (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    [p.IsPrime] : B.Contains (Spec (.of p.ResidueField)) :=
  BigFppfSite.contains_spec_residueField_atPrime B (contains_spec_top T) p

/-- The morphism of the residue field of a prime `p` of `R`, for `T = Spec R` affine.
An abbreviation, so that the lemmas on `specOverHom` apply. -/
abbrev residueHom (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) [p.IsPrime] :
    specOver T (contains_spec_residueField T p) (algebraMap _ p.ResidueField) ⟶ T :=
  specOverHom T (contains_spec_residueField T p) (algebraMap _ p.ResidueField)

/-- The ring of the spectrum of the residue field is a field. -/
theorem isField_residueHom (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) [p.IsPrime] :
    IsField Γ((BigFppfOver.toScheme B S hS).obj
      (specOver T (contains_spec_residueField T p) (algebraMap _ p.ResidueField)), ⊤) :=
  (specOverRingEquiv T _ _).symm.toMulEquiv.isField (Field.toIsField p.ResidueField)

private theorem ker_comp_residueField {R V : Type u} [CommRing R] [CommRing V] (p : Ideal R)
    [p.IsPrime] (e : p.ResidueField ≃+* V) {φ : R →+* V}
    (hφ : φ = e.toRingHom.comp (algebraMap R p.ResidueField)) : RingHom.ker φ = p := by
  subst hφ
  ext r
  rw [RingHom.mem_ker, ← Ideal.algebraMap_residueField_eq_zero]
  exact map_eq_zero_iff e e.injective

private theorem exists_mul_eq_residueField {R V : Type u} [CommRing R] [CommRing V] (p : Ideal R)
    [p.IsPrime] (e : p.ResidueField ≃+* V) {φ : R →+* V}
    (hφ : φ = e.toRingHom.comp (algebraMap R p.ResidueField)) (c : V) :
    ∃ s ∉ p, ∃ r, φ s * c = φ r := by
  subst hφ
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (R := Localization.AtPrime p) (e.symm c)
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.primeCompl y
  refine ⟨s, s.2, r, ?_⟩
  have h₁ := congrArg (fun z ↦ e (IsLocalRing.residue (Localization.AtPrime p) z)) hrs
  simp only [map_mul, hy, RingEquiv.apply_symm_apply] at h₁
  rw [mul_comm]
  exact h₁

/-- The kernel of the ring map to the residue field of `p` is `p`. -/
theorem ker_residueHom (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) [p.IsPrime] :
    RingHom.ker (representedAffineCommRingCatHom B S hS (residueHom T p)).hom = p :=
  ker_comp_residueField p _ (representedAffineCommRingCatHom_specOverHom T
    (contains_spec_residueField T p) (algebraMap _ p.ResidueField))

/-- Every element of the residue field of `p` is a fraction with denominator outside `p`. -/
theorem exists_mul_eq_residueHom (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    [p.IsPrime] (c : Γ((BigFppfOver.toScheme B S hS).obj
      (specOver T (contains_spec_residueField T p) (algebraMap _ p.ResidueField)), ⊤)) :
    ∃ s ∉ p, ∃ r, (representedAffineCommRingCatHom B S hS (residueHom T p)).hom s * c =
      (representedAffineCommRingCatHom B S hS (residueHom T p)).hom r :=
  exists_mul_eq_residueField p _ (representedAffineCommRingCatHom_specOverHom T
    (contains_spec_residueField T p) (algebraMap _ p.ResidueField)) c

/-- **The quotient ring in the residue field**: for a prime `p` of `R`, `T = Spec R`, there is a
short exact sequence `0 ⟶ R ⧸ p ⟶ κ(p) ⟶ C ⟶ 0` of `R`-modules, and every element of `C` is killed
by some `s ∉ p`. -/
theorem exists_shortExact_quotient_residueHom (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    [p.IsPrime] :
    ∃ (C : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
      (f : ModuleCat.of _ (_ ⧸ p) ⟶ (ModuleCat.restrictScalars
        (representedAffineCommRingCatHom B S hS (residueHom T p)).hom).obj
          (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj (specOver T
            (contains_spec_residueField T p) (algebraMap _ p.ResidueField)), ⊤)))
      (q : _ ⟶ C) (w : f ≫ q = 0),
      (ShortComplex.mk f q w).ShortExact ∧ ∀ c : C, ∃ s ∈ p.primeCompl, s • c = 0 := by
  let φ := (representedAffineCommRingCatHom B S hS (residueHom T p)).hom
  let N := (ModuleCat.restrictScalars φ).obj
    (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj (specOver T
      (contains_spec_residueField T p) (algebraMap _ p.ResidueField)), ⊤))
  let ψ₀ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)
      →ₗ[Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] N :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := φ.map_mul }
  have hker : LinearMap.ker ψ₀ = p := ker_residueHom T p
  let ψ : _ ⧸ p →ₗ[Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] N := p.liftQ ψ₀ hker.ge
  have hψ : Function.Injective ψ :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ hker.symm)
  let E : ShortComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :=
    ShortComplex.mk (ModuleCat.ofHom ψ) (ModuleCat.ofHom (LinearMap.range ψ).mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩))
  refine ⟨E.X₃, E.f, E.g, E.zero, ModuleCat.shortComplex_shortExact E
    (fun x ↦ (Submodule.Quotient.mk_eq_zero _)) hψ (Submodule.mkQ_surjective _), fun c ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨s, hs, r, hr⟩ := exists_mul_eq_residueHom T p c
  exact ⟨s, hs, (Submodule.Quotient.mk_eq_zero _).2 ⟨p.mkQ r, hr.symm⟩⟩

/-- On the affine space `T = Spec R`, every perfect object lies in the triangulated envelope of the
object `R` of `D(𝒪_T)`. -/
theorem triangEnvelope_moduleObj_of_perf {M : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)}
    (hM : Perf _ M) :
    (ObjectProperty.singleton ((moduleObj T).obj (ModuleCat.of _
      Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)))).triangEnvelope M := by
  have : (Dqc (AlgebraicGeometry.yonedaSpace B S hS T)).IsTriangulated :=
    FourierMukai.AlgebraicSpace.isTriangulated_qcohDerived _
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_ _ (perf_le_triangEnvelope_structureObj
    (isAffineSpace_yoneda B S hS T inferInstance) M hM)
  rintro _ ⟨⟩
  exact ObjectProperty.prop_of_iso _ (moduleObjUnitIso T)
    (ObjectProperty.le_triangEnvelope _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))

/-- **From the residue field to the quotient ring** ([Nee92], the proof of Theorem 1.1): let
`T = Spec R` be affine, let `p` be a prime of `R`, and let `g` be the morphism to `T` from the
spectrum of the residue field of `p`.  If `M` is perfect and `h : M ⟶ 𝒪_T` satisfies `Lg^* h = 0`,
then some `s ∉ p` kills the morphism `M ⟶ R ⧸ p` given by `h`. -/
theorem exists_comp_moduleObj_smul_mkQ_eq_zero
    {M : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (hM : Perf _ M) (h : M ⟶ 𝟙_ _)
    (p : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) [p.IsPrime]
    (h0 : (pull (representedSpaceMap B S hS (residueHom T p))).map h = 0) :
    ∃ s ∉ p, h ≫ (moduleObjUnitIso T).inv ≫
      (moduleObj T).map (s • ModuleCat.ofHom p.mkQ) = 0 := by
  obtain ⟨C, f, q, w, hE, hC⟩ := exists_shortExact_quotient_residueHom T p
  let E := ShortComplex.mk f q w
  obtain ⟨e⟩ := nonempty_push_moduleObj_iso (residueHom T p)
    (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj (specOver T
      (contains_spec_residueField T p) (algebraMap _ p.ResidueField)), ⊤))
  let u := (moduleObjUnitIso T).inv ≫ (moduleObj T).map (ModuleCat.ofHom p.mkQ)
  have hx : (h ≫ u) ≫ (moduleObj T).map E.f = 0 :=
    comp_comp_eq_zero_of_iso h u _ e fun v ↦ comp_eq_zero_of_pull_map_eq_zero _ h0 v
  obtain ⟨s, hs, hs0⟩ := Triangulated.exists_comp_map_smul_eq_zero (Q := moduleObj T)
    DerivedCategory.TStructure.t
    (fun N ↦ (inferInstance : ((DerivedCategory.singleFunctor _ 0).obj
      ((representedAffineAssociated B S hS T).obj N)).IsLE 0).le)
    (fun N ↦ (inferInstance : ((DerivedCategory.singleFunctor _ 0).obj
      ((representedAffineAssociated B S hS T).obj N)).IsGE 0).ge)
    (moduleObj_hom_shift_eq_zero T) E (exists_distinguished_moduleObj T E hE) hC
    (triangEnvelope_moduleObj_of_perf T hM) (h ≫ u) hx
  refine ⟨s, hs, ?_⟩
  have hsQ : s • ModuleCat.ofHom p.mkQ = ModuleCat.ofHom p.mkQ ≫ (s • 𝟙 E.X₁) := by
    rw [Linear.comp_smul]
    exact congrArg (s • ·) (Category.comp_id _).symm
  rw [hsQ, (moduleObj T).map_comp]
  rw [Category.assoc, Category.assoc] at hs0
  exact hs0

end ResidueField

end FourierMukai.Perfectness
