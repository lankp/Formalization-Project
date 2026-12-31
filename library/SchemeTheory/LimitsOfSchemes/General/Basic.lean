/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/General/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import SchemeTheory.LimitsOfSchemes.FibreSeparation.Basic

/-!
# Testing universal closedness by affine-space base changes

A quasi-compact morphism `f : X ⟶ S` is universally closed if its base changes along morphisms
locally of finite presentation are closed, and these are closed if `𝔸(n; X) ⟶ 𝔸(n; S)` is closed for
all `n`.

## Main results

* `AlgebraicGeometry.universallyClosed_of_forall_isClosedMap_pullbackSnd`: the first statement.
* `AlgebraicGeometry.isClosedMap_pullbackSnd_of_forall_isClosedMap_affineSpaceMap`: the second
  statement.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.AffineLimitApproximation

/-! ### (2) ⇒ (1): from finitely presented base changes to all base changes -/

/-- If every base change of a quasi-compact `f` along a morphism locally of finite presentation is
closed, then every base change of `f` is closed. -/
theorem baseChange_closed_of_lfp_closed {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f]
    (h : ∀ (S' : Scheme.{u}) (g : S' ⟶ S),
      LocallyOfFinitePresentation g → IsClosedMap (pullback.snd f g))
    {T : Scheme.{u}} (g : T ⟶ S) : IsClosedMap (pullback.snd f g) := by
  have : QuasiCompact (pullback.snd f g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g) ‹_›
  refine (isClosedMap_iff_specializingMap _).2 fun x y hxy ↦ ?_
  by_contra hno
  change ¬ ∃ x' : ↑(pullback f g), x ⤳ x' ∧ pullback.snd f g x' = y at hno
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({x} : Set ↑(pullback f g)),
    isClosed_closure⟩
  have hI : (I.support : Set ↑(pullback f g)) = closure {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨V, hyV, T', _, b, hb, a, hab, I', p, q, hp₁, hp₂, hq₁, hq₂, ha, hle⟩ :=
    exists_affine_locallyFinitePresentation_separation f g y I (by
      rintro ⟨z, hz, hzy⟩
      exact hno ⟨z, specializes_iff_mem_closure.2 (hI ▸ hz), hzy⟩)
  have hpb : IsPullback p (pullback.snd f (V.1.ι ≫ g)) (pullback.snd f g) V.1.ι :=
    IsPullback.of_right (by simpa only [hp₁] using IsPullback.of_hasPullback f (V.1.ι ≫ g)) hp₂
      (IsPullback.of_hasPullback f g)
  have hxV : pullback.snd f g x ∈ V.1 := hxy.mem_open V.1.2 hyV
  obtain ⟨z, hzp, hz⟩ := Scheme.exists_preimage_of_isPullback hpb x ⟨_, hxV⟩ rfl
  have hzI : q z ∈ I'.support := by
    have hzp' : z ∈ (I.comap p).support := by
      rw [Scheme.IdealSheafData.support_comap]
      change p z ∈ (I.support : Set ↑(pullback f g))
      rw [hzp, hI]
      exact subset_closure (Set.mem_singleton x)
    have := Scheme.IdealSheafData.support_antitone hle hzp'
    rwa [Scheme.IdealSheafData.support_comap] at this
  have himage : a ⟨_, hxV⟩ ∈ pullback.snd f b '' (I'.support : Set ↑(pullback f b)) :=
    ⟨q z, hzI, by rw [← hz, ← Scheme.Hom.comp_apply, hq₂, Scheme.Hom.comp_apply]⟩
  exact ha ((h T' b hb _ I'.support.isClosed).stableUnderSpecialization
    (((subtype_specializes_iff ⟨_, hxV⟩ ⟨y, hyV⟩).2 hxy).map a.continuous) himage)

/-! ### Base change along an immersion preserves closedness -/

/-- The base change of a closed map along a closed immersion is closed. -/
theorem isClosedMap_pullback_of_closedImmersion
    {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion g] (hf : IsClosedMap f) :
    IsClosedMap (pullback.snd f g) := by
  let p := pullback.fst f g
  let q := pullback.snd f g
  have : IsClosedImmersion p := inferInstance
  intro C hC
  apply g.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
  have hfun : (fun x ↦ g (q x)) = fun x ↦ f (p x) := by
    funext x
    exact congrArg (fun k : pullback f g ⟶ Z ↦ k x) pullback.condition.symm
  rw [Set.image_image, hfun, ← Set.image_image]
  exact hf _ (p.isClosedEmbedding.isClosedMap C hC)

/-- The restriction of a closed map to an open of the target is a closed map. -/
theorem isClosedMap_morphismRestrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (hf : IsClosedMap f) :
    IsClosedMap (f ∣_ U) := by
  rw [morphismRestrict_base]
  exact hf.restrictPreimage U.1

/-- The base change of a closed map along the inclusion of an open is closed. -/
theorem isClosedMap_pullback_of_openImmersion_inclusion
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (hf : IsClosedMap f) :
    IsClosedMap (pullback.snd f U.ι) := by
  rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict f U]
  exact (isClosedMap_morphismRestrict f U hf).comp (Scheme.Hom.isClosedMap _)

/-- The base change of a closed map along an open immersion is closed. -/
theorem isClosedMap_pullback_of_openImmersion
    {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion g] (hf : IsClosedMap f) :
    IsClosedMap (pullback.snd f g) := by
  let V := g.opensRange
  let e : Y ≅ V.toScheme :=
    IsOpenImmersion.isoOfRangeEq g V.ι (by simp [V])
  have hfac : e.hom ≫ V.ι = g :=
    IsOpenImmersion.isoOfRangeEq_hom_fac g V.ι (by simp [V])
  have hpaste : IsPullback
      (pullback.snd f g ≫ e.hom) (pullback.fst f g) V.ι f := by
    have hIso : IsPullback e.hom g V.ι (𝟙 Z) :=
      IsPullback.of_horiz_isIso ⟨by rw [hfac]; simp⟩
    exact (IsPullback.of_hasPullback f g).flip.paste_horiz hIso
  let hcan : IsPullback (pullback.snd f V.ι) (pullback.fst f V.ι) V.ι f :=
    (IsPullback.of_hasPullback f V.ι).flip
  have hcustom : IsClosedMap (pullback.snd f g ≫ e.hom) := by
    rw [← hpaste.isoIsPullback_hom_fst _ _ hcan]
    exact (isClosedMap_pullback_of_openImmersion_inclusion f V hf).comp
      (Scheme.Hom.isClosedMap _)
  convert e.inv.isClosedMap.comp hcustom using 1
  funext x
  simp

/-- A morphism that becomes a closed map after an isomorphism of its source is a closed map. -/
private theorem isClosedMap_of_inv_comp_eq {A B C : Scheme.{u}} (e : A ≅ B) (a : A ⟶ C)
    (b : B ⟶ C) (h : e.inv ≫ a = b) (ha : IsClosedMap a) : IsClosedMap b := by
  rw [← h]
  exact ha.comp (Scheme.Hom.isClosedMap e.inv)

/-- The base change along `h ≫ g` is closed if the base change along `h` of the base change along
`g` is. -/
theorem isClosedMap_pullback_comp
    {X Y Z W : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (h : W ⟶ Y)
    (hh : IsClosedMap (pullback.snd (pullback.snd f g) h)) :
    IsClosedMap (pullback.snd f (h ≫ g)) := by
  exact isClosedMap_of_inv_comp_eq (pullbackLeftPullbackSndIso f g h) _ _
    (pullbackLeftPullbackSndIso_inv_snd_snd f g h) hh

/-- The base change of a closed map along an immersion is closed. -/
theorem isClosedMap_pullback_of_immersion
    {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsImmersion g] (hf : IsClosedMap f) :
    IsClosedMap (pullback.snd f g) := by
  obtain ⟨W, g₁, g₂, hg₁, hg₂, rfl⟩ :=
    (IsImmersion.isImmersion_iff_exists (f := g)).mp inferInstance
  let : IsClosedImmersion g₁ := hg₁
  let : IsOpenImmersion g₂ := hg₂
  have h₁ := isClosedMap_pullback_of_openImmersion f g₂ hf
  have h₂ := isClosedMap_pullback_of_closedImmersion (pullback.snd f g₂) g₁ h₁
  exact isClosedMap_pullback_comp f g₂ g₁ h₂

/-! ### (3) ⇒ (2): from affine-space base changes to finitely presented base changes -/

/-- If `g : T ⟶ S` factors as an immersion into `𝔸(n; S)` followed by the projection, the base
change of `f` along `g` is closed if `𝔸(n; X) ⟶ 𝔸(n; S)` is. -/
theorem isClosedMap_pullback_of_affineSpaceImmersion
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (n : ℕ)
    (i : T ⟶ AffineSpace (ULift.{u} (Fin n)) S) [IsImmersion i]
    (hi : i ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = g)
    (hclosed : IsClosedMap (AffineSpace.map (ULift.{u} (Fin n)) f)) :
    IsClosedMap (pullback.snd f g) := by
  let fₙ := AffineSpace.map (ULift.{u} (Fin n)) f
  let pX := AffineSpace (ULift.{u} (Fin n)) X ↘ X
  let pS := AffineSpace (ULift.{u} (Fin n)) S ↘ S
  have htop : IsPullback (pullback.snd fₙ i) (pullback.fst fₙ i) i fₙ :=
    (IsPullback.of_hasPullback fₙ i).flip
  have hbottom : IsPullback fₙ pX pS f :=
    AffineSpace.isPullback_map f
  have hpaste : IsPullback (pullback.snd fₙ i)
      (pullback.fst fₙ i ≫ pX) g f := by
    rw [← hi]
    exact htop.paste_vert hbottom
  let hcan : IsPullback (pullback.snd f g) (pullback.fst f g) g f :=
    (IsPullback.of_hasPullback f g).flip
  exact isClosedMap_of_inv_comp_eq (hpaste.isoIsPullback _ _ hcan) _ _
    (hpaste.isoIsPullback_inv_fst _ _ hcan) (isClosedMap_pullback_of_immersion fₙ i hclosed)

/-- A ring map of finite type is the restriction to the constants of a surjection from a polynomial
ring in finitely many variables. -/
private theorem exists_surjective_mvPolynomial {R A : CommRingCat.{u}} (φ : R ⟶ A)
    (hφ : φ.hom.FiniteType) :
    ∃ (n : ℕ) (η : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) R) ⟶ A),
      Function.Surjective η ∧ CommRingCat.ofHom MvPolynomial.C ≫ η = φ := by
  algebraize [φ.hom]
  obtain ⟨n, p, hp⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp ‹_›
  let e := MvPolynomial.renameEquiv R (Equiv.ulift.{u, 0} (α := Fin n))
  refine ⟨n, CommRingCat.ofHom (p.comp e.toAlgHom).toRingHom, hp.comp e.surjective, ?_⟩
  ext r
  exact (p.comp e.toAlgHom).commutes r

/-- A morphism locally of finite presentation between affine schemes presents its source as a closed
subscheme of a finite-dimensional affine space over its target. -/
theorem exists_closedImmersion_affineSpace_of_lfp
    {T V : Scheme.{u}} (g : T ⟶ V) [IsAffine T] [IsAffine V]
    [LocallyOfFinitePresentation g] :
    ∃ n : ℕ, ∃ i : T ⟶ AffineSpace (ULift.{u} (Fin n)) V,
      IsClosedImmersion i ∧ i ≫ (AffineSpace (ULift.{u} (Fin n)) V ↘ V) = g := by
  obtain ⟨n, η, hη, hC⟩ := exists_surjective_mvPolynomial g.appTop (by
    rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
    exact g.finiteType_appLE (isAffineOpen_top V) (isAffineOpen_top T) (by simp))
  have : IsClosedImmersion (Spec.map η) := IsClosedImmersion.spec_of_surjective η hη
  have : IsIso (AffineSpace.map (ULift.{u} (Fin n)) V.isoSpec.inv) :=
    inferInstanceAs (IsIso ((AffineSpace.functor.obj (.op (ULift.{u} (Fin n)))).map V.isoSpec.inv))
  refine ⟨n, T.isoSpec.hom ≫ Spec.map η ≫ (AffineSpace.SpecIso _ Γ(V, ⊤)).inv ≫
    AffineSpace.map _ V.isoSpec.inv, inferInstance, ?_⟩
  simp only [Category.assoc, AffineSpace.map_over, AffineSpace.SpecIso_inv_over_assoc]
  rw [← Spec.map_comp_assoc, hC, Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The affine opens of `S'` contained in the inverse image of an affine open of `S` cover `S'`. -/
private theorem iSup_affineOpens_le_preimage_eq_top {S S' : Scheme.{u}} (g : S' ⟶ S) :
    ⨆ a : Σ V : S.affineOpens, {U : S'.affineOpens // U.1 ≤ g ⁻¹ᵁ V.1}, a.2.1.1 = ⊤ := by
  refine top_unique fun y _ ↦ ?_
  obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top S).symm ▸ TopologicalSpace.Opens.mem_top (g y))
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUV⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ g ⁻¹ᵁ V.1 from hV) (g ⁻¹ᵁ V.1).2
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, ⟨⟨U, hU⟩, hUV⟩⟩, hyU⟩

/-- If every affine-space base change of `f` is closed, then so is every base change along a
morphism locally of finite presentation. -/
theorem isClosedMap_pullbackSnd_of_forall_isClosedMap_affineSpaceMap
    {X S : Scheme.{u}} (f : X ⟶ S)
    (h : ∀ n : ℕ, IsClosedMap (AffineSpace.map (ULift.{u} (Fin n)) f))
    (S' : Scheme.{u}) (g : S' ⟶ S) [LocallyOfFinitePresentation g] :
    IsClosedMap (pullback.snd f g) := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := topologically @IsClosedMap) _
    (iSup_affineOpens_le_preimage_eq_top g)).2 fun ⟨V, U, hUV⟩ ↦ ?_
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  obtain ⟨n, i, _, hi⟩ := exists_closedImmersion_affineSpace_of_lfp (g.resLE V.1 U.1 hUV)
  have : IsOpenImmersion (AffineSpace.map (ULift.{u} (Fin n)) V.1.ι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (AffineSpace.isPullback_map V.1.ι).flip inferInstance
  have hlocal := isClosedMap_pullback_of_affineSpaceImmersion f (U.1.ι ≫ g) n
    (i ≫ AffineSpace.map _ V.1.ι)
    (by rw [Category.assoc, AffineSpace.map_over, reassoc_of% hi, Scheme.Hom.resLE_comp_ι]) (h n)
  let d := (pullbackLeftPullbackSndIso f g U.1.ι).symm ≪≫
    pullbackRestrictIsoRestrict (pullback.snd f g) U.1
  have hd : d.hom ≫ (pullback.snd f g ∣_ U.1) = pullback.snd f (U.1.ι ≫ g) := by
    rw [Iso.trans_hom, Category.assoc, pullbackRestrictIsoRestrict_hom_morphismRestrict,
      Iso.symm_hom, pullbackLeftPullbackSndIso_inv_snd_snd]
  exact isClosedMap_of_inv_comp_eq d _ (pullback.snd f g ∣_ U.1) (by simp [← hd]) hlocal

/-! ### The equivalence -/

/-- A quasi-compact morphism all of whose base changes along morphisms locally of finite
presentation are closed is universally closed. -/
theorem universallyClosed_of_forall_isClosedMap_pullbackSnd {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f]
    (h : ∀ (S' : Scheme.{u}) (g : S' ⟶ S),
      LocallyOfFinitePresentation g → IsClosedMap (pullback.snd f g)) :
    UniversallyClosed f := by
  refine ⟨fun X' S' i₁ i₂ f' hp ↦ ?_⟩
  rw [← hp.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback f i₂).flip]
  exact (baseChange_closed_of_lfp_closed f h i₂).comp (Scheme.Hom.isClosedMap _)

end DCAG.AlgebraicGeometry.AffineLimitApproximation
