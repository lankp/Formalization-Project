/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatFieldCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Flat covers of an algebraic space by the spectrum of a field

## Main results

* `AlgebraicGeometry.Space.isSurjective_of_fieldCover`,
  `AlgebraicGeometry.Space.isFlat_of_fieldCover`: if an algebraic space has a surjective flat
  morphism from the spectrum of a field, every morphism to it from the spectrum of a field is
  surjective and flat
* `AlgebraicGeometry.Space.subsingleton_points_yoneda_fieldSpec`: the spectrum of a field has one
  point
* `AlgebraicGeometry.Space.exists_fieldSpec_at_point`: every point of a scheme of the site is the
  image of the spectrum of a field of the site
* `AlgebraicGeometry.Space.presheaf_yoneda_map_of_inverseImage`: properties of morphisms of schemes
  pass to the morphisms of representable sheaves
* `RingHom.Flat.isField_of_isField`: a local ring with a flat local homomorphism to a field is a
  field
* `AlgebraicGeometry.flat_of_comp_of_weaklyEtale`, `AlgebraicGeometry.flat_of_isField_stalk`: two
  criteria for flatness

## References

* [Stacks Project, Tag 06QV](https://stacks.math.columbia.edu/tag/06QV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

/-! ### Commutative algebra: flat local homomorphisms to a field -/

/-- A local ring with a flat local homomorphism to a field is a field. -/
theorem RingHom.Flat.isField_of_isField {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [IsLocalRing C] {φ : A →+* C} (hφ : φ.Flat) (hloc : IsLocalHom φ)
    (hC : IsField C) : IsField A := by
  algebraize [φ]
  have := hloc
  have : Module.FaithfullyFlat A C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]
  intro x hx
  refine FaithfulSMul.algebraMap_injective A C ?_
  rw [map_zero]
  have hmem : φ x ∈ IsLocalRing.maximalIdeal C := fun hu ↦ hx (isUnit_of_map_unit φ x hu)
  rwa [IsLocalRing.isField_iff_maximalIdeal_eq.mp hC, Ideal.mem_bot] at hmem

namespace AlgebraicGeometry

/-! ### Scheme-level flatness criteria -/

/-- If `f ≫ g` is flat and `g` is weakly étale, then `f` is flat. -/
theorem flat_of_comp_of_weaklyEtale {X Y W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ W)
    (hfg : Flat (f ≫ g)) (hg : WeaklyEtale g) : Flat f :=
  (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    (fun _ _ _ hf ↦ hf.flat_diagonal)).of_postcomp f g hg hfg

/-- A morphism of schemes `X ⟶ Y` is flat if the local rings of `Y` at the image of `X` are fields.
-/
theorem flat_of_isField_stalk {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ x : X, IsField (Y.presheaf.stalk (f.base x))) : Flat f :=
  Flat.of_stalkMap f fun x ↦ RingHom.Flat.of_isField (h x) _

/-- The local ring of the spectrum of a field is a field. -/
theorem isField_stalk_Spec_field (K : Type u) [Field K] (x : Spec (CommRingCat.of K)) :
    IsField ((Spec (CommRingCat.of K)).presheaf.stalk x) := by
  have hfield : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    isField_of_isIntegral_of_subsingleton (Spec (CommRingCat.of K))
  let _ : Field Γ(Spec (CommRingCat.of K), ⊤) := hfield.toField
  let _ := (Spec (CommRingCat.of K)).presheaf.algebra_section_stalk
    (U := (⊤ : (Spec (CommRingCat.of K)).Opens)) ⟨x, trivial⟩
  have hloc := (isAffineOpen_top (Spec (CommRingCat.of K))).isLocalization_stalk ⟨x, trivial⟩
  have hbij : Function.Bijective
      (algebraMap Γ(Spec (CommRingCat.of K), ⊤)
        ((Spec (CommRingCat.of K)).presheaf.stalk x)) :=
    IsField.localization_map_bijective
      (M := Ideal.primeCompl ((isAffineOpen_top (Spec (CommRingCat.of K))).primeIdealOf
        ⟨x, trivial⟩).asIdeal)
      (fun h ↦ h (Ideal.zero_mem _)) hfield
  exact MulEquiv.isField hfield (RingEquiv.ofBijective _ hbij).symm.toMulEquiv

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Field-valued points of a scheme in the site -/

/-- Every point of a scheme of a big fppf site is the image of a morphism from the spectrum of a
field that is an object of the site. -/
theorem exists_fieldSpec_at_point {X : Scheme.{u}} (hX : B.Contains X) (x : X) :
    ∃ (K : Type u) (_ : Field K), ∃ _ : B.Contains (Spec (.of K)),
      ∃ ρ : Spec (.of K) ⟶ X, ∀ y, ρ.base y = x := by
  obtain ⟨W, hW, hxW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  have hR : (Spec (CommRingCat.of ↥Γ(X, W))).size < B.cutoff := by
    refine lt_of_le_of_lt ?_ hX
    rw [Scheme.size_Spec]
    exact max_le X.aleph0_le_size (X.mk_sections_le_size ⟨W, hW⟩)
  let _ := X.presheaf.algebra_section_stalk (U := W) ⟨x, hxW⟩
  have hloc := hW.isLocalization_stalk ⟨x, hxW⟩
  have hstalk : #↥(X.presheaf.stalk x) ≤ max ℵ₀ #↥Γ(X, W) :=
    Cardinal.mk_le_of_isLocalization (Ideal.primeCompl (hW.primeIdealOf ⟨x, hxW⟩).asIdeal)
      ↥(X.presheaf.stalk x)
  have hres : #↥(X.residueField x) ≤ #↥(X.presheaf.stalk x) :=
    Cardinal.mk_le_of_surjective (f := IsLocalRing.residue ↥(X.presheaf.stalk x))
      Ideal.Quotient.mk_surjective
  refine ⟨↥(X.residueField x), inferInstance,
    Scheme.size_Spec_lt_of_mk_le_max B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit hR
      (hres.trans hstalk), X.fromSpecResidueField x, fun y ↦ ?_⟩
  exact (Set.eq_singleton_iff_unique_mem.mp (X.range_fromSpecResidueField x)).2 _ ⟨y, rfl⟩

/-- Let `P` be a property of morphisms of schemes that is stable under base change, and `φ` a
morphism of the site whose morphism of schemes has `P`. The Yoneda image of `φ` has the property of
representable morphisms that `P` defines. -/
theorem presheaf_yoneda_map_of_inverseImage {P : MorphismProperty Scheme.{u}}
    (hP : P.IsStableUnderBaseChange) {U V : BigFppfOver B S hS} (φ : U ⟶ V)
    (hφ : P ((BigFppfOver.toScheme B S hS).map φ)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map φ) := by
  have : (P.inverseImage (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    ⟨fun hsq hg ↦ hP.of_isPullback (hsq.map (BigFppfOver.toScheme B S hS)) hg⟩
  exact MorphismProperty.relative_map hφ

/-! ### The point set of a field spectrum -/

/-- The sheaf represented by the spectrum of a field has at most one point. -/
theorem subsingleton_points_yoneda_fieldSpec (k : Type u) [Field k]
    (hk : B.Contains (Spec (.of k))) (b : Spec (.of k) ⟶ S) :
    Subsingleton (points B S hS (yoneda.obj (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using Quot.ind with | _ p => ?_
  induction y using Quot.ind with | _ q => ?_
  refine Quot.sound ?_
  have hp : p.value.left.hom ≫ b = p.toBase := congrArg (fun k ↦ k.hom) (Over.w p.value)
  have hq : q.value.left.hom ≫ b = q.toBase := congrArg (fun k ↦ k.hom) (Over.w q.value)
  obtain ⟨Ω, instΩ, hΩ, ca, cb, key⟩ :=
    exists_fieldSpec_common B (K := p.carrier) (L := q.carrier) (M := k)
      p.contained q.contained p.value.left.hom q.value.left.hom
  have hbase : cb ≫ q.toBase = ca ≫ p.toBase := by
    rw [← hp, ← hq, ← Category.assoc, ← Category.assoc, key]
  let σ : (Over.mk (⟨ca ≫ p.toBase⟩ : B.obj hΩ ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
      p.siteObject := Over.homMk (⟨ca⟩ : B.obj hΩ ⟶ B.obj p.contained) (by ext; rfl)
  let τ : (Over.mk (⟨ca ≫ p.toBase⟩ : B.obj hΩ ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
      q.siteObject := Over.homMk (⟨cb⟩ : B.obj hΩ ⟶ B.obj q.contained) (by ext; exact hbase)
  refine ⟨{ carrier := Ω, contained := hΩ, toBase := ca ≫ p.toBase
            value := σ ≫ p.value }, ⟨σ, rfl⟩, ⟨τ, ?_⟩⟩
  change τ ≫ q.value = σ ≫ p.value
  ext
  exact key.symm

/-! ### Morphisms from spectra of fields to a space covered by one -/

/-- If an algebraic space `Z` over `S` has a surjective morphism from the spectrum of a field, every
morphism to `Z` from the spectrum of a field is surjective ([Stacks, Tag 06QV]). -/
@[stacks 06QV "surjectivity"]
theorem isSurjective_of_fieldCover
    (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (k : Type u) [Field k] (hk : B.Contains (Spec (.of k)))
    (b : Spec (.of k) ⟶ S)
    (f : yoneda.obj (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)) ⟶ Z)
    (hsurj : IsSurjective B S hS f)
    (k' : Type u) [Field k'] (hk' : B.Contains (Spec (.of k')))
    (b' : Spec (.of k') ⟶ S)
    (g : yoneda.obj (Over.mk (⟨b'⟩ : B.obj hk' ⟶ B.obj hS)) ⟶ Z) :
    IsSurjective B S hS g := by
  have hsrc := subsingleton_points_yoneda_fieldSpec B S hS k hk b
  have hZ : Subsingleton (points B S hS Z) := Function.Surjective.subsingleton hsurj
  intro z
  exact ⟨FieldValuedPoint.class B S hS _
    { carrier := k', contained := hk', toBase := b'
      value := id (α := (Over.mk (⟨b'⟩ : B.obj hk' ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
        Over.mk (⟨b'⟩ : B.obj hk' ⟶ B.obj hS)) (𝟙 _) }, Subsingleton.elim _ _⟩

/-- A morphism of the site to the spectrum of a field is flat. -/
private theorem flat_map_to_fieldSpec (k : Type u) [Field k] (hk : B.Contains (Spec (.of k)))
    (b : Spec (.of k) ⟶ S) {T : BigFppfOver B S hS}
    (n : T ⟶ Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)) :
    Flat ((BigFppfOver.toScheme B S hS).map n) := by
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  have : IsIntegral ((BigFppfOver.toScheme B S hS).obj (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))) :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of k)))
  infer_instance

/-- Let `f : Spec k ⟶ Z` be surjective, and let `Spec κ ⟶ U` and `U ⟶ Z` be morphisms. Some
field-valued point of the site maps to `Spec κ` and to `Spec k` such that the two morphisms to `Z`
agree. -/
private theorem exists_common_extension {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (k : Type u) [Field k] (hk : B.Contains (Spec (.of k))) (b : Spec (.of k) ⟶ S)
    (f : yoneda.obj (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)) ⟶ Z) (hf : IsSurjective B S hS f)
    {κ : Type u} [Field κ] {hκ : B.Contains (Spec (.of κ))} {c : Spec (.of κ) ⟶ S}
    {U : BigFppfOver B S hS} (σ : Over.mk (⟨c⟩ : B.obj hκ ⟶ B.obj hS) ⟶ U) (a : yoneda.obj U ⟶ Z) :
    ∃ (r : FieldValuedPoint B S hS Z) (m : r.siteObject ⟶ Over.mk (⟨c⟩ : B.obj hκ ⟶ B.obj hS))
      (n : r.siteObject ⟶ Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)),
      yoneda.map (m ≫ σ) ≫ a = yoneda.map n ≫ f := by
  let p : FieldValuedPoint B S hS Z :=
    { carrier := κ, contained := hκ, toBase := c, value := yonedaEquiv (yoneda.map σ ≫ a) }
  obtain ⟨zq, hzq⟩ := hf (p.class B S hS Z)
  obtain ⟨q, rfl⟩ := Quot.exists_rep zq
  rw [pointsMap_class, FieldValuedPoint.class_eq_class_iff] at hzq
  obtain ⟨r, ⟨α, hα⟩, ⟨β, hβ⟩⟩ := hzq
  have key {T V : BigFppfOver B S hS} (m : T ⟶ V) (h : yoneda.obj V ⟶ Z) (l : r.siteObject ⟶ T) :
      yonedaEquiv (yoneda.map (l ≫ m) ≫ h) = Z.map l.op (yonedaEquiv (yoneda.map m ≫ h)) := by
    rw [Functor.map_comp, Category.assoc, yonedaEquiv_naturality]
  let n : q.siteObject ⟶ Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS) := q.value
  have hn : yonedaEquiv (yoneda.map n ≫ f) = (FieldValuedPoint.map B S hS _ f q).value :=
    (yonedaEquiv_comp _ _).trans (congrArg (f.app _) (yonedaEquiv_yoneda_map n))
  let l : r.siteObject ⟶ q.siteObject := α
  refine ⟨r, β, l ≫ n, yonedaEquiv.injective ((key σ a β).trans (hβ.trans (hα.symm.trans ?_)))⟩
  exact ((key n f l).trans (congrArg _ hn)).symm

/-- If an algebraic space `Z` over `S` has a surjective flat morphism from the spectrum of a field,
every morphism to `Z` from the spectrum of a field is flat ([Stacks, Tag 06QV]). -/
@[stacks 06QV "flatness"]
theorem isFlat_of_fieldCover
    (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (k : Type u) [Field k] (hk : B.Contains (Spec (.of k)))
    (b : Spec (.of k) ⟶ S)
    (f : yoneda.obj (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)) ⟶ Z)
    (hsurj : IsSurjective B S hS f)
    (hflat : IsFlat B S hS f)
    (k' : Type u) [Field k'] (hk' : B.Contains (Spec (.of k')))
    (b' : Spec (.of k') ⟶ S)
    (g : yoneda.obj (Over.mk (⟨b'⟩ : B.obj hk' ⟶ B.obj hS)) ⟶ Z) :
    IsFlat B S hS g := by
  intro U₀ V₀ a₀ b₀ h₀ ha₀ hb₀ hsq
  have hTetale : Etale ((BigFppfOver.toScheme B S hS).map (hb₀.rep.snd f)) := hb₀.property_snd f
  have hπ : Flat ((BigFppfOver.toScheme B S hS).map (hb₀.rep.fst' f)) :=
    hflat _ V₀ (yoneda.map (hb₀.rep.snd f)) b₀ (hb₀.rep.fst' f)
      (presheaf_yoneda_map_of_inverseImage B S hS Etale.etale_isStableUnderBaseChange _ hTetale)
      hb₀ (hb₀.rep.isPullback' f).w
  refine flat_of_isField_stalk _ fun u ↦ ?_
  obtain ⟨κ, _, hκ, ρ, hρ⟩ := exists_fieldSpec_at_point B U₀.left.2 u
  let σ : (Over.mk (⟨ρ ≫ U₀.hom.hom⟩ : B.obj hκ ⟶ B.obj hS) : BigFppfOver B S hS) ⟶ U₀ :=
    Over.homMk (⟨ρ⟩ : B.obj hκ ⟶ U₀.left) (by ext; rfl)
  obtain ⟨r, m, n, hmn⟩ := exists_common_extension B S hS k hk b f hsurj σ (a₀ ≫ g)
  have hi : yoneda.map (m ≫ σ ≫ h₀) ≫ b₀ = yoneda.map n ≫ f := by
    rw [← hmn, ← hsq]
    simp only [Functor.map_comp, Category.assoc]
  have hflat' : Flat ((BigFppfOver.toScheme B S hS).map (m ≫ σ ≫ h₀)) := by
    have := flat_map_to_fieldSpec B S hS k hk b n
    rw [← hb₀.rep.lift'_snd _ _ hi, Functor.map_comp] at this
    have := flat_of_comp_of_weaklyEtale _ _ this (etale_le_weaklyEtale _ _ _ hTetale)
    rw [← hb₀.rep.lift'_fst _ _ hi, Functor.map_comp]
    infer_instance
  let pt : (BigFppfOver.toScheme B S hS).obj r.siteObject :=
    Classical.arbitrary (Spec (CommRingCat.of r.carrier))
  have hbase : (BigFppfOver.toScheme B S hS).map (m ≫ σ ≫ h₀) pt =
      (BigFppfOver.toScheme B S hS).map h₀ u := by
    rw [Functor.map_comp, Functor.map_comp]
    exact congrArg ((BigFppfOver.toScheme B S hS).map h₀) (hρ _)
  exact hbase ▸ RingHom.Flat.isField_of_isField
    (Flat.stalkMap ((BigFppfOver.toScheme B S hS).map (m ≫ σ ≫ h₀)) pt) inferInstance
    (isField_stalk_Spec_field r.carrier pt)

end Space

end AlgebraicGeometry

end
