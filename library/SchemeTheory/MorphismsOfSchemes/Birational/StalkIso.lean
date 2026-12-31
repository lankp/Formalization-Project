/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/DenseOpenIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the local part of the file, with a
shorter proof.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtension
import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtensionFinitePresentation
import SchemeTheory.MorphismsOfSchemes.Valuative.LocalUniqueness

/-!
# Morphisms that are isomorphisms on a stalk

Let `f : X ⟶ Y` be a morphism of schemes such that `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` is an isomorphism. Under a
finiteness condition `f` is an open immersion on a neighbourhood of `x`.

## Main results

* `AlgebraicGeometry.eq_of_comp_eq_of_isIso_stalkMap`: a morphism from the spectrum of a local ring
  to `X` with closed point over `x` is determined by its composite with `f`.
* `AlgebraicGeometry.exists_isOpenImmersion_of_isIso_stalkMap`: the statement above.
* `AlgebraicGeometry.exists_open_iso_of_stalkIso`: schemes over `S` with isomorphic local rings at
  `x` and `y` have isomorphic neighbourhoods of `x` and `y`.

## References

* [Stacks Project, Tag 0BAC](https://stacks.math.columbia.edu/tag/0BAC)
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry

variable {S X Y : Scheme.{u}}

/-- Let `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` be an isomorphism. A morphism from the spectrum of a local ring to `X`
with closed point over `x` is determined by its composite with `f`. -/
theorem eq_of_comp_eq_of_isIso_stalkMap (f : X ⟶ Y) {x : X} [IsIso (f.stalkMap x)]
    {R : CommRingCat.{u}} [IsLocalRing R] {φ ψ : Spec R ⟶ X} (h : φ ≫ f = ψ ≫ f)
    (hφ : φ (closedPoint R) = x) (hψ : ψ (closedPoint R) = x) : φ = ψ := by
  have key (χ : Spec R ⟶ X) (hχ : χ (closedPoint R) = x) :
      ∃ α, Spec.map α ≫ X.fromSpecStalk x = χ := by
    subst hχ
    exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk χ⟩
  obtain ⟨α, rfl⟩ := key φ hφ
  obtain ⟨β, rfl⟩ := key ψ hψ
  have : Mono (X.fromSpecStalk x ≫ f) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    infer_instance
  exact congrArg (· ≫ X.fromSpecStalk x)
    ((cancel_mono (X.fromSpecStalk x ≫ f)).mp (by simpa only [Category.assoc] using h))

/-- Let `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` be an isomorphism and `f` locally of finite type. Two morphisms to `X`
that take `z` to `x` and have the same composite with `f` agree on a neighbourhood of `z`. -/
theorem exists_open_ι_comp_eq_of_isIso_stalkMap (f : X ⟶ Y) (hf : LocallyOfFiniteType f) {x : X}
    [IsIso (f.stalkMap x)] {Z : Scheme.{u}} {a b : Z ⟶ X} (h : a ≫ f = b ≫ f) (z : Z)
    (ha : a z = x) (hb : b z = x) : ∃ W : Z.Opens, z ∈ W ∧ W.ι ≫ a = W.ι ≫ b := by
  have hspec : Z.fromSpecStalk z ≫ a = Z.fromSpecStalk z ≫ b :=
    eq_of_comp_eq_of_isIso_stalkMap f (x := x) (by simp only [Category.assoc, h])
      ((Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg a Scheme.fromSpecStalk_closedPoint).trans ha))
      ((Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg b Scheme.fromSpecStalk_closedPoint).trans hb))
  have hstalk : a.stalkMap z = X.presheaf.stalkSpecializes
      (Inseparable.of_eq (ha.trans hb.symm).symm).specializes ≫ b.stalkMap z := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk _)]
    simpa [Scheme.SpecMap_stalkSpecializes_fromSpecStalk] using hspec
  exact exists_open_eq_of_stalkMap_eq (a ≫ f) f a b rfl h.symm z x ha hb hstalk (Or.inl hf)

/-- Let `f` be of finite type at a point `f x` where the germs are injective, or of finite
presentation. If `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` is an isomorphism, then `f` has a section through `x` over a
neighbourhood of `f x`. -/
private theorem exists_section_of_isIso_stalkMap (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (hf : (LocallyOfFiniteType f ∧ Y.IsGermInjectiveAt (f x)) ∨ LocallyOfFinitePresentation f) :
    ∃ (U : Y.Opens) (hU : f x ∈ U) (g : U.toScheme ⟶ X), g ≫ f = U.ι ∧ g ⟨f x, hU⟩ = x := by
  have hlocal : IsLocalHom (inv (f.stalkMap x)).hom := inferInstance
  have h : (inv (f.stalkMap x)).hom.comp ((f.stalkMap x).hom.comp
        (eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) (rfl : f x = f x)).symm).hom) =
      ((𝟙 Y : Y ⟶ Y).stalkMap (f x)).hom.comp
        (eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) (rfl : f x = f x)).symm).hom := by
    simp only [← CommRingCat.hom_comp, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id,
      Scheme.Hom.stalkMap_id]
    exact (RingHom.comp_id _).symm
  obtain ⟨U, hU, g, hg, hgx, -⟩ := hf.elim
    (fun hf ↦ exists_open_morphism_inducing_localHom_of_isGermInjectiveAt (𝟙 Y) f (f x) (f x) x
      rfl rfl _ hlocal h hf.1 hf.2)
    (exists_open_morphism_inducing_localHom_of_locallyOfFinitePresentation (𝟙 Y) f (f x) (f x) x
      rfl rfl _ hlocal h)
  exact ⟨U, hU, g, by simpa using hg, hgx⟩

/-- Let `f : X ⟶ Y` be a morphism such that `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` is an isomorphism. If `f` is
locally of finite presentation, or locally of finite type with injective germs at `f x`, then `f` is
an open immersion on a neighbourhood of `x`. -/
theorem exists_isOpenImmersion_of_isIso_stalkMap (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (hf : (LocallyOfFiniteType f ∧ Y.IsGermInjectiveAt (f x)) ∨ LocallyOfFinitePresentation f) :
    ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ f) := by
  obtain ⟨V, hV, g, hgf, hgx⟩ := exists_section_of_isIso_stalkMap f x hf
  let D : X.Opens := f ⁻¹ᵁ V
  let z : D.toScheme := ⟨x, hV⟩
  let k : D.toScheme ⟶ X := f.resLE V D le_rfl ≫ g
  have hk : D.ι ≫ f = k ≫ f := by rw [Category.assoc, hgf, Scheme.Hom.resLE_comp_ι]
  have hkz : k z = x := by
    refine (Scheme.Hom.comp_apply _ _ _).trans ((congrArg g ?_).trans hgx)
    exact Subtype.ext (f.coe_resLE_apply le_rfl z)
  obtain ⟨W, hzW, hW⟩ := exists_open_ι_comp_eq_of_isIso_stalkMap f (x := x)
    (hf.elim And.left fun _ ↦ inferInstance) hk z rfl hkz
  have : Mono g := by
    have : Mono (g ≫ f) := hgf ▸ inferInstance
    exact mono_of_mono g f
  have hq : IsOpenImmersion (W.ι ≫ f.resLE V D le_rfl) :=
    MorphismProperty.of_postcomp (W := @IsOpenImmersion) (W' := .monomorphisms Scheme) _ g ‹_›
      (by rw [Category.assoc, ← hW]; infer_instance)
  have hj : IsOpenImmersion ((W.ι ≫ D.ι) ≫ f) := by
    rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f (le_refl D), ← Category.assoc]
    infer_instance
  refine ⟨(W.ι ≫ D.ι).opensRange, ⟨⟨z, hzW⟩, rfl⟩, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
  infer_instance

/-- Let `X` and `Y` be locally of finite type over `S`, with injective germs at points `x` and `y`.
An isomorphism `𝒪_{Y,y} ≅ 𝒪_{X,x}` over `S` extends to an isomorphism over `S` between open
neighbourhoods of `x` and `y`. -/
theorem exists_open_iso_of_stalkIso (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sX]
    [LocallyOfFiniteType sY] {x : X} {y : Y} [X.IsGermInjectiveAt x] [Y.IsGermInjectiveAt y]
    (h : sX x = sY y) (φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x) [IsIso φ]
    (hφ : sY.stalkMap y ≫ φ =
      S.presheaf.stalkSpecializes (Inseparable.of_eq h).specializes ≫ sX.stalkMap x) :
    ∃ (U : X.Opens) (V : Y.Opens), x ∈ U ∧ y ∈ V ∧
      ∃ e : U.toScheme ≅ V.toScheme, e.hom ≫ V.ι ≫ sY = U.ι ≫ sX := by
  obtain ⟨U, hU, g, hg, hgS⟩ := spread_out_of_isGermInjective sX sY h φ hφ
  obtain ⟨hgx, hstalk⟩ := stalkMap_eq_of_specMap_comp_fromSpecStalk_eq φ inferInstance hU g hg
  subst hgx
  have : IsIso (g.stalkMap ⟨x, hU⟩) := by
    have : IsIso (g.stalkMap ⟨x, hU⟩ ≫ (U.stalkIso ⟨x, hU⟩).hom) := by
      convert ‹IsIso φ› using 1
      ext a
      simpa using congr($hstalk a)
    exact IsIso.of_isIso_comp_right _ (U.stalkIso ⟨x, hU⟩).hom
  have : LocallyOfFiniteType (g ≫ sY) := hgS ▸ inferInstance
  obtain ⟨W, hW, _⟩ := exists_isOpenImmersion_of_isIso_stalkMap g ⟨x, hU⟩
    (Or.inl ⟨locallyOfFiniteType_of_comp g sY, ‹_›⟩)
  refine ⟨(W.ι ≫ U.ι).opensRange, (W.ι ≫ g).opensRange, ⟨⟨_, hW⟩, rfl⟩, ⟨⟨_, hW⟩, rfl⟩,
    (W.ι ≫ U.ι).isoOpensRange.symm ≪≫ (W.ι ≫ g).isoOpensRange, ?_⟩
  rw [Iso.trans_hom, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc, Iso.symm_hom,
    Iso.inv_comp_eq, Scheme.Hom.isoOpensRange_hom_ι_assoc, Category.assoc, Category.assoc, hgS]

end AlgebraicGeometry

end
