/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/EtaleLocalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.MoreOnAlgebra.Etale.Height

/-!
# Properties of algebraic spaces defined by properties of schemes

Let `P` be a property of schemes that is local for the étale topology. An algebraic space has `P` if
it has a surjective étale atlas by a scheme with `P`.

## Main definitions

* `AlgebraicGeometry.Space.HasEtaleLocalProperty`: the property of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.exists_atlas_iff_forall_etale`: an algebraic space has `P` if and only if
  each étale scheme over it has `P`.
* `AlgebraicGeometry.Space.exists_atlas_iff_of_representable`: a scheme has `P` as an algebraic
  space if and only if it has `P`.

## References

* [Stacks Project, Tag 03E6](https://stacks.math.columbia.edu/tag/03E6)
* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
* [Stacks Project, Tag 0BBL](https://stacks.math.columbia.edu/tag/0BBL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

/-- If `Y` has the property `P` and `f : X ⟶ Y` is étale, then `X` has `P`. -/
private theorem property_of_etale_map {P : ObjectProperty Scheme.{u}}
    [P.IsLocal Scheme.etalePrecoverage] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : Etale f) (hY : P Y) : P X := by
  let Z : Bool → Scheme.{u} := fun | true => X | false => Y
  let g : ∀ i, Z i ⟶ Y := fun | true => f | false => 𝟙 Y
  have hcover : Presieve.ofArrows Z g ∈ Scheme.etalePrecoverage Y := by
    change Presieve.ofArrows Z g ∈ Scheme.precoverage (fun X Y f ↦ Etale f) Y
    rw [Scheme.ofArrows_mem_precoverage_iff (P := fun X Y f ↦ Etale f)]
    refine ⟨fun y ↦ ⟨false, y, rfl⟩, ?_⟩
    rintro (_ | _)
    · infer_instance
    · exact hf
  exact ObjectProperty.IsLocal.component (P := P) hcover f
    (Presieve.ofArrows.mk true) hY

/-- If `X` has the property `P` and `f : X ⟶ Y` is surjective and étale, then `Y` has `P`. -/
private theorem property_of_surjective_etale_map {P : ObjectProperty Scheme.{u}}
    [P.IsLocal Scheme.etalePrecoverage] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hs : Surjective f) (he : Etale f) (hX : P X) : P Y := by
  have hcover : Presieve.singleton f ∈ Scheme.etalePrecoverage Y := by
    change Presieve.singleton f ∈ Scheme.precoverage (fun X Y f ↦ Etale f) Y
    rw [Scheme.singleton_mem_precoverage_iff (P := fun X Y f ↦ Etale f)]
    exact ⟨hs.surj, he⟩
  apply ObjectProperty.of_presieve (P := P) hcover
  rintro Z g ⟨rfl⟩
  exact hX

/-- If `W` has the property `P` and is the fibre product of `U` and `V` over a presheaf, with `U`
surjective and étale over it, then `V` has `P`. -/
private theorem property_of_surjective_etale_presheaf_map {P : ObjectProperty Scheme.{u}}
    [P.IsLocal Scheme.etalePrecoverage] {C : Type v} [Category.{u} C] (T : C ⥤ Scheme.{u})
    {U V W : C} {A : Cᵒᵖ ⥤ Type u} {f : yoneda.obj U ⟶ A} {g : yoneda.obj V ⟶ A}
    (hfₛ : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) T).presheaf f)
    (hfₑ : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) T).presheaf f)
    (q : W ⟶ U) (r : W ⟶ V) (hpb : IsPullback (yoneda.map q) (yoneda.map r) f g)
    (hW : P (T.obj W)) : P (T.obj V) :=
  property_of_surjective_etale_map (T.map r) (hfₛ.property g _ r hpb) (hfₑ.property g _ r hpb) hW

/-- A relative property of morphisms of presheaves does not change under composition with an
isomorphism. -/
private theorem presheaf_postcompose_iso_iff
    (Q : MorphismProperty Scheme.{u}) {C : Type v} [Category.{u} C]
    (T : C ⥤ Scheme.{u})
    {A B D : Cᵒᵖ ⥤ Type u} (f : A ⟶ B) (e : B ≅ D) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage Q T)) f ↔
      (MorphismProperty.presheaf (MorphismProperty.inverseImage Q T)) (f ≫ e.hom) :=
  (MorphismProperty.presheaf (MorphismProperty.inverseImage Q T)).arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl A) e (by simp))

/-- An isomorphism of presheaves has each relative property that isomorphisms of schemes have. -/
private theorem presheaf_property_of_iso
    (Q : MorphismProperty Scheme.{u}) {C : Type v} [Category.{u} C]
    (T : C ⥤ Scheme.{u}) (hQiso : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso f → Q f)
    {A D : Cᵒᵖ ⥤ Type u} (e : A ≅ D) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage Q T)) e.hom := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda e.hom,
    fun _ _ _ _ snd hpb ↦ ?_⟩
  have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
  have : IsIso snd := Functor.FullyFaithful.isIso_of_isIso_map Yoneda.fullyFaithful snd
  exact hQiso (T.map snd) inferInstance

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
variable (P : ObjectProperty Scheme.{u}) [P.IsLocal Scheme.etalePrecoverage]

/-- **Stacks 03E6.** An algebraic space has the étale-local property `P` of schemes if it has a
surjective étale atlas by a scheme with `P`. -/
@[stacks 03E6]
abbrev HasEtaleLocalProperty : Prop :=
  ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ F),
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f ∧
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f ∧
    P ((BigFppfOver.toScheme B S hS).obj U)

/-- **Stacks 03E8.** An algebraic space has the étale-local property `P` if and only if each étale
scheme over it has `P`. -/
@[stacks 03E8 "equivalence of atlas conditions"]
theorem exists_atlas_iff_forall_etale (hF : IsAlgebraicSpace B S hS F) :
    HasEtaleLocalProperty B S hS F P ↔
    (∀ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ F),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) g →
      P ((BigFppfOver.toScheme B S hS).obj V)) := by
  let T := BigFppfOver.toScheme B S hS
  let _ : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  constructor
  · rintro ⟨U, f, hfₛ, hfₑ, hPU⟩ V g hgₑ
    have hgRep : yoneda.relativelyRepresentable g :=
      (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := F)).mp
        hF.diagonal_representable g
    let p := hgRep.fst f
    let q := hgRep.snd f
    have hpull := hgRep.isPullback f
    let r : hgRep.pullback f ⟶ V := yoneda.preimage p
    have hrMap : yoneda.map r = p := yoneda.map_preimage p
    exact property_of_surjective_etale_presheaf_map T hfₛ hfₑ q r
      (by simpa [hrMap] using hpull.flip)
      (property_of_etale_map (T.map q) (hgₑ.property f p q hpull) hPU)
  · intro h
    obtain ⟨U, f, hfₛ, hfₑ⟩ := hF.exists_atlas
    exact ⟨U, f, hfₛ, hfₑ, h U f hfₑ⟩

omit [P.IsLocal Scheme.etalePrecoverage] in
/-- A presheaf represented by a scheme with the property `P` has `P`. The property need not be
étale-local. -/
theorem hasEtaleLocalProperty_of_representable
    (X : BigFppfOver B S hS) (e : F ≅ yoneda.obj X)
    (hX : P ((BigFppfOver.toScheme B S hS).obj X)) :
    HasEtaleLocalProperty B S hS F P :=
  ⟨X, e.inv, presheaf_property_of_iso (@Surjective.{u}) _ (fun _ _ ↦ inferInstance) e.symm,
    presheaf_property_of_iso (@Etale.{u}) _ (fun _ _ ↦ inferInstance) e.symm, hX⟩

/-- **Stacks 03E8.** An algebraic space represented by a scheme has the étale-local property `P` if
and only if the scheme has it. -/
@[stacks 03E8 "representable case"]
theorem exists_atlas_iff_of_representable
    (X : BigFppfOver B S hS) (e : F ≅ yoneda.obj X) :
    HasEtaleLocalProperty B S hS F P ↔ P ((BigFppfOver.toScheme B S hS).obj X) := by
  let T := BigFppfOver.toScheme B S hS
  refine ⟨fun ⟨U, f, hfₛ, hfₑ, hPU⟩ ↦ ?_,
    hasEtaleLocalProperty_of_representable B S hS F P X e⟩
  let m : U ⟶ X := yoneda.preimage (f ≫ e.hom)
  have hm : yoneda.map m = f ≫ e.hom := yoneda.map_preimage (f ≫ e.hom)
  exact property_of_surjective_etale_presheaf_map T ((presheaf_postcompose_iso_iff _ T f e).mp hfₛ)
    ((presheaf_postcompose_iso_iff _ T f e).mp hfₑ) (𝟙 U) m
    (by simpa [hm] using IsPullback.of_id_fst (f := yoneda.map m)) hPU

end AlgebraicGeometry.Space

/-! ### Dimension of the local rings -/

add_to_stacks 0BBL "dimension" RingHom.Etale.ringKrullDim_localization_atPrime_eq

end
