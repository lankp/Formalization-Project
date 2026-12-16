import FourierMukai.Scheme.AffineSupportedBaseM1

/-!
# Supported coproducts without a global large-coproduct instance

The proofs use only a presented ambient colimit.  A coreflective full
subcategory has the corresponding colimit, and its left-adjoint inclusion
preserves it; no global coproduct-existence hypothesis is needed.
-/

@[expose] public section

namespace RelativeFM.SupportedCoproductM1

open Dualizing (derivedPowerTorsionProperty PowerTorsionDerivedCategory)

open RelativeFM RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe w v u

noncomputable section

/-- A coreflective full subcategory is closed under every ambient colimit
which is actually presented. -/
theorem isClosedUnderColimitsOfShape_coreflective
    {C : Type u} [Category.{v} C] (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [Coreflective P.ι]
    (J : Type w) [Category.{w} J] :
    P.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    let D := P.lift p.diag p.prop_diag_obj
    let : HasColimit (D ⋙ P.ι) := p.hasColimit
    let : HasColimit D := hasColimit_of_coreflective D P.ι
    exact P.prop_of_iso (IsColimit.coconePointUniqueUpToIso
      (isColimitOfPreserves P.ι (colimit.isColimit D)) p.isColimit)
      (colimit D).property

/-- The unshifted-interval version of support closure under ambient coproduct
and extension. -/
lemma derivedPowerTorsionProperty_of_ambient_coprod_interval (A : Type u) [CommRing A]
    (I : Ideal A) (hI : I.FG) (GU : PowerTorsionDerivedCategory.{u, u} A I hI) (a
        b : ℤ) {X : AffineD A}
    (hX : Coprod (shiftInterval GU.obj a b) X) : derivedPowerTorsionProperty A I hI X := by
  let P := derivedPowerTorsionProperty A I hI
  let (J : Type (u + 1)) : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderColimitsOfShape_coreflective P (Discrete J)
  refine Coprod.le (Q := P) ?_ X hX
  rintro Y ⟨n, hn₀, hn₁, ⟨e⟩⟩
  exact P.prop_of_iso e.symm (P.le_shift (-n) GU.obj GU.property)

/-- Lift the coproduct closure of any ambient object property to its inverse
image in the supported category. -/
lemma supported_coprod_preimage_of_ambient (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)
    (P : ObjectProperty (AffineD A))
    (hPS : ∀ {Y : AffineD A}, Coprod P Y → derivedPowerTorsionProperty A I hI Y)
    {X : PowerTorsionDerivedCategory.{u, u} A I hI} (hX : Coprod P X.obj) :
    Coprod (P.inverseImage ((derivedPowerTorsionProperty A I hI).ι)) X := by
  let S := derivedPowerTorsionProperty A I hI
  let rep : ∀ {Y : AffineD A}, Coprod P Y → PowerTorsionDerivedCategory.{u, u} A I hI :=
    fun {Y} hY => ⟨Y, hPS hY⟩
  have main : ∀ {Y : AffineD A} (hY : Coprod P Y),
      Coprod (P.inverseImage S.ι) (rep hY) := by
    intro Y hY
    induction hY with
    | of_mem Y hY =>
        exact Coprod.of_mem _ hY
    | of_isoClosure e hY ih =>
        let e' : rep hY ≅ rep (Coprod.of_isoClosure e hY) :=
          S.fullyFaithfulι.preimageIso e
        exact Coprod.of_isoClosure e' ih
    | @of_colimitPresentation Y J pres hmem ih =>
        let D : Discrete J ⥤ PowerTorsionDerivedCategory.{u, u} A I hI :=
          S.lift pres.diag (fun j => (rep (hmem j)).property)
        let : HasColimit (D ⋙ S.ι) := pres.hasColimit
        let : HasColimit D := hasColimit_of_coreflective D S.ι
        let e : colimit D ≅ rep (Coprod.of_colimitPresentation pres hmem) :=
          S.fullyFaithfulι.preimageIso
            ((isColimitOfPreserves S.ι
              (colimit.isColimit D)).coconePointUniqueUpToIso pres.isColimit)
        apply Coprod.of_isoClosure e
        apply Coprod.of_colimitPresentation (ColimitPresentation.colimit D)
        intro j
        exact ih j
    | of_extension T hT h₁ h₃ ih₁ ih₃ =>
        let f₁ : rep h₁ ⟶ rep (Coprod.of_extension T hT h₁ h₃) :=
          S.fullyFaithfulι.preimage T.mor₁
        let f₂ : rep (Coprod.of_extension T hT h₁ h₃) ⟶ rep h₃ :=
          S.fullyFaithfulι.preimage T.mor₂
        let f₃ : rep h₃ ⟶ (rep h₁)⟦(1 : ℤ)⟧ :=
          S.fullyFaithfulι.preimage
            (T.mor₃ ≫ (S.ι.commShiftIso (1 : ℤ)).inv.app (rep h₁))
        let T' : Triangle (PowerTorsionDerivedCategory.{u, u} A I hI) := Triangle.mk f₁ f₂ f₃
        have hT' : T' ∈ distTriang (PowerTorsionDerivedCategory.{u, u} A I hI) := by
          change S.ι.mapTriangle.obj T' ∈ distTriang (AffineD A)
          dsimp [T', f₁, f₂, f₃, Functor.mapTriangle]
          with_unfolding_all
            change Triangle.mk T.mor₁ T.mor₂
              ((T.mor₃ ≫ (S.ι.commShiftIso (1 : ℤ)).inv.app (rep h₁)) ≫
                (S.ι.commShiftIso (1 : ℤ)).hom.app (rep h₁)) ∈
              distTriang (AffineD A)
          rw [Category.assoc, Iso.inv_hom_id_app]
          convert hT using 1
          cases T
          rename_i X₁ X₂ X₃ m₁ m₂ m₃
          change Triangle.mk m₁ m₂ (m₃ ≫ 𝟙 ((shiftFunctor (AffineD A) 1).obj X₁)) = _
          rw [Category.comp_id]
          rfl
        exact Coprod.of_extension T' hT' ih₁ ih₃
  let e : rep hX ≅ X := S.fullyFaithfulι.preimageIso (Iso.refl X.obj)
  exact Coprod.of_isoClosure e (main hX)

/-- Shift intervals are computed identically in the supported category and in
its ambient derived category. -/
lemma shiftInterval_inverseImage (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)
    (G : PowerTorsionDerivedCategory.{u, u} A I hI) (a b : ℤ) :
    (shiftInterval G.obj a b).inverseImage (derivedPowerTorsionProperty A I hI).ι =
      shiftInterval G a b := by
  let S := derivedPowerTorsionProperty A I hI
  ext X
  constructor
  · rintro ⟨k, hk₀, hk₁, ⟨e⟩⟩
    exact ⟨k, hk₀, hk₁, ⟨S.fullyFaithfulι.preimageIso
      (e ≪≫ (S.ι.commShiftIso (-k)).symm.app G)⟩⟩
  · rintro ⟨k, hk₀, hk₁, ⟨e⟩⟩
    exact ⟨k, hk₀, hk₁, ⟨S.ι.mapIso e ≪≫
      (S.ι.commShiftIso (-k)).app G⟩⟩

end

end RelativeFM.SupportedCoproductM1

#print axioms RelativeFM.SupportedCoproductM1.isClosedUnderColimitsOfShape_coreflective
#print axioms RelativeFM.SupportedCoproductM1.supported_coprod_preimage_of_ambient
#print axioms RelativeFM.SupportedCoproductM1.shiftInterval_inverseImage
