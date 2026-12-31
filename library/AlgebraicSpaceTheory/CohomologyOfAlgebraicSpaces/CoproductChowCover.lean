/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoproductChowCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductQuasiProjective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# A Chow cover from two proper morphisms

## Main results

* `AlgebraicGeometry.Space.isHQuasiProjective_coprod`: the disjoint union of two H-quasi-projective
  schemes of the site is H-quasi-projective.
* `AlgebraicGeometry.Space.hasChowSchemeCover_of_isProper_pair`: two proper morphisms from
  H-quasi-projective schemes that cover `X` together give a Chow cover of `X`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The coproduct of two objects of the site -/

/-- Two objects of the site as a family. -/
def coprodPairObj (X₁ X₂ : BigFppfOver B S hS) : ULift.{u} Bool → BigFppfOver B S hS
  | ⟨false⟩ => X₁
  | ⟨true⟩ => X₂

/-- The inclusions of two objects in their coproduct as a family. -/
def coprodPairIncl (X₁ X₂ : BigFppfOver B S hS) :
    ∀ b, coprodPairObj B S hS X₁ X₂ b ⟶ X₁ ⨿ X₂
  | ⟨false⟩ => coprod.inl
  | ⟨true⟩ => coprod.inr

/-- The coproduct of two objects of the site is the coproduct of the family of the two. -/
def isColimitCofanCoprodPair (X₁ X₂ : BigFppfOver B S hS) :
    IsColimit (Cofan.mk (X₁ ⨿ X₂) (coprodPairIncl B S hS X₁ X₂)) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ coprod.desc (s.inj ⟨false⟩) (s.inj ⟨true⟩)) ?_ ?_
  · rintro s ⟨_ | _⟩
    exacts [coprod.inl_desc _ _, coprod.inr_desc _ _]
  · exact fun s m hm ↦ coprod.hom_ext ((hm ⟨false⟩).trans (coprod.inl_desc _ _).symm)
      ((hm ⟨true⟩).trans (coprod.inr_desc _ _).symm)

/-! ### The underlying scheme -/

/-- The scheme underlying a coproduct in the site is the disjoint union of the underlying schemes.
-/
def coprodToSchemeIso (X₁ X₂ : BigFppfOver B S hS) :
    ((BigFppfOver.toScheme B S hS).obj X₁ ⨿ (BigFppfOver.toScheme B S hS).obj X₂) ≅
      (BigFppfOver.toScheme B S hS).obj (X₁ ⨿ X₂) :=
  (coprodIsCoprod _ _).coconePointUniqueUpToIso (isColimitBinaryCofanToSchemeMap X₁ X₂)

/-- The isomorphism is compatible with the first inclusions. -/
theorem coprodInl_comp_coprodToSchemeIso_hom (X₁ X₂ : BigFppfOver B S hS) :
    (coprod.inl : (BigFppfOver.toScheme B S hS).obj X₁ ⟶ _) ≫
        (coprodToSchemeIso B S hS X₁ X₂).hom
      = (BigFppfOver.toScheme B S hS).map (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (coprodIsCoprod _ _)
    (isColimitBinaryCofanToSchemeMap X₁ X₂) ⟨WalkingPair.left⟩

/-- The isomorphism is compatible with the second inclusions. -/
theorem coprodInr_comp_coprodToSchemeIso_hom (X₁ X₂ : BigFppfOver B S hS) :
    (coprod.inr : (BigFppfOver.toScheme B S hS).obj X₂ ⟶ _) ≫
        (coprodToSchemeIso B S hS X₁ X₂).hom
      = (BigFppfOver.toScheme B S hS).map (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (coprodIsCoprod _ _)
    (isColimitBinaryCofanToSchemeMap X₁ X₂) ⟨WalkingPair.right⟩

/-- The isomorphism is an isomorphism over `S`. -/
theorem coprodToSchemeIso_hom_comp_hom (X₁ X₂ : BigFppfOver B S hS) :
    (coprodToSchemeIso B S hS X₁ X₂).hom ≫
        B.inclusion.map (X₁ ⨿ X₂ : BigFppfOver B S hS).hom
      = coprod.desc (B.inclusion.map X₁.hom) (B.inclusion.map X₂.hom) := by
  refine coprod.hom_ext ?_ ?_
  · rw [← Category.assoc, coprodInl_comp_coprodToSchemeIso_hom, coprod.inl_desc,
      show (BigFppfOver.toScheme B S hS).map (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)
        = B.inclusion.map (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).left from rfl,
      ← Functor.map_comp, Over.w]
  · rw [← Category.assoc, coprodInr_comp_coprodToSchemeIso_hom, coprod.inr_desc,
      show (BigFppfOver.toScheme B S hS).map (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)
        = B.inclusion.map (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).left from rfl,
      ← Functor.map_comp, Over.w]

/-- The coproduct of two H-quasi-projective schemes of the site is H-quasi-projective. -/
theorem isHQuasiProjective_coprod (X₁ X₂ : BigFppfOver B S hS)
    (h₁ : IsHQuasiProjective (B.inclusion.map X₁.hom))
    (h₂ : IsHQuasiProjective (B.inclusion.map X₂.hom)) :
    IsHQuasiProjective (B.inclusion.map (X₁ ⨿ X₂ : BigFppfOver B S hS).hom) := by
  obtain ⟨n, i, _, _, hieq⟩ := isHQuasiProjective_coprodDesc h₁ h₂
  refine ⟨n, (coprodToSchemeIso B S hS X₁ X₂).inv ≫ i, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, hieq, ← coprodToSchemeIso_hom_comp_hom B S hS X₁ X₂,
    Iso.inv_hom_id_assoc]

/-! ### The Chow cover -/

/-- Two morphisms from schemes of the site to an algebraic space give a morphism from their
coproduct. -/
theorem exists_hom_coprod {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {X₁ X₂ : BigFppfOver B S hS} (p₁ : yoneda.obj X₁ ⟶ X) (p₂ : yoneda.obj X₂ ⟶ X) :
    ∃ h : yoneda.obj (X₁ ⨿ X₂) ⟶ X, yoneda.map coprod.inl ≫ h = p₁ ∧
      yoneda.map coprod.inr ≫ h = p₂ := by
  let J := BigFppfOver.topology B S hS
  let _ : J.Subcanonical := BigFppfOver.subcanonical_topology B S hS
  have hY := BigFppfOver.isColimitYonedaCofan B S hS (coprodPairObj B S hS X₁ X₂)
    (coprodPairIncl B S hS X₁ X₂) (isColimitCofanCoprodPair B S hS X₁ X₂)
  let tgt : ∀ b, J.yoneda.obj (coprodPairObj B S hS X₁ X₂ b) ⟶ ⟨X, hX.isSheaf⟩
    | ⟨false⟩ => ⟨p₁⟩
    | ⟨true⟩ => ⟨p₂⟩
  exact ⟨(Cofan.IsColimit.desc hY tgt).hom,
    congrArg (fun k : J.yoneda.obj (coprodPairObj B S hS X₁ X₂ ⟨false⟩) ⟶ ⟨X, hX.isSheaf⟩ ↦ k.hom)
      (Cofan.IsColimit.fac hY tgt ⟨false⟩),
    congrArg (fun k : J.yoneda.obj (coprodPairObj B S hS X₁ X₂ ⟨true⟩) ⟶ ⟨X, hX.isSheaf⟩ ↦ k.hom)
      (Cofan.IsColimit.fac hY tgt ⟨true⟩)⟩

/-- Two proper morphisms from H-quasi-projective schemes of the site to an algebraic space, whose
images cover it, give a Chow cover. -/
theorem hasChowSchemeCover_of_isProper_pair
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (X₁ X₂ : BigFppfOver B S hS) (p₁ : yoneda.obj X₁ ⟶ X) (p₂ : yoneda.obj X₂ ⟶ X)
    (hp₁ : IsProper B S hS p₁) (hp₂ : IsProper B S hS p₂)
    (hq₁ : IsHQuasiProjective (B.inclusion.map X₁.hom))
    (hq₂ : IsHQuasiProjective (B.inclusion.map X₂.hom))
    (hcov : ∀ x : points B S hS X,
      x ∈ Set.range (pointsMap B S hS (yoneda.obj X₁) p₁) ∪
        Set.range (pointsMap B S hS (yoneda.obj X₂) p₂)) :
    HasChowSchemeCover B S hS X := by
  obtain ⟨h, rfl, rfl⟩ := exists_hom_coprod B S hS hX p₁ p₂
  let _ := BigFppfOver.subcanonical_topology B S hS
  have hY := BigFppfOver.isColimitYonedaCofan B S hS (coprodPairObj B S hS X₁ X₂)
    (coprodPairIncl B S hS X₁ X₂) (isColimitCofanCoprodPair B S hS X₁ X₂)
  refine ⟨X₁ ⨿ X₂, h, isProper_of_isColimit_cofan B S hS _ hY
    (fun b ↦ isAlgebraicSpace_yoneda B S hS (coprodPairObj B S hS X₁ X₂ b))
    hX h ?_, fun x ↦ ?_,
    isHQuasiProjective_coprod B S hS X₁ X₂ hq₁ hq₂⟩
  · rintro ⟨_ | _⟩
    exacts [hp₁, hp₂]
  · obtain ⟨y, hy⟩ | ⟨y, hy⟩ := hcov x
    · exact ⟨_, (pointsMap_comp_apply B S hS _ h y).symm.trans hy⟩
    · exact ⟨_, (pointsMap_comp_apply B S hS _ h y).symm.trans hy⟩

end AlgebraicGeometry.Space

end
