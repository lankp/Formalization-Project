/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedLiftTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules,
docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleModulePullbackEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffineLiftStep
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback

/-!
# The supported lifting property of an étale morphism

An étale morphism `j : Z ⟶ Y` of algebraic spaces has the supported lifting property at a set `Zs`
of points of `Y` if each morphism `P ⟶ j^*G`, with `P` perfect and supported over `Zs` and `G` in
`D_QCoh(𝒪_Y)`, comes after adding `P[1]` from a morphism `Q ⟶ G` with `Q` perfect and supported on
`Zs`.

## Main definitions

* `AlgebraicGeometry.Space.SupportedLiftProperty`

## Main results

* `AlgebraicGeometry.Space.supportedLiftProperty_of_iso`: invariance under isomorphism.
* `AlgebraicGeometry.Space.supportedLiftProperty_representedOpen`: the property for a quasi-compact
  open of an affine represented algebraic space.

## References

* [Stacks Project, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

/-- The supported lifting property of an étale morphism `j : Z ⟶ Y` at a set `Zs` of points of `Y`:
for each perfect `P` on `Z` supported over `Zs`, each `G` in `D_QCoh(𝒪_Y)` and each `α : P ⟶ j^*G`
there are a perfect `Q` on `Y` supported on `Zs`, an isomorphism `c : P ⊕ P[1] ≅ j^*Q` and `b : Q ⟶
G` with `c ≫ j^*b = pr₁ ≫ α`. -/
def SupportedLiftProperty {Y Z : AlgebraicSpaces B S hS} (j : Z ⟶ Y) (hj : IsEtale B S hS j.hom)
    (Zs : Set (points B S hS Y.1)) : Prop :=
  ∀ (P : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)),
    (smallEtaleRingedSite B S hS Z.1 Z.2).IsPerfect P →
    CohomologySupportedOn B S hS Z.1 Z.2 (pointsMap B S hS Z.1 j.hom ⁻¹' Zs) P →
    ∀ (G : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)),
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) G →
    ∀ (α : P ⟶ (etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.obj G),
    ∃ Q : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2),
      (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect Q ∧
      CohomologySupportedOn B S hS Y.1 Y.2 Zs Q ∧
      ∃ (c : P ⊞ P⟦(1 : ℤ)⟧ ≅ (etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.obj Q)
        (b : Q ⟶ G),
        c.hom ≫ (etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.map b =
          biprod.fst ≫ α

/-- Let `g : Y ⟶ X` be étale.  If `E` is supported on `T`, then `E|_Y` is supported on the preimage
of `T`. -/
theorem cohomologySupportedOn_etaleModulePullback {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom) (T : Set (points B S hS X.1))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : CohomologySupportedOn B S hS X.1 X.2 T E) :
    CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 g.hom ⁻¹' T)
      ((etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategory.obj E) := fun i p hp ↦ by
  have hp' : p ∈ supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj
      ((etaleModulePullback.{u, u} B S hS g hg).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E))) :=
    (supportOfSheaf_eq_of_iso B S hS Y
      (((etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategoryHomologyIso i).app E)).le hp
  rw [supportOfSheaf_toSheaf_etaleModulePullback] at hp'
  exact hE i hp'

/-- Pullback of modules along an isomorphism is additive. -/
instance etaleModulePullbackEquivalence_functor_additive {Y Y' : AlgebraicSpaces B S hS}
    (e : Y ≅ Y') : (etaleModulePullbackEquivalence B S hS e).functor.Additive :=
  etaleModulePullback_additive B S hS e.hom (isEtale_of_isIso B S hS e.hom.hom)

/-- Pullback of modules along an isomorphism preserves finite limits. -/
instance etaleModulePullbackEquivalence_functor_preservesFiniteLimits
    {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    PreservesFiniteLimits (etaleModulePullbackEquivalence B S hS e).functor :=
  preservesFiniteLimits_etaleModulePullback B S hS e.hom (isEtale_of_isIso B S hS e.hom.hom)

/-- Pullback of modules along an isomorphism preserves finite colimits. -/
instance etaleModulePullbackEquivalence_functor_preservesFiniteColimits
    {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    PreservesFiniteColimits (etaleModulePullbackEquivalence B S hS e).functor :=
  preservesFiniteColimits_etaleModulePullback B S hS e.hom (isEtale_of_isIso B S hS e.hom.hom)

/-- Pullback of modules along the inverse of an isomorphism is additive. -/
instance etaleModulePullbackEquivalence_inverse_additive {Y Y' : AlgebraicSpaces B S hS}
    (e : Y ≅ Y') : (etaleModulePullbackEquivalence B S hS e).inverse.Additive :=
  etaleModulePullback_additive B S hS e.inv (isEtale_of_isIso B S hS e.inv.hom)

/-- Pullback of modules along the inverse of an isomorphism preserves finite limits. -/
instance etaleModulePullbackEquivalence_inverse_preservesFiniteLimits
    {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    PreservesFiniteLimits (etaleModulePullbackEquivalence B S hS e).inverse :=
  preservesFiniteLimits_etaleModulePullback B S hS e.inv (isEtale_of_isIso B S hS e.inv.hom)

/-- Pullback of modules along the inverse of an isomorphism preserves finite
colimits. -/
instance etaleModulePullbackEquivalence_inverse_preservesFiniteColimits
    {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    PreservesFiniteColimits (etaleModulePullbackEquivalence B S hS e).inverse :=
  preservesFiniteColimits_etaleModulePullback B S hS e.inv (isEtale_of_isIso B S hS e.inv.hom)

/-- The equivalence of derived categories given by an isomorphism of spaces is additive. -/
instance etaleModulePullbackEquivalence_mapDerivedCategory_functor_additive
    {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    (CategoryTheory.Equivalence.mapDerivedCategory
      (etaleModulePullbackEquivalence B S hS e)).functor.Additive :=
  inferInstanceAs ((etaleModulePullbackEquivalence B S hS e).functor.mapDerivedCategory).Additive

/-- The equivalence of derived categories given by an isomorphism of spaces commutes with shifts. -/
noncomputable instance etaleModulePullbackEquivalence_mapDerivedCategory_functor_commShift
    {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    (CategoryTheory.Equivalence.mapDerivedCategory
      (etaleModulePullbackEquivalence B S hS e)).functor.CommShift ℤ :=
  inferInstanceAs ((etaleModulePullbackEquivalence B S hS e).functor.mapDerivedCategory.CommShift ℤ)

/-- For a commutative square `eZ ≫ j' = j ≫ eY` with `eZ` and `eY` isomorphisms, restriction along
`j'` and then `eZ` is restriction along `eY` and then `j`, on derived categories. -/
private def etaleModulePullbackMapDerivedCategorySquareIso {Y Z Y' Z' : AlgebraicSpaces B S hS}
    (j : Z ⟶ Y) (hj : IsEtale B S hS j.hom) (j' : Z' ⟶ Y') (hj' : IsEtale B S hS j'.hom)
    (eZ : Z ≅ Z') (eY : Y ≅ Y') (hcomm : eZ.hom ≫ j' = j ≫ eY.hom) :
    (etaleModulePullback.{u, u} B S hS j' hj').mapDerivedCategory ⋙
        (etaleModulePullbackEquivalence B S hS eZ).functor.mapDerivedCategory ≅
      (etaleModulePullbackEquivalence B S hS eY).functor.mapDerivedCategory ⋙
        (etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory :=
  have hZ := isEtale_of_isIso B S hS eZ.hom.hom
  have hY := isEtale_of_isIso B S hS eY.hom.hom
  have hjj := isEtale_comp B S hS hj hY
  (Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS j' hj')
      (etaleModulePullbackEquivalence B S hS eZ).functor).symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (etaleModulePullbackCompIso B S hS eZ.hom j' hZ hj' (hcomm ▸ hjj) ≪≫
        etaleModulePullbackCongr B S hS (hcomm ▸ hjj) hjj hcomm ≪≫
        (etaleModulePullbackCompIso B S hS j eY.hom hj hY _).symm) ≪≫
    Functor.mapDerivedCategoryComp (etaleModulePullbackEquivalence B S hS eY).functor
      (etaleModulePullback.{u, u} B S hS j hj)

/-- Let `eZ ≫ j' = j ≫ eY` be a commutative square with `eZ : Z ≅ Z'` and `eY : Y ≅ Y'`.  If `P` in
`D(𝒪_Z)` is supported on the preimage of `T ⊆ |Y'|`, then so is its restriction to `Z'`. -/
private theorem cohomologySupportedOn_etaleModulePullback_inv {Y Z Y' Z' : AlgebraicSpaces B S hS}
    (j : Z ⟶ Y) (j' : Z' ⟶ Y') (eZ : Z ≅ Z') (eY : Y ≅ Y') (hcomm : eZ.hom ≫ j' = j ≫ eY.hom)
    (T : Set (points B S hS Y'.1)) (P : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (hP : CohomologySupportedOn B S hS Z.1 Z.2
      (pointsMap B S hS Z.1 j.hom ⁻¹' (pointsMap B S hS Y.1 eY.hom.hom ⁻¹' T)) P) :
    CohomologySupportedOn B S hS Z'.1 Z'.2 (pointsMap B S hS Z'.1 j'.hom ⁻¹' T)
      ((etaleModulePullback.{u, u} B S hS eZ.inv
        (isEtale_of_isIso B S hS eZ.inv.hom)).mapDerivedCategory.obj P) := by
  refine (cohomologySupportedOn_etaleModulePullback B S hS eZ.inv _ _ P hP).mono B S hS _ _
    fun p hp ↦ ?_
  simp only [Set.mem_preimage] at hp ⊢
  rw [show j' = eZ.inv ≫ j ≫ eY.hom by rw [← hcomm, Iso.inv_hom_id_assoc]]
  simpa only [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Function.comp_apply]
    using hp

/-- Let `eZ ≫ j' = j ≫ eY` with isomorphisms `eZ` and `eY`.  If `j'` has the supported lifting
property at `Zs'`, then `j` has it at the preimage of `Zs'`. -/
theorem supportedLiftProperty_of_iso {Y Z Y' Z' : AlgebraicSpaces B S hS} (j : Z ⟶ Y)
    (hj : IsEtale B S hS j.hom) (j' : Z' ⟶ Y') (hj' : IsEtale B S hS j'.hom)
    (eZ : Z ≅ Z') (eY : Y ≅ Y') (hcomm : eZ.hom ≫ j' = j ≫ eY.hom) (Zs' : Set (points B S hS Y'.1))
    (h : SupportedLiftProperty B S hS j' hj' Zs') :
    SupportedLiftProperty B S hS j hj (pointsMap B S hS Y.1 eY.hom.hom ⁻¹' Zs') := by
  intro P hP hPZ G hG α
  let EZ := CategoryTheory.Equivalence.mapDerivedCategory
    (etaleModulePullbackEquivalence B S hS eZ)
  let EY := CategoryTheory.Equivalence.mapDerivedCategory
    (etaleModulePullbackEquivalence B S hS eY)
  have hE := fun {A A' : AlgebraicSpaces B S hS} (e : A ⟶ A') [IsIso e] ↦
    isEtale_of_isIso B S hS e.hom
  let R₀ := (etaleModulePullback.{u, u} B S hS j' hj').mapDerivedCategory
  let R := (etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory
  let σ : R₀ ⋙ EZ.functor ≅ EY.functor ⋙ R :=
    etaleModulePullbackMapDerivedCategorySquareIso B S hS j hj j' hj' eZ eY hcomm
  let P₁ := EZ.inverse.obj P
  let G₁ := EY.inverse.obj G
  let eP : EZ.functor.obj P₁ ≅ P := EZ.counitIso.app P
  let eG : EY.functor.obj G₁ ≅ G := EY.counitIso.app G
  obtain ⟨α₁, hα₁⟩ := EZ.functor.map_surjective (X := P₁) (Y := R₀.obj G₁)
    (eP.hom ≫ α ≫ R.map eG.inv ≫ σ.inv.app G₁)
  have hP₁ : (smallEtaleRingedSite B S hS Z'.1 Z'.2).IsPerfect P₁ :=
    isPerfect_etaleModulePullback_standard B S hS eZ.inv (hE _) P hP
  have hP₁Z := cohomologySupportedOn_etaleModulePullback_inv B S hS j j' eZ eY hcomm Zs' P hPZ
  have hG₁ := derivedQuasicoherent_etaleModulePullback B S hS eY.inv (hE _) G hG
  obtain ⟨Q₁, hQ₁, hQ₁Z, c₀, b₀, hc₀⟩ := h P₁ hP₁ hP₁Z G₁ hG₁ α₁
  obtain ⟨c, hc⟩ := CategoryTheory.exists_biprod_shift_iso_comp_map_eq
    (hε' := etaleModulePullbackEquivalence_mapDerivedCategory_functor_commShift B S hS eZ)
    EY.functor EZ.functor R₀ R
    σ eP eG α α₁ hα₁ c₀ b₀ hc₀
  exact ⟨EY.functor.obj Q₁,
    isPerfect_etaleModulePullback_standard B S hS eY.hom (hE _) Q₁ hQ₁,
    cohomologySupportedOn_etaleModulePullback B S hS eY.hom (hE _) _ Q₁ hQ₁Z, c,
    EY.functor.map b₀ ≫ eG.hom, hc⟩

/-- Let `V₀` have affine underlying scheme, `O ⊆ V₀` be a quasi-compact open and `Z ⊆ V₀` closed
with quasi-compact complement.  Then `h_O ⟶ h_{V₀}` has the supported lifting property at `Z`. -/
theorem supportedLiftProperty_representedOpen (V₀ : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
    (O : ((BigFppfOver.toScheme B S hS).obj V₀).Opens)
    (hO : IsCompact (O : Set ((BigFppfOver.toScheme B S hS).obj V₀)))
    (Z : Set ((BigFppfOver.toScheme B S hS).obj V₀)) (hZ : IsClosed Z) (hZc : IsCompact Zᶜ) :
    SupportedLiftProperty B S hS (representedSpaceMap B S hS (openSiteObjectHom B S hS V₀ O))
      (isEtale_representedSpaceMap_openIncl B S hS V₀ O) ((pointsEquivScheme B S hS V₀) ⁻¹' Z) :=
  fun P hP hPZ G hG α ↦
    exists_represented_supported_lift_biprod_shift_hom B S hS V₀ O hO Z hZ hZc P hP hPZ G hG α

end AlgebraicGeometry.Space
