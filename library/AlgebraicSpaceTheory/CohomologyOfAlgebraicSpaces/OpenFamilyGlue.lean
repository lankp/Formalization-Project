/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/OpenFamilyGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCoverGlue
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.UnionPreimageCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject

/-!
# Glueing morphisms along open coverings of schemes of the site

## Main results

* `AlgebraicGeometry.Space.glueYonedaHom_of_ofArrows_mem_topology`: morphisms to a sheaf on the
  members of an open covering that agree on overlaps glue uniquely.
* `AlgebraicGeometry.Space.glueHom_unionPreimageObj`: the case of the covering of `⋃ᵢ gᵢ⁻¹(W)` by
  the `gᵢ⁻¹(W)`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Family

variable {I : Type u} {U : I → BigFppfOver B S hS} {Z : BigFppfOver B S hS}

/-- The images of a family of morphisms to `Z`, as subfunctors of `Z`. -/
abbrev yonedaRangeFamily (j : ∀ i, U i ⟶ Z) :
    I → Subfunctor (yoneda.obj Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  fun i ↦ Subfunctor.range (yoneda.map (j i))

/-- The images of the members of a covering by open immersions form a Zariski covering. -/
theorem isZariskiCover_yonedaRangeFamily (j : ∀ i, U i ⟶ Z)
    (hj : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i)))
    (hcov : Sieve.ofArrows U j ∈ BigFppfOver.topology B S hS Z) :
    IsZariskiCover B S hS I (yonedaRangeFamily B S hS j) := by
  refine ⟨fun i ↦ isOpenSubspace_range_of_isOpenImmersion (U i) (yoneda.map (j i))
      (isOpenImmersion_yoneda_map B S hS (j i) (hj i)), ⟨fun {T} x ↦ ?_⟩⟩
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    ((BigFppfOver.topology B S hS).pullback_stable x hcov)
  rintro T' g hg
  obtain ⟨i, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  refine ⟨(Sigma.ι (fun i ↦ (yonedaRangeFamily B S hS j i).toFunctor) i).app (op T')
    ⟨g ≫ x, ⟨(a : T' ⟶ U i), ha.symm⟩⟩, ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (Sigma.ι_comp_desc (fun i ↦ (yonedaRangeFamily B S hS j i).ι) i) (op T')) _

/-- The member `U i` of a family of open immersions is isomorphic to its image. -/
def yonedaRangeFamilyIso (j : ∀ i, U i ⟶ Z)
    (hj : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i))) (i : I) :
    (yoneda.obj (U i) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ≅
      (yonedaRangeFamily B S hS j i).toFunctor :=
  rangeIsoOfIsOpenImmersion (U i) (yoneda.map (j i))
    (isOpenImmersion_yoneda_map B S hS (j i) (hj i))

/-- The isomorphism of `U i` with its image, followed by the inclusion, is `j i`. -/
theorem yonedaRangeFamilyIso_hom_comp_ι (j : ∀ i, U i ⟶ Z)
    (hj : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i))) (i : I) :
    (yonedaRangeFamilyIso B S hS j hj i).hom ≫ (yonedaRangeFamily B S hS j i).ι =
      yoneda.map (j i) :=
  Subfunctor.toRange_ι (yoneda.map (j i))

/-- A section of the image of `U i` is the corresponding section of `U i` followed by `j i`. -/
theorem val_eq_yonedaRangeFamilyIso_inv_app (j : ∀ i, U i ⟶ Z)
    (hj : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i))) (i : I) (T : (BigFppfOver B S hS)ᵒᵖ)
    (x : (yonedaRangeFamily B S hS j i).toFunctor.obj T) :
    x.val = (yonedaRangeFamilyIso B S hS j hj i).inv.app T x ≫ j i := by
  have hx : (yonedaRangeFamilyIso B S hS j hj i).hom.app T
      ((yonedaRangeFamilyIso B S hS j hj i).inv.app T x) = x := by
    rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, ConcreteCategory.id_apply]
  have h1 := Subfunctor.toRange_app_val (yoneda.map (j i))
    ((yonedaRangeFamilyIso B S hS j hj i).inv.app T x)
  rw [show Subfunctor.toRange (yoneda.map (j i)) =
    (yonedaRangeFamilyIso B S hS j hj i).hom from rfl, hx] at h1
  exact h1

/-- Let the open immersions `j i : U i ⟶ Z` cover `Z`, and let `Q` be a sheaf. Morphisms `φ i : U i
⟶ Q` that agree on overlaps come from a unique morphism `Z ⟶ Q`. -/
theorem glueYonedaHom_of_ofArrows_mem_topology (j : ∀ i, U i ⟶ Z)
    (hj : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i)))
    (hcov : Sieve.ofArrows U j ∈ BigFppfOver.topology B S hS Z)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hQ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Q)
    (φ : ∀ i, (yoneda.obj (U i) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ Q)
    (hφ : ∀ (T : BigFppfOver B S hS) (i i' : I) (a : T ⟶ U i) (a' : T ⟶ U i'),
      a ≫ j i = a' ≫ j i' → yoneda.map a ≫ φ i = yoneda.map a' ≫ φ i') :
    ∃! ψ : (yoneda.obj Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ Q,
      ∀ i, yoneda.map (j i) ≫ ψ = φ i := by
  have hcompat : ∀ (T : (BigFppfOver B S hS)ᵒᵖ) (i i' : I)
      (x : (yonedaRangeFamily B S hS j i).toFunctor.obj T)
      (y : (yonedaRangeFamily B S hS j i').toFunctor.obj T),
      (yonedaRangeFamily B S hS j i).ι.app T x = (yonedaRangeFamily B S hS j i').ι.app T y →
        ((yonedaRangeFamilyIso B S hS j hj i).inv ≫ φ i).app T x =
          ((yonedaRangeFamilyIso B S hS j hj i').inv ≫ φ i').app T y := by
    intro T i i' x y hxy
    obtain ⟨T⟩ := T
    have hxy' : (yonedaRangeFamilyIso B S hS j hj i).inv.app (op T) x ≫ j i =
        (yonedaRangeFamilyIso B S hS j hj i').inv.app (op T) y ≫ j i' := by
      rw [← val_eq_yonedaRangeFamilyIso_inv_app B S hS j hj i (op T) x,
        ← val_eq_yonedaRangeFamilyIso_inv_app B S hS j hj i' (op T) y]
      exact hxy
    have happ := congrArg
      (fun t : (yoneda.obj T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ Q ↦ t.app (op T) (𝟙 T))
      (hφ T i i' ((yonedaRangeFamilyIso B S hS j hj i).inv.app (op T) x)
        ((yonedaRangeFamilyIso B S hS j hj i').inv.app (op T) y) hxy')
    simpa [NatTrans.comp_app_apply] using happ
  obtain ⟨ψ, hψ, huniq⟩ := glueHom_of_isZariskiCover B S hS (yonedaRangeFamily B S hS j)
    (isZariskiCover_yonedaRangeFamily B S hS j hj hcov) hQ
    (fun i ↦ (yonedaRangeFamilyIso B S hS j hj i).inv ≫ φ i) hcompat
  refine ⟨ψ, fun i ↦ ?_, fun ψ' hψ' ↦ huniq ψ' fun i ↦ ?_⟩
  · rw [← yonedaRangeFamilyIso_hom_comp_ι B S hS j hj i, Category.assoc, hψ i,
      Iso.hom_inv_id_assoc]
  · refine ((yonedaRangeFamilyIso B S hS j hj i).cancel_iso_hom_left _ _).1 ?_
    rw [Iso.hom_inv_id_assoc, ← Category.assoc,
      yonedaRangeFamilyIso_hom_comp_ι B S hS j hj i, hψ' i]

end Family

section UnionPreimage

variable (Z : BigFppfOver B S hS) {Y : Scheme.{u}} {n : ℕ}
    (g : Fin n → (Z.left.obj ⟶ Y)) (W : Y.Opens)

/-- The opens `gᵢ⁻¹(W)`, indexed in the universe of the site. -/
def uliftPreimageObj (i : ULift.{u} (Fin n)) : BigFppfOver B S hS :=
  preimageObj B S hS Z g W i.down

/-- The inclusions of the `gᵢ⁻¹(W)` in their union, indexed in the universe of the site. -/
def uliftUnionPreimageIncl (i : ULift.{u} (Fin n)) :
    uliftPreimageObj B S hS Z g W i ⟶ unionPreimageObj B S hS Z g W :=
  unionPreimageIncl B S hS Z g W i.down

/-- The opens `gᵢ⁻¹(W)` cover their union. -/
theorem ofArrows_uliftUnionPreimageIncl_mem_topology :
    Sieve.ofArrows (uliftPreimageObj B S hS Z g W) (uliftUnionPreimageIncl B S hS Z g W) ∈
      BigFppfOver.topology B S hS (unionPreimageObj B S hS Z g W) := by
  refine BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS _
    (fun i ↦ isOpenImmersion_unionPreimageIncl B S hS Z g W i.down) fun x ↦ ?_
  obtain ⟨i, hi⟩ := (mem_unionPreimageOpens B S hS Z g W x.1).1 x.2
  refine ⟨⟨i⟩, ⟨⟨x.1, hi⟩, ?_⟩⟩
  rw [show (BigFppfOver.toScheme B S hS).map (uliftUnionPreimageIncl B S hS Z g W ⟨i⟩) =
    Z.left.obj.homOfLE (preimage_le_unionPreimageOpens B S hS Z g W i) from rfl]
  exact Subtype.ext (congrArg Subtype.val
    (Scheme.homOfLE_apply' (preimage_le_unionPreimageOpens B S hS Z g W i) x.1 hi))

/-- Morphisms from the `gᵢ⁻¹(W)` to an algebraic space that agree on overlaps come from a unique
morphism on their union. -/
theorem glueHom_unionPreimageObj {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (φ : ∀ i : ULift.{u} (Fin n),
      (yoneda.obj (uliftPreimageObj B S hS Z g W i) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X)
    (hφ : ∀ (T : BigFppfOver B S hS) (i i' : ULift.{u} (Fin n))
      (a : T ⟶ uliftPreimageObj B S hS Z g W i)
      (a' : T ⟶ uliftPreimageObj B S hS Z g W i'),
      a ≫ uliftUnionPreimageIncl B S hS Z g W i =
          a' ≫ uliftUnionPreimageIncl B S hS Z g W i' →
        yoneda.map a ≫ φ i = yoneda.map a' ≫ φ i') :
    ∃! ψ : (yoneda.obj (unionPreimageObj B S hS Z g W) :
        (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X,
      ∀ i, yoneda.map (uliftUnionPreimageIncl B S hS Z g W i) ≫ ψ = φ i :=
  glueYonedaHom_of_ofArrows_mem_topology B S hS (uliftUnionPreimageIncl B S hS Z g W)
    (fun i ↦ isOpenImmersion_unionPreimageIncl B S hS Z g W i.down)
    (ofArrows_uliftUnionPreimageIncl_mem_topology B S hS Z g W) hX.isSheaf φ hφ

end UnionPreimage

end AlgebraicGeometry.Space

end
