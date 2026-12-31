/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.Categories.Shift.AdjunctionMateCommShift
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.DerivedObjectSize
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.InducedCommShift
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.Injectives.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The quasi-coherent objects form a localizing subcategory

Let `C` be a category with the chaotic topology and `O` a presheaf of rings on `C` with derived base
change along its restriction maps. The subcategory `QC(O)` of `D(O)` is strictly full, saturated,
triangulated and closed under arbitrary direct sums.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.isQC_isClosedUnderIsomorphisms`: strict
  fullness.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.isQC_isSaturated`: saturation.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.isQC_isTriangulated`: it is triangulated.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.isQC_isClosedUnderColimitsOfShape`: closure
  under direct sums.

## References

* [Stacks Project, Tag 0GYW](https://stacks.math.columbia.edu/tag/0GYW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open ZeroObject
open DCAG.DerivedCategoryComparisons (isIso_app_of_retract
  isIso_app_isClosedUnderIsomorphisms isIso_app_isTriangulated
  localization_liftNatTrans_commShift)

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

attribute [local instance] HasDerivedCategory.standard

universe w u v r j q

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{r}}

/-! ### Nonzero summands of a coproduct -/

/-- In a preadditive category that is locally small in the universe `q`, a coproduct has a `q`-small
set of nonzero summands. -/
private lemma small_nonzero_support_of_isColimit
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [LocallySmall.{q} D] {J : Type j} {K : Discrete J ⥤ D}
    {s : Cocone K} (hs : IsColimit s) :
    Small.{q} {i : J // ¬ IsZero (K.obj ⟨i⟩)} := by
  classical
  let e (i : {i : J // ¬ IsZero (K.obj ⟨i⟩)}) : s.pt ⟶ s.pt :=
    hs.desc ⟨s.pt, Discrete.natTrans fun k ↦ if k.as = i.1 then s.ι.app k else 0⟩
  refine small_of_injective (f := e) fun i i' h ↦ ?_
  by_contra hne
  have h₀ : s.ι.app ⟨i.1⟩ = 0 := by
    have h₁ : s.ι.app ⟨i.1⟩ ≫ e i = s.ι.app ⟨i.1⟩ := by simp [e]
    have h₂ : s.ι.app ⟨i.1⟩ ≫ e i' = 0 := by simp [e, Subtype.val_injective.ne hne]
    rw [← h₁, h, h₂]
  let t : Cocone K := ⟨K.obj ⟨i.1⟩, Discrete.natTrans fun k ↦
    if hk : k.as = i.1 then eqToHom (congrArg K.obj (Discrete.ext hk)) else 0⟩
  have hid : s.ι.app ⟨i.1⟩ ≫ hs.desc t = 𝟙 (K.obj ⟨i.1⟩) := by simp [t]
  rw [h₀, zero_comp] at hid
  exact i.2 ((IsZero.iff_id_eq_zero _).2 hid.symm)

/-- A coproduct is the coproduct of its nonzero summands. -/
private noncomputable def isColimitNonzeroSummands {D : Type*} [Category* D] [HasZeroMorphisms D]
    {J : Type j} {K : Discrete J ⥤ D} {s : Cocone K} (hs : IsColimit s) :
    IsColimit (s.whisker (Discrete.functor fun i : {i : J // ¬ IsZero (K.obj ⟨i⟩)} ↦
      Discrete.mk i.1)) := by
  classical
  let extend (t : Cocone (Discrete.functor (fun i : {i : J // ¬ IsZero (K.obj ⟨i⟩)} ↦
      Discrete.mk i.1) ⋙ K)) : Cocone K := ⟨t.pt, Discrete.natTrans fun k ↦
    if h : ¬ IsZero (K.obj k) then t.ι.app ⟨k.as, h⟩ else 0⟩
  refine ⟨fun t ↦ hs.desc (extend t), fun t k ↦ ?_, fun t m hm ↦ hs.hom_ext fun k ↦ ?_⟩
  · refine (hs.fac (extend t) ⟨k.as.1⟩).trans ?_
    simp [extend, k.as.2]
  · by_cases h : IsZero (K.obj k)
    · exact h.eq_of_src _ _
    · rw [hs.fac]
      refine (hm ⟨k.as, h⟩).trans ?_
      simp [extend, h]

/-! ### Shift compatibility of the comparison map -/

variable (O) in
/-- The derived restriction map of `O` along `a`, as a natural transformation
`RΓ(V, -) ⟶ RΓ(U, -) ⋙ DRestrict a`. -/
private noncomputable abbrev restrictionMapNatTrans {U V : Cᵒᵖ} (a : V ⟶ U) :
    RGamma.{w} O V ⟶ RGamma.{w} O U ⋙ DRestrict.{w} O a :=
  restrictionD.{w} O a ≫ (RGammaRestrictIso.{w} O a).hom

variable (O) in
/-- The derived restriction transformation commutes with the shift. -/
private lemma restrictionD_commShift {U V : Cᵒᵖ} (a : V ⟶ U) :
    NatTrans.CommShift (restrictionD.{w} O a) ℤ := by
  let A := PresheafOfModules O
  let EvV := PresheafOfModules.evaluation.{max u v r w} O V
  let EvU := PresheafOfModules.evaluation.{max u v r w} O U ⋙
    ModuleCat.restrictScalars.{max u v r w} (O.map a).hom
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let α := (PresheafOfModules.restriction O a).mapHomologicalComplex
      (ComplexShape.up ℤ)
  let : NatTrans.CommShift α ℤ := by
    dsimp [α]
    infer_instance
  let : NatTrans.CommShift
      (Functor.whiskerRight α (DerivedCategory.Q (C := ModuleCat (O.obj V)))) ℤ := by
    infer_instance
  let : NatTrans.CommShift
      (Localization.Lifting.iso (DerivedCategory.Q (C := A)) W
        (EvV.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := ModuleCat (O.obj V))) EvV.mapDerivedCategory).hom ℤ := by
    change NatTrans.CommShift EvV.mapDerivedCategoryFactors.hom ℤ
    infer_instance
  let : NatTrans.CommShift
      (Localization.Lifting.iso (DerivedCategory.Q (C := A)) W
        (EvU.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := ModuleCat (O.obj V))) EvU.mapDerivedCategory).hom ℤ := by
    change NatTrans.CommShift EvU.mapDerivedCategoryFactors.hom ℤ
    infer_instance
  unfold restrictionD
  apply localization_liftNatTrans_commShift

variable (O) in
/-- The derived restriction of scalars commutes with the shift. -/
private noncomputable abbrev derivedRestrictionCommShift {U V : Cᵒᵖ} (a : V ⟶ U) :
    (DRestrict.{w} O a).CommShift ℤ := by
  dsimp [DRestrict]
  infer_instance

attribute [local instance] derivedRestrictionCommShift

variable (O) in
/-- The isomorphism by which `RΓ(U, -) ⋙ DRestrict a` extends the functor on complexes commutes with
the shift. -/
private lemma liftComp_iso_hom_commShift {U V : Cᵒᵖ} (a : V ⟶ U) :
    NatTrans.CommShift (liftComp.{w} O a).iso.hom ℤ := by
  let Ev := PresheafOfModules.evaluation.{max u v r w} O U
  let Res := ModuleCat.restrictScalars.{max u v r w} (O.map a).hom
  let : NatTrans.CommShift Ev.mapDerivedCategoryFactors.hom ℤ := inferInstance
  let : NatTrans.CommShift Res.mapDerivedCategoryFactors.hom ℤ := inferInstance
  change NatTrans.CommShift
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Ev.mapDerivedCategoryFactors (DRestrict.{w} O a) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Ev.mapHomologicalComplex (ComplexShape.up ℤ))
        Res.mapDerivedCategoryFactors ≪≫ (Functor.associator _ _ _).symm).hom ℤ
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

variable (O) in
/-- The isomorphism `RGammaRestrictIso` commutes with the shift. -/
private lemma RGammaRestrictIso_hom_commShift {U V : Cᵒᵖ} (a : V ⟶ U) :
    NatTrans.CommShift (RGammaRestrictIso.{w} O a).hom ℤ := by
  let EvU := PresheafOfModules.evaluation.{max u v r w} O U ⋙
    ModuleCat.restrictScalars.{max u v r w} (O.map a).hom
  let W := HomologicalComplex.quasiIso (PresheafOfModules O) (ComplexShape.up ℤ)
  let L := EvU.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  let : NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q W L
      (RGamma.{w} O U ⋙ DRestrict.{w} O a)).hom ℤ := liftComp_iso_hom_commShift.{w} O a
  let : NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q W L
      (RGammaRestrict.{w} O a)).hom ℤ := by
    change NatTrans.CommShift EvU.mapDerivedCategoryFactors.hom ℤ
    infer_instance
  change NatTrans.CommShift (Localization.liftNatTrans DerivedCategory.Q W L L
    (RGammaRestrict.{w} O a) (RGamma.{w} O U ⋙ DRestrict.{w} O a) (𝟙 _)) ℤ
  apply localization_liftNatTrans_commShift

variable (O) in
/-- The derived restriction map of `O` commutes with the shift. -/
private lemma restrictionMapNatTrans_commShift {U V : Cᵒᵖ} (a : V ⟶ U) :
    NatTrans.CommShift (restrictionMapNatTrans.{w} O a) ℤ := by
  let : NatTrans.CommShift (restrictionD.{w} O a) ℤ := restrictionD_commShift.{w} O a
  let : NatTrans.CommShift (RGammaRestrictIso.{w} O a).hom ℤ :=
    RGammaRestrictIso_hom_commShift.{w} O a
  exact NatTrans.CommShift.comp (A := ℤ) (restrictionD.{w} O a) (RGammaRestrictIso.{w} O a).hom

/-- Derived base change commutes with the shift. -/
private noncomputable abbrev derivedBaseChangeCommShift (bc : BaseChangeData.{w} O)
    {U V : Cᵒᵖ} (a : V ⟶ U) : (bc.baseChange a).CommShift ℤ :=
  (bc.baseChangeAdj a).leftAdjointCommShift ℤ

attribute [local instance] derivedBaseChangeCommShift

/-- The comparison transformation commutes with the shift. -/
private lemma comparisonNatTrans_commShift (bc : BaseChangeData.{w} O)
    {U V : Cᵒᵖ} (a : V ⟶ U) :
    NatTrans.CommShift (comparisonNatTrans.{w} bc a) ℤ := by
  let F := bc.baseChange a
  let G := DRestrict.{w} O a
  let H := RGamma.{w} O V
  let K := RGamma.{w} O U
  let adj := bc.baseChangeAdj a
  let τ := restrictionMapNatTrans.{w} O a
  let : G.CommShift ℤ := by
    dsimp [G, DRestrict]
    infer_instance
  let : F.CommShift ℤ := adj.leftAdjointCommShift ℤ
  let : adj.CommShift ℤ := adj.commShift_of_rightAdjoint ℤ
  let : H.CommShift ℤ := by
    dsimp [H, RGamma]
    infer_instance
  let : K.CommShift ℤ := by
    dsimp [K, RGamma]
    infer_instance
  let : NatTrans.CommShift τ ℤ := restrictionMapNatTrans_commShift.{w} O a
  exact Adjunction.natTrans_commShift_of_homEquiv_symm ℤ adj H K τ _ fun _ ↦ rfl

/-! ### Coproducts in derived categories -/

/-- The localization functor to the derived category of a Grothendieck abelian category
preserves direct sums, for any model of the derived category. -/
private lemma derivedCategoryQ_preservesCoproducts
    (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A]
    [IsGrothendieckAbelian.{q} A] (I : Type q) :
    PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := A)) := by
  let Q := DerivedCategory.Q (C := A)
  let : HasDerivedCategory A := HasDerivedCategory.standard A
  let Qs := DerivedCategory.Q (C := A)
  have : PreservesColimitsOfShape (Discrete I) Qs :=
    DCAG.Injectives.derivedCategoryQ_preservesCoproducts A I
  exact preservesColimitsOfShape_of_natIso
    (Localization.compUniqFunctor Qs Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))

/-- An exact functor which preserves `Discrete J`-colimits induces a functor on derived
categories which preserves them, provided both localization functors preserve them. -/
private theorem mapDerivedCategory_preservesDiscreteColimits
    {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    [Category B] [Abelian B] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (J : Type*) [HasColimitsOfShape (Discrete J) A]
    [HasColimitsOfShape (Discrete J) (DerivedCategory A)]
    [PreservesColimitsOfShape (Discrete J) F]
    [PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := A))]
    [PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := B))] :
    PreservesColimitsOfShape (Discrete J) F.mapDerivedCategory := by
  have : PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q (C := A) ⋙ F.mapDerivedCategory) :=
    (preservesColimitsOfShape_iff_of_natIso F.mapDerivedCategoryFactors).2 inferInstance
  exact CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp
    (DerivedCategory.Q (C := A)) F.mapDerivedCategory J

/-! ### The subcategory `QC(O)` -/

variable (bc : BaseChangeData.{w} O)

/-- [Stacks, Tag 0GYW], strict fullness: `QC(O)` is closed under isomorphisms. -/
@[stacks 0GYW "strictly full"]
instance isQC_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (IsQC.{w} bc) :=
  ⟨by
    intro K K' e hK
    change ∀ {U V : Cᵒᵖ} (a : V ⟶ U), IsIso (comparison.{w} bc a K')
    intro U V a
    have := hK a
    have : IsIso ((bc.baseChange a).map ((RGamma.{w} O V).map e.hom) ≫
        comparison.{w} bc a K') := by
      rw [comparison_naturality.{w} bc a e.hom]
      infer_instance
    exact IsIso.of_isIso_comp_left
      ((bc.baseChange a).map ((RGamma.{w} O V).map e.hom)) (comparison.{w} bc a K')⟩

/-- The objects of `QC(O)` are stable under retracts. -/
private lemma isQC_stableUnderRetracts :
    CategoryTheory.ObjectProperty.IsStableUnderRetracts (IsQC.{w} bc) := by
  refine ⟨fun {K K'} rt hK' ↦ ?_⟩
  change ∀ {U V : Cᵒᵖ} (a : V ⟶ U), IsIso (comparison.{w} bc a K)
  exact fun a ↦ isIso_app_of_retract (comparisonNatTrans.{w} bc a) rt (hK' a)

/-- [Stacks, Tag 0GYW], saturation: a direct summand of an object of `QC(O)` is in `QC(O)`. -/
@[stacks 0GYW "saturated"]
instance isQC_isSaturated : ObjectProperty.IsSaturated (IsQC.{w} bc) :=
  letI : CategoryTheory.ObjectProperty.IsStableUnderRetracts (IsQC.{w} bc) :=
    isQC_stableUnderRetracts.{w} bc
  ObjectProperty.IsSaturated.of_isStableUnderRetracts (IsQC.{w} bc)

/-- For each `a`, the objects at which the comparison map at `a` is invertible form a triangulated
subcategory of `D(O)`. -/
private lemma isIso_comparisonNatTrans_isTriangulated {U V : Cᵒᵖ} (a : V ⟶ U) :
    ObjectProperty.IsTriangulated (fun K ↦ IsIso ((comparisonNatTrans.{w} bc a).app K)) := by
  let F := RGamma.{w} O V ⋙ bc.baseChange a
  let G := RGamma.{w} O U
  let : F.CommShift ℤ := by dsimp [F]; infer_instance
  let : G.CommShift ℤ := by dsimp [G, RGamma]; infer_instance
  let : (bc.baseChangeAdj a).CommShift ℤ := (bc.baseChangeAdj a).commShift_of_rightAdjoint ℤ
  let : NatTrans.CommShift (comparisonNatTrans.{w} bc a) ℤ := comparisonNatTrans_commShift.{w} bc a
  let : (bc.baseChangeAdj a).IsTriangulated :=
    CategoryTheory.Adjunction.IsTriangulated.mk'' (bc.baseChangeAdj a)
  exact isIso_app_isTriangulated F G (comparisonNatTrans.{w} bc a)

/-- [Stacks, Tag 0GYW]: `QC(O)` is a triangulated subcategory of `D(O)`. -/
@[stacks 0GYW "triangulated"]
instance isQC_isTriangulated : ObjectProperty.IsTriangulated (IsQC.{w} bc) := by
  let P : ObjectProperty (DMod.{w} O) :=
    fun K ↦ ∀ {U V : Cᵒᵖ} (a : V ⟶ U), IsIso (comparison.{w} bc a K)
  change ObjectProperty.IsTriangulated P
  refine {
    exists_zero := ⟨0, isZero_zero _, fun a ↦ ?_⟩
    isStableUnderShiftBy := fun n ↦ ⟨fun K hK _ _ a ↦ ?_⟩
    ext₂' := fun T hT h₁ h₃ ↦ ⟨T.obj₂, fun a ↦ ?_, ⟨Iso.refl _⟩⟩ }
  all_goals
    have := isIso_comparisonNatTrans_isTriangulated.{w} bc a
    have := isIso_app_isClosedUnderIsomorphisms (comparisonNatTrans.{w} bc a)
  · simpa [comparisonNatTrans] using
      ObjectProperty.prop_of_isZero (fun K ↦ IsIso ((comparisonNatTrans.{w} bc a).app K))
        (isZero_zero _)
  · exact ObjectProperty.le_shift (P := fun K ↦ IsIso ((comparisonNatTrans.{w} bc a).app K)) n K
      (hK a)
  · exact ObjectProperty.ext_of_isTriangulatedClosed₂
      (fun K ↦ IsIso ((comparisonNatTrans.{w} bc a).app K)) T hT (h₁ a) (h₃ a)

/-- The derived sections over an object preserve small coproducts. -/
private lemma preservesCoproducts_RGamma (U : Cᵒᵖ) (I : Type (max u v r w)) :
    PreservesColimitsOfShape (Discrete I) (RGamma.{w} O U) := by
  have : IsGrothendieckAbelian.{max u v r w} (ModuleCat.{max u v r w} (O.obj U)) :=
    DCAG.EtaleCohomology.moduleCat_isGrothendieckAbelian.{r, max u v r w} (O.obj U)
  have : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q (C := PresheafOfModules.{max u v r w} O)) :=
    derivedCategoryQ_preservesCoproducts _ I
  exact mapDerivedCategory_preservesDiscreteColimits (PresheafOfModules.evaluation O U) I

/-- The comparison map at a small coproduct is an isomorphism if it is one at every summand. -/
private lemma isIso_comparison_of_isColimit {I : Type (max u v r w)} {K : Discrete I ⥤ DMod.{w} O}
    {s : Cocone K} (hs : IsColimit s) {U V : Cᵒᵖ} (a : V ⟶ U)
    (h : ∀ i, IsIso (comparison.{w} bc a (K.obj i))) : IsIso (comparison.{w} bc a s.pt) := by
  let η := comparisonNatTrans.{w} bc a
  have : HasColimit K := ⟨s, hs⟩
  have := preservesCoproducts_RGamma.{w} (O := O) V I
  have := preservesCoproducts_RGamma.{w} (O := O) U I
  have : (bc.baseChange a).IsLeftAdjoint := (bc.baseChangeAdj a).isLeftAdjoint
  have hcol : IsIso (η.app (colimit K)) :=
    DCAG.DerivedCategoryComparisons.isIso_app_colimit_of_preserves _ _ η K h
  exact (NatTrans.isIso_app_iff_of_iso η
    ((colimit.isColimit K).coconePointUniqueUpToIso hs)).1 hcol

/-- [Stacks, Tag 0GYW], direct sums: a direct sum of objects of `QC(O)`, over any index type, is in
`QC(O)`. -/
@[stacks 0GYW "arbitrary direct sums"]
instance isQC_isClosedUnderColimitsOfShape (J : Type j) :
    ObjectProperty.IsClosedUnderColimitsOfShape (IsQC.{w} bc) (Discrete J) := by
  refine ⟨fun X ⟨p⟩ U V a ↦ ?_⟩
  have : Small.{max u v r w} {i : J // ¬ IsZero (p.diag.obj ⟨i⟩)} :=
    small_nonzero_support_of_isColimit p.isColimit
  let e := Discrete.equivalence
    (equivShrink.{max u v r w} {i : J // ¬ IsZero (p.diag.obj ⟨i⟩)}).symm
  exact isIso_comparison_of_isColimit.{w} bc
    ((isColimitNonzeroSummands p.isColimit).whiskerEquivalence e) a fun _ ↦ p.prop_diag_obj _ a

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
