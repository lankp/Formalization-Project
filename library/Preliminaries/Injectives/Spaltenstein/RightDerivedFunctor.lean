/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/Spaltenstein/RightDerivedFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# Right derived functors on the unbounded derived category

Let `C` be a Grothendieck abelian category.

## Main definitions

* `DCAG.Injectives.KInjectiveResolution.kInjectiveLocalizerMorphism`: the inclusion of the
  K-injective complexes, as a morphism of localizers for the quasi-isomorphisms.
* `DCAG.Injectives.KInjectiveResolution.InvertsQuasiIsoOfIsKInjective`: a functor on complexes
  inverts the quasi-isomorphisms between K-injective complexes.

## Main results

* `DCAG.Injectives.KInjectiveResolution.isRightDerivabilityStructure_kInjective`: the inclusion of
  the K-injective complexes is a right derivability structure.
* `DCAG.Injectives.KInjectiveResolution.hasPointwiseRightDerivedFunctor_of_isKInjective`: a functor
  that inverts the quasi-isomorphisms between K-injective complexes has a right derived functor.
* `DCAG.Injectives.KInjectiveResolution.isRightDerivedFunctor_iff_isIso_app_of_isKInjective`,
  `DCAG.Injectives.KInjectiveResolution.isRightDerivedFunctor_of_isIso_app_quotient_isKInjective`: a
  functor on the derived category is the right derived functor if its unit is an isomorphism at the
  K-injective complexes.
* `KInjectiveResolution.hasPointwiseRightDerivedFunctor_mapHomologicalComplex_comp_Q`: an additive
  functor has a right derived functor on the unbounded derived category.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' v u v' u' v'' u''

namespace DCAG.Injectives.KInjectiveResolution

section

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The property of a complex to be K-injective. -/
def isKInjectiveProperty : ObjectProperty (CochainComplex C ℤ) :=
  fun K ↦ K.IsKInjective

/-- The full subcategory of K-injective complexes. -/
abbrev KInjectiveComplex : Type (max u v) := (isKInjectiveProperty C).FullSubcategory

/-- The inclusion of the K-injective complexes into all complexes, as a morphism of localizers for
the quasi-isomorphisms. -/
def kInjectiveLocalizerMorphism :
    LocalizerMorphism
      ((HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).inverseImage
        (isKInjectiveProperty C).ι)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) where
  functor := (isKInjectiveProperty C).ι
  map := le_refl _

/-- The functor of `kInjectiveLocalizerMorphism C` is full. -/
instance : (kInjectiveLocalizerMorphism C).functor.Full :=
  inferInstanceAs ((isKInjectiveProperty C).ι).Full

/-- The functor of `kInjectiveLocalizerMorphism C` is faithful. -/
instance : (kInjectiveLocalizerMorphism C).functor.Faithful :=
  inferInstanceAs ((isKInjectiveProperty C).ι).Faithful

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The functor of a functorial K-injective resolution, with values in the K-injective complexes. -/
def kInjectiveResolutionFunctor (NR : FunctorialKInjectiveResolution C) :
    CochainComplex C ℤ ⥤ KInjectiveComplex C :=
  (isKInjectiveProperty C).lift NR.functor NR.isKInjective

/-- The natural morphism from a complex to its K-injective resolution. -/
def kInjectiveResolutionUnit (NR : FunctorialKInjectiveResolution C) :
    Functor.id (CochainComplex C ℤ) ⟶
      kInjectiveResolutionFunctor NR ⋙ (kInjectiveLocalizerMorphism C).functor where
  app M := NR.inclusion.app M
  naturality _ _ f := NR.inclusion.naturality f

/-- The morphism from a complex to its K-injective resolution is a quasi-isomorphism. -/
lemma quasiIso_kInjectiveResolutionUnit_app (NR : FunctorialKInjectiveResolution C)
    (M : CochainComplex C ℤ) :
    HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
      ((kInjectiveResolutionUnit NR).app M) :=
  (HomologicalComplex.mem_quasiIso_iff _).2 (NR.quasiIso M)

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The inclusion of the K-injective complexes of a Grothendieck abelian category into all
complexes is a right derivability structure for the quasi-isomorphisms. -/
theorem isRightDerivabilityStructure_kInjective :
    (kInjectiveLocalizerMorphism C).IsRightDerivabilityStructure :=
  LocalizerMorphism.isRightDerivabilityStructure_of_functorial_resolutions _
    (kInjectiveResolutionUnit
      (exists_functorial_quasiIso_isKInjective C).some)
    (quasiIso_kInjectiveResolutionUnit_app _) rfl

end

section

variable {C : Type u} [Category.{v} C] [Abelian C] {H : Type u'} [Category.{v'} H]

/-- A functor on complexes inverts the quasi-isomorphisms between K-injective complexes. -/
def InvertsQuasiIsoOfIsKInjective (F : CochainComplex C ℤ ⥤ H) : Prop :=
  ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L),
    K.IsKInjective → L.IsKInjective → QuasiIso f → IsIso (F.map f)

variable {F : CochainComplex C ℤ ⥤ H} [IsGrothendieckAbelian.{w} C]

omit [IsGrothendieckAbelian.{w} C] in
/-- A functor that inverts the quasi-isomorphisms between K-injective complexes inverts the
morphisms of the localizer `kInjectiveLocalizerMorphism C`. -/
lemma derives_kInjectiveLocalizerMorphism (hF : InvertsQuasiIsoOfIsKInjective F) :
    (kInjectiveLocalizerMorphism C).Derives F := by
  intro K L f hf
  exact hF ((isKInjectiveProperty C).ι.map f) K.property L.property
    ((HomologicalComplex.mem_quasiIso_iff _).1 hf)

/-- A functor on the complexes of a Grothendieck abelian category that inverts the
quasi-isomorphisms between K-injective complexes has a pointwise right derived functor. -/
@[sga "4 XVII 4.1.2" "partial"]
theorem hasPointwiseRightDerivedFunctor_of_isKInjective
    (hF : InvertsQuasiIsoOfIsKInjective F) :
    F.HasPointwiseRightDerivedFunctor (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) :=
  have := isRightDerivabilityStructure_kInjective C
  (derives_kInjectiveLocalizerMorphism hF).hasPointwiseRightDerivedFunctor

variable {D : Type u''} [Category.{v''} D] (L : CochainComplex C ℤ ⥤ D)
  [L.IsLocalization (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]
  (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)

/-- Let `F` invert the quasi-isomorphisms between K-injective complexes. Then `(RF, α)` is the
right derived functor of `F` if and only if `α` is an isomorphism at every K-injective complex. -/
theorem isRightDerivedFunctor_iff_isIso_app_of_isKInjective
    (hF : InvertsQuasiIsoOfIsKInjective F) :
    RF.IsRightDerivedFunctor α (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ↔
      ∀ (K : CochainComplex C ℤ), K.IsKInjective → IsIso (α.app K) :=
  have := isRightDerivabilityStructure_kInjective C
  ((derives_kInjectiveLocalizerMorphism hF).isRightDerivedFunctor_iff_isIso α).trans
    ⟨fun h K hK ↦ h ⟨K, hK⟩, fun h K ↦ h K.obj K.property⟩

/-- The unit of the right derived functor is an isomorphism at every K-injective complex. -/
theorem isIso_app_of_isKInjective (hF : InvertsQuasiIsoOfIsKInjective F)
    [RF.IsRightDerivedFunctor α (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]
    (K : CochainComplex C ℤ) (hK : K.IsKInjective) : IsIso (α.app K) :=
  (isRightDerivedFunctor_iff_isIso_app_of_isKInjective L RF α hF).1 ‹_› K hK

end

section

variable {C : Type u} [Category.{v} C] [Abelian C] {A : Type u'} [Category.{v'} A] [Abelian A]

/-- An additive functor sends a quasi-isomorphism between K-injective complexes to a
quasi-isomorphism. -/
lemma quasiIso_mapHomologicalComplex_map_of_isKInjective (G : C ⥤ A) [G.Additive]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (hK : K.IsKInjective) (hL : L.IsKInjective)
    (hf : QuasiIso f) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 hf
  rw [← HomologicalComplex.mem_quasiIso_iff]
  exact homotopyEquivalences_le_quasiIso A (ComplexShape.up ℤ) _
    (G.mapHomotopyEquiv e).homotopyEquivalences_hom

variable [HasDerivedCategory.{w'} A] [IsGrothendieckAbelian.{w} C]

omit [IsGrothendieckAbelian.{w} C] in
/-- The functor from complexes to the derived category given by an additive functor inverts the
quasi-isomorphisms between K-injective complexes. -/
theorem invertsQuasiIso_mapHomologicalComplex_comp_Q (G : C ⥤ A) [G.Additive] :
    InvertsQuasiIsoOfIsKInjective
      (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) := by
  intro K L f hK hL hf
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (quasiIso_mapHomologicalComplex_map_of_isKInjective G f hK hL hf)

/-- An additive functor on a Grothendieck abelian category has a pointwise right derived functor
on the unbounded derived category. -/
@[sga "4 XVII 4.1.2" "partial"]
theorem hasPointwiseRightDerivedFunctor_mapHomologicalComplex_comp_Q
    (G : C ⥤ A) [G.Additive] :
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).HasPointwiseRightDerivedFunctor
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) :=
  hasPointwiseRightDerivedFunctor_of_isKInjective
    (invertsQuasiIso_mapHomologicalComplex_comp_Q G)

/-- An additive functor on a Grothendieck abelian category has a right derived functor on the
unbounded derived category. -/
@[sga "4 XVII 4.1.2" "partial"]
theorem hasRightDerivedFunctor_mapHomologicalComplex_comp_Q (G : C ⥤ A) [G.Additive] :
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) :=
  have := hasPointwiseRightDerivedFunctor_mapHomologicalComplex_comp_Q G
  inferInstance

end

/-! ### The criterion on the homotopy category -/

section HomotopyCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {H : Type u'} [Category.{v'} H]

/-- Suppose that every complex has a quasi-isomorphism to a K-injective complex. A natural
transformation of functors on the derived category is an isomorphism if it is one at every
K-injective complex. -/
theorem isIso_of_isIso_app_quotient_isKInjective
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    {R S : DerivedCategory A ⥤ H} (τ : R ⟶ S)
    (hτ : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      IsIso (τ.app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))) :
    IsIso τ := by
  have := Localization.essSurj DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
  refine (NatTrans.isIso_iff_isIso_app _).2 fun E ↦ ?_
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage DerivedCategory.Qh E
  refine (τ.isIso_app_iff_of_iso e).1 ?_
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨I, t, hI, ht⟩ := hA K
  have : IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map t)) :=
    Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff t).2 ht)
  exact (τ.isIso_app_iff_of_iso (asIso (DerivedCategory.Qh.map
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map t)))).2 (hτ I hI)

/-- Suppose that every complex has a quasi-isomorphism to a K-injective complex, and let `F` be a
functor on the homotopy category. Then `(R, α)` is the right derived functor of `F` if `α` is an
isomorphism at every K-injective complex. -/
theorem isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H)
    (R : DerivedCategory A ⥤ H) (α : F ⟶ DerivedCategory.Qh ⋙ R)
    (hα : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))) :
    R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  have h := F.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective hA
  have : F.HasPointwiseRightDerivedFunctor W := h.1
  have : F.HasRightDerivedFunctor W :=
    Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor F W
  refine (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (F.totalRightDerived DerivedCategory.Qh W)
    (F.totalRightDerivedUnit DerivedCategory.Qh W) W R α).2
    (isIso_of_isIso_app_quotient_isKInjective hA _ fun I hI ↦ ?_)
  have := h.2 DerivedCategory.Qh (F.totalRightDerived DerivedCategory.Qh W)
    (F.totalRightDerivedUnit DerivedCategory.Qh W) I hI
  have := hα I hI
  exact IsIso.of_isIso_fac_left (Functor.rightDerived_fac_app _
    (F.totalRightDerivedUnit DerivedCategory.Qh W) W R α _)

end HomotopyCategory

end DCAG.Injectives.KInjectiveResolution
