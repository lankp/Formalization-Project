/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/DerivedAdjunctionCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionCommShift

/-!
# The derived adjunction of a morphism of ringed topoi commutes with the shift

Let `f` be a morphism of ringed topoi. The adjunction `Lf^* ⊣ Rf_*` is compatible with the shifts of
the two derived categories.

## Main results

* `CochainComplex.KFlatBifunctor.kFlat_shift`: a shift of a K-flat complex is K-flat.
* `DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.isKFlat_isStableUnderShift`: the
  K-flat complexes with flat terms are stable under shifts.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction_commShift`: the adjunction is
  compatible with the shifts.

## Implementation notes

The unit of `Lf^* ⊣ Rf_*` is compared with a composite of transformations compatible with the shifts
on the K-flat complexes with flat terms. This suffices, since every object of the derived category
is the image of one.

## References

* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)

noncomputable section

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [HasZeroObject B] [HasBinaryBiproducts B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

omit [HasZeroObject B] [HasBinaryBiproducts B] in
/-- A shift of a complex that is K-flat for `F` is K-flat for `F`. -/
theorem kFlat_shift {K : CochainComplex B ℤ} (hK : KFlat F K) (n : ℤ) : KFlat F (K⟦n⟧) := by
  intro G hG
  have h := hK G hG
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at h ⊢
  refine (HomotopyCategory.subcategoryAcyclic D).prop_of_iso ?_
    ((HomotopyCategory.subcategoryAcyclic D).le_shift n _ h)
  exact ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).commShiftIso n).symm.app _ ≪≫
    (HomotopyCategory.quotient D (ComplexShape.up ℤ)).mapIso
      (CochainComplex.mapBifunctorShift₂Iso G K F n).symm

end CochainComplex.KFlatBifunctor

namespace CategoryTheory

/-- Let `ε : 𝟭 ⟶ L ⋙ R` be a transformation that is induced by `η : 𝟭 ⟶ G ⋙ F` through comparisons
`α : Q ⋙ L ⟶ G ⋙ Q'` and `β : F ⋙ Q ⟶ Q' ⋙ R`. If `η`, `α` and `β` commute with the shift, every
object is of the form `Q(M)`, and `α` is an isomorphism at these `M`, then `ε` commutes with the
shift. -/
private theorem NatTrans.commShift_of_fac {E C C' D D' : Type*} [Category* E] [Category* C]
    [Category* C'] [Category* D] [Category* D'] [HasShift E ℤ] [HasShift C ℤ] [HasShift C' ℤ]
    [HasShift D ℤ] [HasShift D' ℤ] (ι : E ⥤ C) {Q : C ⥤ D} {Q' : C' ⥤ D'} {G : C ⥤ C'} {F : C' ⥤ C}
    {L : D ⥤ D'} {R : D' ⥤ D} [ι.CommShift ℤ] [Q.CommShift ℤ] [Q'.CommShift ℤ] [G.CommShift ℤ]
    [F.CommShift ℤ] [L.CommShift ℤ] [R.CommShift ℤ] [(ι ⋙ Q).EssSurj]
    (η : 𝟭 C ⟶ G ⋙ F) (α : Q ⋙ L ⟶ G ⋙ Q') (β : F ⋙ Q ⟶ Q' ⋙ R) (ε : 𝟭 D ⟶ L ⋙ R)
    [NatTrans.CommShift η ℤ] [NatTrans.CommShift α ℤ] [NatTrans.CommShift β ℤ]
    (hα : ∀ M, IsIso (α.app (ι.obj M)))
    (h : ∀ M, ε.app (Q.obj M) ≫ R.map (α.app M) = Q.map (η.app M) ≫ β.app (G.obj M)) :
    NatTrans.CommShift ε ℤ := by
  let c := Functor.whiskerLeft ι (Functor.whiskerRight α R)
  have : ∀ M, IsIso (c.app M) := fun M ↦ inferInstanceAs (IsIso (R.map (α.app (ι.obj M))))
  have : IsIso c := NatIso.isIso_of_isIso_app _
  have : NatTrans.CommShift (inv c) ℤ := NatTrans.CommShift.of_isIso c ℤ
  refine NatTrans.commShift_of_whiskerLeft (ι ⋙ Q) _ (NatTrans.commShift_of_eq (θ :=
    (ι ⋙ Q).rightUnitor.hom ≫ Functor.whiskerLeft ι Q.leftUnitor.inv ≫
      Functor.whiskerLeft ι (Functor.whiskerRight η Q) ≫
      Functor.whiskerLeft ι (Functor.associator G F Q).hom ≫
      Functor.whiskerLeft ι (Functor.whiskerLeft G β) ≫
      Functor.whiskerLeft ι (Functor.associator G Q' R).inv ≫ inv c ≫
      Functor.whiskerLeft ι (Functor.associator Q L R).hom ≫
      (Functor.associator ι Q (L ⋙ R)).inv) ?_)
  ext M
  have := h (ι.obj M)
  simp [c, ← reassoc_of% this]

end CategoryTheory

universe v u w v' u' w'

namespace DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

variable {Y : RingedTopos.{v', u', w'}}
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [HasSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- The K-flat complexes with flat terms are stable under shifts. -/
instance isKFlat_isStableUnderShift : (IsKFlat (Y := Y)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun M hM ↦ by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
    have h : IsKFlat (Y := Y) ((HomotopyCategory.quotient _ (.up ℤ)).obj (K⟦n⟧)) :=
      ⟨CochainComplex.KFlatBifunctor.kFlat_shift _ hM.1 n, fun i ↦ hM.2 (i + n)⟩
    exact (congrArg (IsKFlat (Y := Y)) (Quotient.functor_obj_shift _ ℤ K n)).mpr h⟩

end DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open AlgebraicGeometry.RingedToposHom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  [IsGrothendieckAbelian.{w}
    (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)))]

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

/-- Every object of `D(𝒪')` is the image of a K-flat complex with flat terms. -/
instance essSurj_isKFlat_ι_comp_Qh :
    ((IsKFlat (Y := Y)).ι ⋙ DerivedCategory.Qh).EssSurj where
  mem_essImage Z := by
    obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Qh) Z
    obtain ⟨K, hK, s, hs⟩ := hasResolutions_isKFlat (Y := Y) M
    exact ⟨⟨K, hK⟩, ⟨Localization.isoOfHom DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ _) s hs ≪≫ e⟩⟩

/-- The unit of `Lf^* ⊣ Rf_*` commutes with the shift. -/
instance derivedAdjunction_unit_commShift (f : RingedToposHom X Y) :
    NatTrans.CommShift (derivedAdjunction f).unit ℤ :=
  have : NatTrans.CommShift (pullbackAdjPushforwardMapHomotopy f).unit ℤ :=
    Adjunction.commShift_mapHomotopyCategoryAdjunction_unit (pullbackAdjPushforwardModules f)
  NatTrans.commShift_of_fac (IsKFlat (Y := Y)).ι (pullbackAdjPushforwardMapHomotopy f).unit
    (derivedPullbackComparison f) (derivedPushforwardUnit f) _
    (fun M ↦ isIso_derivedPullbackComparison_app f IsKFlat (hasResolutions_isKFlat (Y := Y))
      (pullbackInvertsQuasiIso_isKFlat f) _ M.property)
    (derivedPullbackPushforwardAdjunction_unit_fac f (kFlatLeftDerivedPullback f))

/-- The adjunction `Lf^* ⊣ Rf_*` is compatible with the shifts of the derived categories. -/
instance derivedAdjunction_commShift (f : RingedToposHom X Y) :
    (derivedAdjunction f).CommShift ℤ :=
  Adjunction.CommShift.mk' _ _ inferInstance

end DCAG.Cohomology.DerivedPullbackOfToposHom
