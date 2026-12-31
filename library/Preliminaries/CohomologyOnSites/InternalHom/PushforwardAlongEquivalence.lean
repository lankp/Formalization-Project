/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SheafHomSiteEquivalence.lean and
SheafHomSiteEquivalenceHeterogeneous.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomPushforward
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallDerivedInternalHom
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence

/-!
# The derived internal Hom along an equivalence of ringed sites

Let `e : Y ≌ X` be an equivalence of ringed sites, continuous in both directions, with an
isomorphism `φ : O_Y ≅ e_* O_X`. Then `e_*` is an equivalence of the categories of modules, so it is
exact and preserves K-injective complexes, and `pushforwardDerivedSheafHomIso` applies to it. The
sites may lie in different universes; the derived internal Hom of an essentially small site is then
compared with that of a small one.

## Main definitions

* `AlgebraicGeometry.RingedSite.equivalenceDerivedSheafHomIso`: `e_*` of the derived internal Hom.
* `AlgebraicGeometry.RingedSite.pushforwardSheafHomComplexSmallIso`: `e_*` of the internal Hom
  complex of an essentially small site.
* `AlgebraicGeometry.RingedSite.pushforwardDerivedSheafHomSmallIso`: `e_*` of the derived internal
  Hom of an essentially small site.

## Main results

* `AlgebraicGeometry.RingedSite.preservesFiniteLimits_pushforward_of_equivalence`,
  `AlgebraicGeometry.RingedSite.preservesFiniteColimits_pushforward_of_equivalence`: `e_*` is exact.
* `AlgebraicGeometry.RingedSite.isKInjective_pushforward_of_equivalence`: `e_*` preserves
  K-injective complexes.

## References

* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.SheafOfModules.Tensor DerivedCategory Opposite
open DCAG.SheafOfModules.InternalHom (psiOfIso psiOfIso_counit psiOfIso_unit)

universe c d d' m u u' v v' w

namespace AlgebraicGeometry.RingedSite

section Equivalence

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (e : Y.C ≌ X.C)
  [e.functor.IsContinuous Y.J X.J] [e.inverse.IsContinuous X.J Y.J]
  (φ : ringSheaf Y.O ⟶
    (e.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj (ringSheaf X.O)) [IsIso φ]

/-- `e_*` is an equivalence of the categories of modules. -/
private def pushforwardEquivalence :
    SheafOfModules.{m} (ringSheaf X.O) ≌ SheafOfModules.{m} (ringSheaf Y.O) :=
  SheafOfModules.pushforwardPushforwardEquivalence e φ (psiOfIso e φ) (psiOfIso_counit e φ)
    (psiOfIso_unit e φ)

/-- `e_*` is left exact. -/
theorem preservesFiniteLimits_pushforward_of_equivalence :
    PreservesFiniteLimits (SheafOfModules.pushforward.{m} φ) :=
  inferInstanceAs (PreservesFiniteLimits (pushforwardEquivalence e φ).functor)

/-- `e_*` is right exact. -/
theorem preservesFiniteColimits_pushforward_of_equivalence :
    PreservesFiniteColimits (SheafOfModules.pushforward.{m} φ) :=
  inferInstanceAs (PreservesFiniteColimits (pushforwardEquivalence e φ).functor)

end Equivalence

section KInjective

variable {X : RingedSite.{c, u, u}} {Y : RingedSite.{u, u, u}} (e : Y.C ≌ X.C)
  [e.functor.IsContinuous Y.J X.J] [e.inverse.IsContinuous X.J Y.J]
  (φ : ringSheaf Y.O ⟶
    (e.functor.sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj (ringSheaf X.O)) [IsIso φ]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- `e_*` preserves K-injective complexes. -/
theorem isKInjective_pushforward_of_equivalence
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [I.IsKInjective] :
    ((pushforwardComplex e.functor φ).obj I).IsKInjective :=
  have : (pushforwardEquivalence.{u} e φ).inverse.Additive := ⟨by intros; rfl⟩
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact (SheafOfModules.pushforward.{u} φ)
    (pushforwardEquivalence e φ).inverse (pushforwardEquivalence e φ).symm.toAdjunction I

end KInjective

section SameUniverse

variable {X Y : RingedSite.{u, u, u}}
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (ringSheaf Y.O))] (e : Y.C ≌ X.C)
  [e.functor.IsContinuous Y.J X.J] [e.inverse.IsContinuous X.J Y.J]
  (φ : ringSheaf Y.O ⟶
    (e.functor.sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj (ringSheaf X.O)) [hφ : IsIso φ]
  [hlim : PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ)]
  [hcolim : PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ)]

/-- `e_* RSheafHom(K, L) ≅ RSheafHom(e_* K, e_* L)` for an equivalence `e` of ringed sites. -/
def equivalenceDerivedSheafHomIso
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj L) ≅
      ((derivedSheafHomBifunctor Y).obj
        (op ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj K))).obj
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj L) :=
  pushforwardDerivedSheafHomIso e.functor φ
    (fun I _ ↦ isKInjective_pushforward_of_equivalence e φ I) K L

/-- `equivalenceDerivedSheafHomIso` is natural in the second variable. -/
theorem equivalenceDerivedSheafHomIso_natural_right
    {K L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (g : L ⟶ L') :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map
        (((derivedSheafHomBifunctor X).obj (op K)).map g) ≫
        (equivalenceDerivedSheafHomIso e φ K L').hom =
      (equivalenceDerivedSheafHomIso e φ K L).hom ≫
        ((derivedSheafHomBifunctor Y).obj _).map
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map g) :=
  pushforwardDerivedSheafHomIso_natural_right e.functor φ _ g

end SameUniverse

section ULift

variable {X : RingedSite.{c, u, u}} {K : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
  {L : CochainComplex (SheafOfModules.{max c u} (ringSheaf X.O)) ℤ}
  (e : ((DCAG.SheafOfModules.moduleULift.{max c u} (ringSheaf X.O)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K ≅ L)

/-- If `L` is the complex `K` in a larger universe, then both have the same sections. -/
def sectionsEquivOfULiftIso (W : X.C) (n : ℤ) :
    (K.X n).val.obj (op W) ≃+ (L.X n).val.obj (op W) :=
  AddEquiv.ulift.symm.trans (((SheafOfModules.evaluation.{max c u} (ringSheaf X.O) (op W)).mapIso
    ((HomologicalComplex.eval _ _ n).mapIso e)).toLinearEquiv.toAddEquiv)

/-- `sectionsEquivOfULiftIso` is linear. -/
lemma sectionsEquivOfULiftIso_smul (W : X.C) (n : ℤ) (r : (ringSheaf X.O).obj.obj (op W))
    (s : (K.X n).val.obj (op W)) :
    sectionsEquivOfULiftIso e W n (r • s) = r • sectionsEquivOfULiftIso e W n s :=
  map_smul ((SheafOfModules.evaluation.{max c u} (ringSheaf X.O) (op W)).map (e.hom.f n)).hom r
    (ULift.up s)

/-- `sectionsEquivOfULiftIso` is compatible with restriction. -/
lemma sectionsEquivOfULiftIso_map {V W : X.C} (i : V ⟶ W) (n : ℤ)
    (s : (K.X n).val.obj (op W)) :
    sectionsEquivOfULiftIso e V n ((K.X n).val.map i.op s) =
      (L.X n).val.map i.op (sectionsEquivOfULiftIso e W n s) :=
  PresheafOfModules.naturality_apply (e.hom.f n).val i.op (ULift.up s)

/-- `sectionsEquivOfULiftIso` commutes with the differentials. -/
lemma sectionsEquivOfULiftIso_d (W : X.C) (n n' : ℤ) (s : (K.X n).val.obj (op W)) :
    sectionsEquivOfULiftIso e W n' ((K.d n n').val.app (op W) s) =
      (L.d n n').val.app (op W) (sectionsEquivOfULiftIso e W n s) :=
  (congrArg (fun z ↦ (SheafOfModules.Hom.val z).app (op W) (ULift.up s)) (e.hom.comm n n')).symm

end ULift

section EssentiallySmall

variable {X : RingedSite.{c, u, u}} {Y : RingedSite.{u, u, u}} [EssentiallySmall.{u} X.C]
  (F : Y.C ⥤ X.C) [F.IsContinuous Y.J X.J] [∀ W : Y.C, (Over.post (X := W) F).IsEquivalence]
  (φ : ringSheaf Y.O ⟶ (F.sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj (ringSheaf X.O))
  [IsIso φ] (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- `F_* SheafHom(A, B) ≅ SheafHom(F_* A, F_* B)` for an essentially small site `X`. -/
def pushforwardSheafHomComplexSmallIso :
    (pushforwardComplex F φ).obj (sheafHomComplexSmall X A B) ≅
      (sheafHomComplex Y ((pushforwardComplex F φ).obj A) ((pushforwardComplex F φ).obj B)).obj :=
  complexIsoOfSectionsEquiv Y
    (fun W n ↦ (sectionsEquivOfULiftIso (sheafHomComplexSmallIso X A B) (F.obj W) n).trans
      (pushforwardSectionsEquiv F φ A B W n))
    (fun W n r s ↦ (congrArg (pushforwardSectionsEquiv F φ A B W n)
      (sectionsEquivOfULiftIso_smul (sheafHomComplexSmallIso X A B) (F.obj W) n
        (φ.hom.app (op W) r) s)).trans (pushforwardSectionsEquiv_smul F φ A B W n r _))
    (fun i n s ↦ (congrArg (pushforwardSectionsEquiv F φ A B _ n)
      (sectionsEquivOfULiftIso_map (sheafHomComplexSmallIso X A B) (F.map i) n s)).trans
        (pushforwardSectionsEquiv_map F φ A B i n _))
    (fun W n n' s ↦ (congrArg (pushforwardSectionsEquiv F φ A B W n')
      (sectionsEquivOfULiftIso_d (sheafHomComplexSmallIso X A B) (F.obj W) n n' s)).trans
        (pushforwardSectionsEquiv_d F φ A B W n n' _))

end EssentiallySmall

section Derived

variable {X : RingedSite.{c, u, u}} {Y : RingedSite.{u, u, u}} [EssentiallySmall.{u} X.C]
  (e : Y.C ≌ X.C) [e.functor.IsContinuous Y.J X.J] [e.inverse.IsContinuous X.J Y.J]
  (φ : ringSheaf Y.O ⟶
    (e.functor.sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj (ringSheaf X.O)) [IsIso φ]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J AddCommGrpCat.{max c u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}]
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (ringSheaf Y.O))]
  [PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ)]
  [PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ)]

/-- `e_* RSheafHom(K, L) ≅ RSheafHom(e_* K, e_* L)` for an essentially small site `X`, given by the
complexes `SheafHom(A, I)` for a complex `A` that represents `K` and a K-injective one that
represents `L`. -/
def pushforwardDerivedSheafHomSmallIso
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj
        (((derivedSheafHomSmallBifunctor X).obj (op K)).obj L) ≅
      ((derivedSheafHomBifunctor Y).obj
        (op ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj K))).obj
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj L) :=
  let A := Q.objPreimage K
  let I := (kInjectiveResolutionSmall X).obj (Q.objPreimage L)
  let eI : Q.obj I ≅ L :=
    (asIso (Q.map ((kInjectiveAugmentationSmall X).app (Q.objPreimage L)))).symm ≪≫
      Q.objObjPreimageIso L
  have : I.IsKInjective := DCAG.Injectives.kInjectiveResolutionFunctor_obj_isKInjective _ _
  have := isKInjective_pushforward_of_equivalence e φ I
  ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso
      (((derivedSheafHomSmallBifunctor X).mapIso (Q.objObjPreimageIso K).op).app L ≪≫
        ((derivedSheafHomSmallBifunctor X).obj (op (Q.obj A))).mapIso eI.symm ≪≫
        derivedSheafHomSmallComparison X A I).symm).symm ≪≫
    Q.mapIso (pushforwardSheafHomComplexSmallIso e.functor φ A I) ≪≫
    (derivedSheafHomModelIso Y
      ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso (Q.objObjPreimageIso K))
      ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso eI)).symm

end Derived

end AlgebraicGeometry.RingedSite

end
