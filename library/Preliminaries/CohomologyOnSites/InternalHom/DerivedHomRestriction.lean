/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Comma.Over.PostEquivalence
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomPushforward
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# The derived internal Hom commutes with restriction to a slice

Let `(C, O)` be a ringed site and `U` an object of `C`. For `K` and `L` in `D(O)` there is an
isomorphism `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)`, natural in both variables. For complexes
it is the class of `SheafHom(A, B)|_U ≅ SheafHom(A|_U, B|_U)`, which does not change the values of
a local section.

## Main definitions

* `AlgebraicGeometry.RingedSite.sheafHomRestrictionComplexIso`: the isomorphism of complexes.
* `AlgebraicGeometry.RingedSite.derivedHomRestrictionIso`: the isomorphism in the derived category.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomRestrictionComplexIso_apply`: the isomorphism of complexes
  on local sections.
* `AlgebraicGeometry.RingedSite.derivedHomRestrictionIso_hom_comp_modelIso`: the isomorphism in the
  derived category is the class of the isomorphism of complexes.

## References

* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.SheafOfModules.Tensor DerivedCategory Opposite

universe m u v w

namespace AlgebraicGeometry.RingedSite

section Complexes

variable (X : RingedSite.{u, v, w}) (U : X.C)

/-- The forgetful functor from the site of `X/U` to the site of `X`. -/
def overForget : (X.over U).C ⥤ X.C := Over.forget U

instance : (overForget X U).IsContinuous (X.over U).J X.J :=
  inferInstanceAs ((Over.forget U).IsContinuous (X.J.over U) X.J)

instance (W : (X.over U).C) : (Over.post (X := W) (overForget X U)).IsEquivalence :=
  Over.isEquivalence_post_forget U W

/-- The structure sheaf of `X/U` is the restriction of the structure sheaf of `X`. -/
def overRingHom : ringSheaf (X.over U).O ⟶
    ((overForget X U).sheafPushforwardContinuous RingCat.{w} (X.over U).J X.J).obj
      (ringSheaf X.O) :=
  𝟙 ((ringSheaf X.O).over U)

instance : IsIso (overRingHom X U) := inferInstanceAs (IsIso (𝟙 ((ringSheaf X.O).over U)))

/-- `SheafHom(A, B)|_U ≅ SheafHom(A|_U, B|_U)`. -/
def sheafHomRestrictionComplexIso
    (A B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) :
    restrictComplex X (sheafHomComplex X A B).obj U ≅
      (sheafHomComplex (X.over U) (restrictComplex X A U) (restrictComplex X B U)).obj :=
  pushforwardSheafHomComplexIso (overForget X U) (overRingHom X U) A B

/-- `sheafHomRestrictionComplexIso` does not change the values of a local section. -/
@[stacks 08JB "restriction on local homogeneous cochains"]
theorem sheafHomRestrictionComplexIso_apply
    (A B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (V : (Over U)ᵒᵖ)
    (W : (Over V.unop)ᵒᵖ) (n p q : ℤ) (hpq : p + n = q)
    (s : ((sheafHomComplex X A B).obj.X n).val.obj (op V.unop.left))
    (x : ((restrictComplex (X.over U) (restrictComplex X A U) V.unop).X p).val.obj W) :
    (((AddCommGrpCat.Hom.hom (((sheafHomComplex (X.over U) (restrictComplex X A U)
        (restrictComplex X B U)).sectionsIso V.unop).hom.f n)
        (((sheafHomRestrictionComplexIso X U A B).hom.f n).val.app V s)).v p q hpq).val.app W x) =
      (((AddCommGrpCat.Hom.hom (((sheafHomComplex X A B).sectionsIso V.unop.left).hom.f n) s).v
        p q hpq).val.app (op (Over.mk W.unop.hom.left)) x) :=
  pushforwardSheafHomComplexIso_apply (overForget X U) (overRingHom X U)
    A B V.unop n p q hpq s W.unop.hom x

/-- `sheafHomRestrictionComplexIso` is natural in both variables. -/
lemma sheafHomRestrictionComplexIso_natural
    {A A' B B' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (f : A' ⟶ A) (g : B ⟶ B') :
    restrictComplexMap X U (homMap X f g) ≫ (sheafHomRestrictionComplexIso X U A' B').hom =
      (sheafHomRestrictionComplexIso X U A B).hom ≫
        homMap (X.over U) (restrictComplexMap X U f) (restrictComplexMap X U g) :=
  pushforwardSheafHomComplexIso_natural (overForget X U) (overRingHom X U) f g

end Complexes

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u}) (U : X.C)

instance : PreservesFiniteLimits (SheafOfModules.pushforward.{u} (overRingHom X U)) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U))

instance : PreservesFiniteColimits (SheafOfModules.pushforward.{u} (overRingHom X U)) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U))

/-- If a complex `A` represents `K`, then `A|_U` represents `K|_U`. -/
def restrictModelIso {K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} (eA : Q.obj A ≅ K) :
    Q.obj (restrictComplex X A U) ≅
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj K :=
  (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryModelIso eA

/-- `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)`. -/
@[stacks 08JB]
def derivedHomRestrictionIso (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj L) ≅
      ((derivedSheafHomBifunctor (X.over U)).obj
        (op ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj K))).obj
          ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj L) :=
  pushforwardDerivedSheafHomIso (overForget X U) (overRingHom X U)
    (fun I _ ↦ DCAG.Cohomology.Localization.isKInjective_over X.J (ringSheaf X.O) U I) K L

/-- For complexes `A` and `I` that represent `K` and `L`, with `I` K-injective,
`derivedHomRestrictionIso` is the class of `SheafHom(A, I)|_U ≅ SheafHom(A|_U, I|_U)`. -/
@[stacks 08JB "canonical model characterization"]
theorem derivedHomRestrictionIso_hom_comp_modelIso
    {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
    [CochainComplex.IsKInjective (show CochainComplex (SheafOfModules.{u}
      (ringSheaf (X.over U).O)) ℤ from restrictComplex X I U)]
    (eA : Q.obj A ≅ K) (eI : Q.obj I ≅ L) :
    (derivedHomRestrictionIso X U K L).hom ≫
        (derivedSheafHomModelIso (X.over U) (restrictModelIso X U eA)
          (restrictModelIso X U eI) : _ ≅ Q.obj (sheafHomComplex (X.over U) (restrictComplex X A U)
            (restrictComplex X I U)).obj).hom =
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
          (derivedSheafHomModelIso X eA eI).hom ≫
        (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.hom.app
          (sheafHomComplex X A I).obj ≫
        Q.map (sheafHomRestrictionComplexIso X U A I).hom :=
  have : ((pushforwardComplex (overForget X U) (overRingHom X U)).obj I).IsKInjective :=
    DCAG.Cohomology.Localization.isKInjective_over X.J (ringSheaf X.O) U I
  pushforwardDerivedSheafHomIso_hom_comp_modelIso (overForget X U) (overRingHom X U) _ eA eI

/-- `derivedHomRestrictionIso` is natural in the first variable. -/
theorem derivedHomRestrictionIso_natural_left
    {K K' L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (f : K' ⟶ K) :
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
        (((derivedSheafHomBifunctor X).map f.op).app L) ≫ (derivedHomRestrictionIso X U K' L).hom =
      (derivedHomRestrictionIso X U K L).hom ≫
        ((derivedSheafHomBifunctor (X.over U)).map
          ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map f).op).app _ :=
  pushforwardDerivedSheafHomIso_natural_left (overForget X U) (overRingHom X U) _ f

/-- `derivedHomRestrictionIso` is natural in the second variable. -/
theorem derivedHomRestrictionIso_natural_right
    {K L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (g : L ⟶ L') :
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
        (((derivedSheafHomBifunctor X).obj (op K)).map g) ≫
        (derivedHomRestrictionIso X U K L').hom =
      (derivedHomRestrictionIso X U K L).hom ≫
        ((derivedSheafHomBifunctor (X.over U)).obj _).map
          ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map g) :=
  pushforwardDerivedSheafHomIso_natural_right (overForget X U) (overRingHom X U) _ g

end AlgebraicGeometry.RingedSite

end
