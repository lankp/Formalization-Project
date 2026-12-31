/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/TwoIsoCoherenceOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHomAssoc
import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoIsoPullbackCoherence

/-!
# Derived pullbacks along 2-isomorphic morphisms of ringed topoi

A 2-isomorphism `f ≅ g` of morphisms of ringed topoi induces an isomorphism `Lf^* ≅ Lg^*` of the
derived pullbacks. It is functorial in the 2-isomorphism and compatible with the isomorphisms
`Lf^* ∘ Lg^* ≅ L(g ∘ f)^*`.

## Main definitions

* `derivedPullbackIsoOfTwoIso`: the isomorphism of derived pullbacks of a 2-isomorphism.

## Main results

* `derivedPullbackIsoOfTwoIso_trans`: it respects vertical composition.
* `derivedPullbackCompComparison_whiskerRight`, `derivedPullbackCompComparison_whiskerLeft`: the
  composition isomorphism is natural for a 2-isomorphism of either factor.
* `derivedPullbackCompComparison_assoc_associator`: the composition isomorphisms are associative.

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 04IC](https://stacks.math.columbia.edu/tag/04IC)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedBaseChangeComposition
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

universe v u w v' u' w' v'' u'' w'' v₃ u₃ w₃

namespace AlgebraicGeometry.RingedToposHom.TwoIso

variable {A : RingedTopos.{v, u, w}} {B : RingedTopos.{v', u', w'}}
  [A.J.HasSheafCompose (forget RingCat.{w})]
  [B.J.HasSheafCompose (forget RingCat.{w'})]
  [A.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- The 2-isomorphism of two equal morphisms of ringed topoi. -/
def ofEq {f g : RingedToposHom A B} (h : f = g) : TwoIso f g := by
  subst h
  exact refl f

/-- The 2-isomorphism of the equality `f = f` is the identity. -/
@[simp]
theorem ofEq_rfl (f : RingedToposHom A B) : ofEq (rfl : f = f) = refl f := rfl

/-- The 2-isomorphism of an equality is the transport along the equality of direct images. -/
theorem ofEq_e {f g : RingedToposHom A B} (p : f = g) :
    (ofEq p).e =
      eqToIso (congrArg (fun m : RingedToposHom A B => m.toToposHom.pushforward) p) := by
  subst p
  rfl

variable {C : RingedTopos.{v'', u'', w''}} {D : RingedTopos.{v₃, u₃, w₃}}
  [C.J.HasSheafCompose (forget RingCat.{w''})] [D.J.HasSheafCompose (forget RingCat.{w₃})]
  [C.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [D.J.HasSheafCompose (forget₂ CommRingCat.{w₃} RingCat.{w₃})]

/-- The associator 2-isomorphism is that of the equality `(h ∘ g) ∘ f = h ∘ (g ∘ f)`. -/
theorem associator_eq_ofEq (f : RingedToposHom A B) (g : RingedToposHom B C)
    (h : RingedToposHom C D) : associator f g h = ofEq (comp_assoc f g h) := by
  refine TwoIso.ext (Iso.ext (NatTrans.ext (funext fun X ↦ ?_)))
  exact NatTrans.congr_app (congrArg Iso.hom (ofEq_e (comp_assoc f g h))).symm X

variable [A.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [B.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

/-- The identity 2-isomorphism induces the identity of the direct images of sheaves of
modules. -/
@[simp]
theorem pushforwardModulesIso_refl (f : RingedToposHom A B) :
    (refl f).pushforwardModulesIso = Iso.refl (pushforwardModules f) := by
  refine Iso.ext (NatTrans.ext (funext fun F ↦ ?_))
  apply DCAG.Sheaves.RingedToposModules.hom_ext_moduleSheafFunctor
  rw [Iso.refl_hom, NatTrans.id_app]
  exact ((CategoryTheory.Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf B.O)).map_id
    ((pushforwardModules f).obj F)).symm

variable [HasWeakSheafify A.J AddCommGrpCat.{w}]
  [A.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The identity 2-isomorphism induces the identity of the pullbacks of sheaves of modules. -/
@[simp]
theorem pullbackModulesIso_refl (f : RingedToposHom A B) :
    (refl f).pullbackModulesIso = Iso.refl f.toModulesHom.pullbackModules := by
  ext1
  rw [pullbackModulesIso, pushforwardModulesIso_refl]
  have : (pullbackAdjPushforwardModules f).ofNatIsoRight (Iso.refl _) =
      pullbackAdjPushforwardModules f := by
    ext M
    simp [Adjunction.ofNatIsoRight]
  rw [this]
  exact Adjunction.leftAdjointUniq_refl _

end AlgebraicGeometry.RingedToposHom.TwoIso

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

noncomputable section

namespace DCAG.Cohomology.DerivedBaseChangeOfToposHom

section TwoIso

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasSheafify X.J (Type w)]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] [HasSheafify Y.J (Type w')]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- The isomorphism of the derived pullbacks along 2-isomorphic morphisms of ringed topoi. -/
def derivedPullbackIsoOfTwoIso {m₁ m₂ : RingedToposHom X Y} (s : RingedToposHom.TwoIso m₁ m₂) :
    derivedPullback m₁ ≅ derivedPullback m₂ :=
  Functor.leftDerivedNatIso (derivedPullback m₁) (derivedPullback m₂)
    (derivedPullbackComparison m₁) (derivedPullbackComparison m₂) (quasiIsoTarget (Y := Y))
    (Functor.isoWhiskerRight
      (DCAG.Homology.mapHomotopyCategoryIso s.pullbackModulesIso (ComplexShape.up ℤ))
      DerivedCategory.Qh)

/-- On a complex, `derivedPullbackIsoOfTwoIso` is compatible with the isomorphism of the
underived pullbacks. -/
theorem derivedPullbackIsoOfTwoIso_hom_fac {m₁ m₂ : RingedToposHom X Y}
    (s : RingedToposHom.TwoIso m₁ m₂)
    (P : HomotopyCategory (SheafOfModules.{w'}
      (SheafOfModules.Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ)) :
    (derivedPullbackIsoOfTwoIso s).hom.app (DerivedCategory.Qh.obj P) ≫
        (derivedPullbackComparison' m₂).app P =
      (derivedPullbackComparison' m₁).app P ≫
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory s.pullbackModulesIso.hom (ComplexShape.up ℤ)).app P) :=
  Functor.leftDerivedNatTrans_app _ _ _ _ (quasiIsoTarget (Y := Y)) _ P

/-- The isomorphism of a vertical composite of 2-isomorphisms is the composite of the two
isomorphisms. -/
theorem derivedPullbackIsoOfTwoIso_trans {m₁ m₂ m₃ : RingedToposHom X Y}
    (s : RingedToposHom.TwoIso m₁ m₂) (s' : RingedToposHom.TwoIso m₂ m₃) :
    derivedPullbackIsoOfTwoIso (s.trans s') =
      derivedPullbackIsoOfTwoIso s ≪≫ derivedPullbackIsoOfTwoIso s' := by
  have h : Functor.whiskerRight (NatTrans.mapHomotopyCategory
        (s.trans s').pullbackModulesIso.hom (ComplexShape.up ℤ)) DerivedCategory.Qh =
      Functor.whiskerRight (NatTrans.mapHomotopyCategory s.pullbackModulesIso.hom
          (ComplexShape.up ℤ)) DerivedCategory.Qh ≫
        Functor.whiskerRight (NatTrans.mapHomotopyCategory s'.pullbackModulesIso.hom
          (ComplexShape.up ℤ)) DerivedCategory.Qh := by
    rw [RingedToposHom.TwoIso.pullbackModulesIso_trans, Iso.trans_hom,
      NatTrans.mapHomotopyCategory_comp, Functor.whiskerRight_comp]
  exact Iso.ext ((congrArg (Functor.leftDerivedNatTrans (derivedPullback m₁) (derivedPullback m₃)
    (derivedPullbackComparison m₁) (derivedPullbackComparison m₃) (quasiIsoTarget (Y := Y)))
    h).trans (Functor.leftDerivedNatTrans_comp _ _ _ _ _ _ _ _ _).symm)

/-- The isomorphism of the 2-isomorphism of an equality is the transport along the equality of
derived pullbacks. -/
theorem derivedPullbackIsoOfTwoIso_ofEq_hom {m₁ m₂ : RingedToposHom X Y} (h : m₁ = m₂) :
    (derivedPullbackIsoOfTwoIso (RingedToposHom.TwoIso.ofEq h)).hom =
      eqToHom (congrArg (fun m : RingedToposHom X Y ↦ derivedPullback m) h) := by
  subst h
  have h : Functor.whiskerRight (NatTrans.mapHomotopyCategory
      (RingedToposHom.TwoIso.refl m₁).pullbackModulesIso.hom (ComplexShape.up ℤ))
      DerivedCategory.Qh = 𝟙 _ := by
    rw [RingedToposHom.TwoIso.pullbackModulesIso_refl, Iso.refl_hom,
      NatTrans.mapHomotopyCategory_id, Functor.whiskerRight_id']
  exact (congrArg _ h).trans (Functor.leftDerivedNatTrans_id (derivedPullback m₁)
    (derivedPullbackComparison m₁) (quasiIsoTarget (Y := Y)))

end TwoIso

section Whisker

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasSheafify X.J (Type w)]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] [HasSheafify Y.J (Type w')]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})] [HasSheafify Z.J (Type w'')]
  [HasSheafify Z.J AddCommGrpCat.{w''}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w''}]

/-- For a 2-isomorphism `s : f₁ ≅ f₂`, the two isomorphisms from `Lf₁^* ∘ Lg^*` to
`L(g ∘ f₂)^*` through `L(g ∘ f₁)^*` and through `Lf₂^* ∘ Lg^*` agree. -/
theorem derivedPullbackCompComparison_whiskerRight {f₁ f₂ : RingedToposHom X Y}
    (s : RingedToposHom.TwoIso f₁ f₂) (g : RingedToposHom Y Z)
    (M : DerivedCategory (SheafOfModules.{w''}
      (SheafOfModules.Tensor.ringSheaf Z.O))) :
    (derivedPullbackCompComparison f₁ g).app M ≫
        (derivedPullbackIsoOfTwoIso (s.whiskerRight g)).hom.app M =
      (derivedPullbackIsoOfTwoIso s).hom.app ((derivedPullback g).obj M) ≫
        (derivedPullbackCompComparison f₂ g).app M := by
  have h := leftDerived_comparison_whiskerLeft (derivedPullbackComparison' g)
    (derivedPullbackComparison' f₁) (derivedPullbackComparison' f₂)
    (derivedPullbackComparison' (g.comp f₁)) (derivedPullbackComparison' (g.comp f₂))
    (quasiIsoTarget (Y := Z)) _ _ _ _ (derivedPullbackCompComparison f₁ g)
    (derivedPullbackCompComparison f₂ g) (derivedPullbackIsoOfTwoIso s).hom
    (derivedPullbackIsoOfTwoIso (s.whiskerRight g)).hom
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app' f₁ g)
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app' f₂ g)
    (derivedPullbackIsoOfTwoIso_hom_fac s) (derivedPullbackIsoOfTwoIso_hom_fac (s.whiskerRight g))
    (whiskerLeft_mapHomotopyCategory_comp _ _ _ _ _
      (RingedToposHom.TwoIso.pullbackModulesCompIso_inv_whiskerRight s g).symm)
  exact NatTrans.congr_app h M

/-- For a 2-isomorphism `s : g₁ ≅ g₂`, the two isomorphisms from `Lf^* ∘ Lg₁^*` to
`L(g₂ ∘ f)^*` through `L(g₁ ∘ f)^*` and through `Lf^* ∘ Lg₂^*` agree. -/
theorem derivedPullbackCompComparison_whiskerLeft (f : RingedToposHom X Y)
    {g₁ g₂ : RingedToposHom Y Z} (s : RingedToposHom.TwoIso g₁ g₂)
    (M : DerivedCategory (SheafOfModules.{w''}
      (SheafOfModules.Tensor.ringSheaf Z.O))) :
    (derivedPullbackCompComparison f g₁).app M ≫
        (derivedPullbackIsoOfTwoIso (s.whiskerLeft f)).hom.app M =
      (derivedPullback f).map ((derivedPullbackIsoOfTwoIso s).hom.app M) ≫
        (derivedPullbackCompComparison f g₂).app M := by
  have h := leftDerived_comparison_whiskerRight (derivedPullbackComparison' g₁)
    (derivedPullbackComparison' g₂) (derivedPullbackComparison' f)
    (derivedPullbackComparison' (g₁.comp f)) (derivedPullbackComparison' (g₂.comp f))
    (quasiIsoTarget (Y := Z)) _ _ _ _ (derivedPullbackCompComparison f g₁)
    (derivedPullbackCompComparison f g₂) (derivedPullbackIsoOfTwoIso s).hom
    (derivedPullbackIsoOfTwoIso (s.whiskerLeft f)).hom
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app' f g₁)
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app' f g₂)
    (derivedPullbackIsoOfTwoIso_hom_fac s) (derivedPullbackIsoOfTwoIso_hom_fac (s.whiskerLeft f))
    (whiskerRight_mapHomotopyCategory_comp _ _ _ _ _
      (RingedToposHom.TwoIso.pullbackModulesCompIso_inv_whiskerLeft f s).symm)
  exact NatTrans.congr_app h M

end Whisker

end DCAG.Cohomology.DerivedBaseChangeOfToposHom

namespace DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

open DCAG.Cohomology.DerivedBaseChangeOfToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}} {W : RingedTopos.{v₃, u₃, w₃}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasSheafify X.J (Type w)]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] [HasSheafify Y.J (Type w')]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})] [HasSheafify Z.J (Type w'')]
  [HasSheafify Z.J AddCommGrpCat.{w''}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w''}]
  [W.J.HasSheafCompose (forget RingCat.{w₃})]
  [W.J.HasSheafCompose (forget₂ CommRingCat.{w₃} RingCat.{w₃})]
  [W.J.HasSheafCompose (forget AddCommGrpCat.{w₃})] [HasSheafify W.J (Type w₃)]
  [HasSheafify W.J AddCommGrpCat.{w₃}] [W.J.WEqualsLocallyBijective AddCommGrpCat.{w₃}]

omit [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})] [W.J.HasSheafCompose (forget RingCat.{w₃})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [W.J.HasSheafCompose (forget₂ CommRingCat.{w₃} RingCat.{w₃})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [W.J.HasSheafCompose (forget AddCommGrpCat.{w₃})] [HasSheafify X.J (Type w)]
  [HasSheafify Y.J (Type w')] [HasSheafify Z.J (Type w'')] [HasSheafify W.J (Type w₃)] in
/-- The associativity of comparisons of left derived functors that are induced by isomorphisms of
additive functors of sheaves of modules. -/
private theorem leftDerived_comparison_assoc_of_iso
    {F₀₁ : SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O) ⥤
      SheafOfModules.{w''} (SheafOfModules.Tensor.ringSheaf Z.O)}
    {F₁₂ : SheafOfModules.{w''} (SheafOfModules.Tensor.ringSheaf Z.O) ⥤
      SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O)}
    {F₂₃ : SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O)}
    {F₀₂ : SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O) ⥤
      SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O)}
    {F₁₃ : SheafOfModules.{w''} (SheafOfModules.Tensor.ringSheaf Z.O) ⥤
      SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O)}
    {F₀₃ : SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O) ⥤
      SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O)}
    [F₀₁.Additive] [F₁₂.Additive] [F₂₃.Additive] [F₀₂.Additive] [F₁₃.Additive] [F₀₃.Additive]
    {L₀₁ : DerivedCategory (SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O)) ⥤
      DerivedCategory (SheafOfModules.{w''} (SheafOfModules.Tensor.ringSheaf Z.O))}
    {L₁₂ : DerivedCategory (SheafOfModules.{w''} (SheafOfModules.Tensor.ringSheaf Z.O)) ⥤
      DerivedCategory (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O))}
    {L₂₃ : DerivedCategory (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O)) ⥤
      DerivedCategory (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))}
    {L₀₂ : DerivedCategory (SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O)) ⥤
      DerivedCategory (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O))}
    {L₁₃ : DerivedCategory (SheafOfModules.{w''} (SheafOfModules.Tensor.ringSheaf Z.O)) ⥤
      DerivedCategory (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))}
    {L₀₃ L₀₃' L₀₃'' : DerivedCategory (SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O)) ⥤
      DerivedCategory (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))}
    (α₀₁ : DerivedCategory.Qh ⋙ L₀₁ ⟶ F₀₁.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (α₁₂ : DerivedCategory.Qh ⋙ L₁₂ ⟶ F₁₂.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (α₂₃ : DerivedCategory.Qh ⋙ L₂₃ ⟶ F₂₃.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (α₀₂ : DerivedCategory.Qh ⋙ L₀₂ ⟶ F₀₂.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (α₁₃ : DerivedCategory.Qh ⋙ L₁₃ ⟶ F₁₃.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (α₀₃ : DerivedCategory.Qh ⋙ L₀₃ ⟶ F₀₃.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    [L₀₃.IsLeftDerivedFunctor α₀₃ (quasiIsoTarget (Y := W))]
    (e₀₁₂ : F₀₁ ⋙ F₁₂ ≅ F₀₂) (e₁₂₃ : F₁₂ ⋙ F₂₃ ≅ F₁₃) (e₀₁₃ : F₀₁ ⋙ F₁₃ ≅ F₀₃)
    (e₀₂₃ : F₀₂ ⋙ F₂₃ ≅ F₀₃)
    (d₀₁₂ : L₀₁ ⋙ L₁₂ ⟶ L₀₂) (d₁₂₃ : L₁₂ ⋙ L₂₃ ⟶ L₁₃)
    (d₀₁₃ : L₀₁ ⋙ L₁₃ ⟶ L₀₃') (τ : L₀₃' ⟶ L₀₃) (d₀₂₃ : L₀₂ ⋙ L₂₃ ⟶ L₀₃'') (σ : L₀₃'' ⟶ L₀₃)
    (fac₀₁₂ : ∀ P, d₀₁₂.app (DerivedCategory.Qh.obj P) ≫ α₀₂.app P =
      L₁₂.map (α₀₁.app P) ≫ α₁₂.app ((F₀₁.mapHomotopyCategory (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso e₀₁₂
            (ComplexShape.up ℤ)).hom.app P))
    (fac₁₂₃ : ∀ P, d₁₂₃.app (DerivedCategory.Qh.obj P) ≫ α₁₃.app P =
      L₂₃.map (α₁₂.app P) ≫ α₂₃.app ((F₁₂.mapHomotopyCategory (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso e₁₂₃
            (ComplexShape.up ℤ)).hom.app P))
    (fac₀₁₃ : ∀ P, d₀₁₃.app (DerivedCategory.Qh.obj P) ≫ τ.app (DerivedCategory.Qh.obj P) ≫
      α₀₃.app P =
      L₁₃.map (α₀₁.app P) ≫ α₁₃.app ((F₀₁.mapHomotopyCategory (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso e₀₁₃
            (ComplexShape.up ℤ)).hom.app P))
    (fac₀₂₃ : ∀ P, d₀₂₃.app (DerivedCategory.Qh.obj P) ≫ σ.app (DerivedCategory.Qh.obj P) ≫
      α₀₃.app P =
      L₂₃.map (α₀₂.app P) ≫ α₂₃.app ((F₀₂.mapHomotopyCategory (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso e₀₂₃
            (ComplexShape.up ℤ)).hom.app P))
    (hc : Functor.whiskerLeft F₀₁ e₁₂₃.hom ≫ e₀₁₃.hom =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e₀₁₂.hom F₂₃ ≫ e₀₂₃.hom)
    (M : DerivedCategory (SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O))) :
    d₁₂₃.app (L₀₁.obj M) ≫ d₀₁₃.app M ≫ τ.app M =
      L₂₃.map (d₀₁₂.app M) ≫ d₀₂₃.app M ≫ σ.app M :=
  leftDerived_comparison_assoc_app α₀₁ α₁₂ α₂₃ α₀₂ α₁₃ α₀₃ (quasiIsoTarget (Y := W))
    (Functor.mapHomotopyCategoryCompIso e₀₁₂ (ComplexShape.up ℤ)).hom
    (Functor.mapHomotopyCategoryCompIso e₁₂₃ (ComplexShape.up ℤ)).hom
    (Functor.mapHomotopyCategoryCompIso e₀₁₃ (ComplexShape.up ℤ)).hom
    (Functor.mapHomotopyCategoryCompIso e₀₂₃ (ComplexShape.up ℤ)).hom
    d₀₁₂ d₁₂₃ d₀₁₃ τ d₀₂₃ σ fac₀₁₂ fac₁₂₃ fac₀₁₃ fac₀₂₃
    (mapHomotopyCategoryCompIso_assoc
      e₀₁₂ e₁₂₃ e₀₁₃ e₀₂₃ hc (ComplexShape.up ℤ)) M

variable (f : RingedToposHom X Y) (g : RingedToposHom Y Z) (h : RingedToposHom Z W)

variable (f : RingedToposHom X Y) (g : RingedToposHom Y Z) (h : RingedToposHom Z W)

/-- The two comparisons of `Lf^* ∘ Lg^* ∘ Lh^*` with the derived pullback along a morphism `t`
equal to both threefold composites agree. -/
theorem derivedPullbackCompComparison_assoc_of_eq (t : RingedToposHom X W)
    (e : h.comp (g.comp f) = t) (e' : (h.comp g).comp f = t)
    (M : DerivedCategory (SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O))) :
    (derivedPullbackCompComparison f g).app ((derivedPullback h).obj M) ≫
        (derivedPullbackCompComparison (g.comp f) h).app M ≫
        (eqToHom (congrArg (fun m : RingedToposHom X W ↦ derivedPullback m) e)).app M =
      (derivedPullback f).map ((derivedPullbackCompComparison g h).app M) ≫
        (derivedPullbackCompComparison f (h.comp g)).app M ≫
        (eqToHom (congrArg (fun m : RingedToposHom X W ↦ derivedPullback m) e')).app M :=
  leftDerived_comparison_assoc_of_iso
    (derivedPullbackComparison' h) (derivedPullbackComparison' g)
    (derivedPullbackComparison' f) (derivedPullbackComparison' (h.comp g))
    (derivedPullbackComparison' (g.comp f)) (derivedPullbackComparison' t)
    (RingedToposHom.pullbackModulesCompIso g h).symm
    (RingedToposHom.pullbackModulesCompIso f g).symm
    ((RingedToposHom.pullbackModulesCompIso (g.comp f) h).symm ≪≫
      eqToIso (congrArg (fun m : RingedToposHom X W ↦ m.toModulesHom.pullbackModules) e))
    ((RingedToposHom.pullbackModulesCompIso f (h.comp g)).symm ≪≫
      eqToIso (congrArg (fun m : RingedToposHom X W ↦ m.toModulesHom.pullbackModules) e'))
    (derivedPullbackCompComparison g h) (derivedPullbackCompComparison f g)
    (derivedPullbackCompComparison (g.comp f) h)
    (eqToHom (congrArg (fun m : RingedToposHom X W ↦ derivedPullback m) e))
    (derivedPullbackCompComparison f (h.comp g))
    (eqToHom (congrArg (fun m : RingedToposHom X W ↦ derivedPullback m) e'))
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app' g h)
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app' f g)
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app_of_eq (g.comp f) h t e)
    (derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app_of_eq f (h.comp g) t e')
    (RingedToposHom.pullbackModulesCompIso_assoc_of_eq f g h t e e') M

/-- The two isomorphisms from `Lf^* ∘ Lg^* ∘ Lh^*` to `L((h ∘ g) ∘ f)^*` agree, where the one
through `L(h ∘ (g ∘ f))^*` uses the associator 2-isomorphism. -/
theorem derivedPullbackCompComparison_assoc_associator
    (M : DerivedCategory (SheafOfModules.{w₃} (SheafOfModules.Tensor.ringSheaf W.O))) :
    (derivedPullbackCompComparison f g).app ((derivedPullback h).obj M) ≫
        (derivedPullbackCompComparison (g.comp f) h).app M ≫
        (derivedPullbackIsoOfTwoIso
          (RingedToposHom.TwoIso.associator f g h)).hom.app M =
      (derivedPullback f).map ((derivedPullbackCompComparison g h).app M) ≫
        (derivedPullbackCompComparison f (h.comp g)).app M := by
  rw [RingedToposHom.TwoIso.associator_eq_ofEq,
    derivedPullbackIsoOfTwoIso_ofEq_hom]
  simpa only [eqToHom_refl, NatTrans.id_app, Category.comp_id] using
    derivedPullbackCompComparison_assoc_of_eq f g h _ (RingedToposHom.comp_assoc f g h) rfl M

end DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

end

end
