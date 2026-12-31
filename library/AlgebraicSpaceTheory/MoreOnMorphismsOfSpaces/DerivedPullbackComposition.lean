/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RelativelyPerfectHomDescent.lean,
DerivedPullbackCompositionCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardUnitLaws
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedPullbackOfTwoIso
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# The derived pullbacks of composites

For morphisms of algebraic spaces, the derived pullbacks `Lf^*` form a pseudofunctor: there are
isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` and `L(𝟙 X)^* ≅ 𝟭`, and they are coherent.

## Main definitions

* `DerivedPullbackComposition`: such isomorphisms with their coherences.
* `smallEtaleDerivedPullbackCompIsoOfTwoIso`: the isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`.
* `DerivedPullbackComposition.canonical`: this isomorphism and `L(𝟙 X)^* ≅ 𝟭` with their coherences.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03G8, 06YY, 0D6D
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Cohomology.DerivedBaseChangeOfToposHom

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

section

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  [∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y),
    (smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y)]

/-- Isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` and `L(𝟙 X)^* ≅ 𝟭` of derived pullbacks along morphisms
of algebraic spaces, with their associativity and unit coherences. -/
structure DerivedPullbackComposition where
  /-- The isomorphism `Lg^* ⋙ Lf^* ≅ Lk^*` for `f ≫ g = k`. -/
  iso : ∀ {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z), f ≫ g = k →
    (smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f ≅
      smallEtaleDerivedModulePullback B S hS k)
  /-- The isomorphism `L(𝟙)^* ≅ 𝟭`. -/
  idIso : ∀ X : AlgebraicSpaces B S hS,
    smallEtaleDerivedModulePullback B S hS (𝟙 X) ≅ 𝟭 _
  /-- The isomorphisms are associative. -/
  iso_assoc : ∀ {V W Y Z : AlgebraicSpaces B S hS} (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z)
    (b : W ⟶ Z) (q : V ⟶ Y) (c : V ⟶ Z) (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c)
    (hpb : p ≫ b = c) (M : DerivedCategory
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))),
    (iso p t q hq).app ((smallEtaleDerivedModulePullback B S hS a).obj M) ≪≫
        (iso q a c hc).app M =
      (smallEtaleDerivedModulePullback B S hS p).mapIso ((iso t a b hb).app M) ≪≫
        (iso p b c hpb).app M
  /-- For `𝟙 X ≫ a = a`, the isomorphism is given by `idIso`. -/
  iso_id : ∀ {X Z : AlgebraicSpaces B S hS} (a : X ⟶ Z) (h : 𝟙 X ≫ a = a),
    iso (𝟙 X) a a h =
      Functor.isoWhiskerLeft (smallEtaleDerivedModulePullback B S hS a) (idIso X) ≪≫
        (smallEtaleDerivedModulePullback B S hS a).rightUnitor

end

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The derived pullback along the composite of the morphisms of small étale ringed topoi of `f` and
`g` exists. -/
instance hasLeftDerivedFunctor_pullbackOnHomotopy_comp {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackOnHomotopy (RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
      (smallEtaleRingedToposHom B S hS g)
      (smallEtaleRingedToposHom B S hS f))).HasLeftDerivedFunctor
      (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Z)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy
    (RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
      (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. -/
def smallEtaleDerivedPullbackCompIsoOfTwoIso {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f ≅
      smallEtaleDerivedModulePullback B S hS (f ≫ g) :=
  derivedPullbackCompIso (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g) ≪≫
    derivedPullbackIsoOfTwoIso (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHomCompTwoIso B S hS f g)

/-- The components of `smallEtaleDerivedPullbackCompIsoOfTwoIso`. -/
theorem smallEtaleDerivedPullbackCompIsoOfTwoIso_hom_app {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : DerivedCategory
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))) :
    (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f g).hom.app M =
      (derivedPullbackCompComparison (smallEtaleRingedToposHom B S hS f)
          (smallEtaleRingedToposHom B S hS g)).app M ≫
        (derivedPullbackIsoOfTwoIso (X := smallEtaleRingedTopos B S hS X)
          (Y := smallEtaleRingedTopos B S hS Z)
          (smallEtaleRingedToposHomCompTwoIso B S hS f g)).hom.app M :=
  rfl

/-- The 2-isomorphisms between the composite of the morphisms of small étale ringed topoi of two
morphisms and that of their composite are associative. -/
theorem smallEtaleRingedToposHom_compTwoIso_assoc {V W Y Z : AlgebraicSpaces B S hS}
    (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z) :
    ((smallEtaleRingedToposHomCompTwoIso B S hS p t).whiskerRight
        (smallEtaleRingedToposHom B S hS a)).trans
        (smallEtaleRingedToposHomCompTwoIso B S hS (p ≫ t) a) =
      ((RingedToposHom.TwoIso.associator (smallEtaleRingedToposHom B S hS p)
          (smallEtaleRingedToposHom B S hS t) (smallEtaleRingedToposHom B S hS a)).trans
        ((smallEtaleRingedToposHomCompTwoIso B S hS t a).whiskerLeft
          (smallEtaleRingedToposHom B S hS p))).trans
        (smallEtaleRingedToposHomCompTwoIso B S hS p (t ≫ a)) := by
  refine RingedToposHom.TwoIso.ext_hom.{u, u + 1, u, u, u + 1, u}
    (NatTrans.ext (funext fun M ↦ ?_))
  simp only [RingedToposHom.TwoIso.whiskerRight, RingedToposHom.TwoIso.whiskerLeft,
    RingedToposHom.TwoIso.associator, RingedToposHom.TwoIso.trans,
    smallEtaleRingedToposHomCompTwoIso]
  exact smallToposMorphismTypeU_comp_assoc B S hS p t a M

/-- A diagram made of four commutative cells commutes. -/
private theorem comp_four {E : Type*} [Category E] {P Q R T U Q' R' T' Q'' R'' : E}
    {a₁ : P ⟶ Q} {a₂ : Q ⟶ R} {a₃ : R ⟶ T} {a₄ : T ⟶ U} {b₁ : P ⟶ Q'} {b₂ : Q' ⟶ R'}
    {b₃ : R' ⟶ T'} {b₄ : T' ⟶ U} {c₁ : Q ⟶ Q''} {c₂ : Q'' ⟶ T} {d₁ : Q'' ⟶ R''}
    {d₂ : R'' ⟶ T'} {e₁ : Q' ⟶ R''}
    (hR : c₁ ≫ c₂ = a₂ ≫ a₃) (hT : c₂ ≫ a₄ = (d₁ ≫ d₂) ≫ b₄)
    (hA : a₁ ≫ c₁ ≫ d₁ = b₁ ≫ e₁) (hL : e₁ ≫ d₂ = b₂ ≫ b₃) :
    a₁ ≫ a₂ ≫ a₃ ≫ a₄ = b₁ ≫ b₂ ≫ b₃ ≫ b₄ := by
  rw [← reassoc_of% hR, hT, Category.assoc, reassoc_of% hA, ← reassoc_of% hL]

/-- The isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` are associative. -/
theorem smallEtaleDerivedPullbackCompIsoOfTwoIso_assoc {V W Y Z : AlgebraicSpaces B S hS}
    (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z)
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))) :
    (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS p t).hom.app
          ((smallEtaleDerivedModulePullback B S hS a).obj M) ≫
        (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS (p ≫ t) a).hom.app M =
      (smallEtaleDerivedModulePullback B S hS p).map
          ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS t a).hom.app M) ≫
        (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS p (t ≫ a)).hom.app M := by
  have hR := derivedPullbackCompComparison_whiskerRight
    (smallEtaleRingedToposHomCompTwoIso B S hS p t) (smallEtaleRingedToposHom B S hS a) M
  have hL := derivedPullbackCompComparison_whiskerLeft (smallEtaleRingedToposHom B S hS p)
    (smallEtaleRingedToposHomCompTwoIso B S hS t a) M
  have hA := derivedPullbackCompComparison_assoc_associator (smallEtaleRingedToposHom B S hS p)
    (smallEtaleRingedToposHom B S hS t) (smallEtaleRingedToposHom B S hS a) M
  have hT := congrArg (fun e ↦ (derivedPullbackIsoOfTwoIso (X := smallEtaleRingedTopos B S hS V)
    (Y := smallEtaleRingedTopos B S hS Z) e).hom.app M)
    (smallEtaleRingedToposHom_compTwoIso_assoc B S hS p t a)
  simp only [derivedPullbackIsoOfTwoIso_trans, Iso.trans_hom, NatTrans.comp_app] at hT
  simp only [smallEtaleDerivedPullbackCompIsoOfTwoIso_hom_app, Functor.map_comp, Category.assoc]
  exact comp_four hR hT hA hL

/-- The pullback of modules along `𝟙 X` is the identity functor. -/
def smallEtalePullbackModulesIdIso (X : AlgebraicSpaces B S hS) :
    (smallEtaleRingedToposHom B S hS (𝟙 X)).toModulesHom.pullbackModules ≅
      𝟭 (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  Adjunction.leftAdjointIdIso
    (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS (𝟙 X)))
    (RingedToposHom.pushforwardModulesIsoId (smallEtaleRingedToposHom B S hS (𝟙 X))
      (smallEtaleDirectImageIdIso B S hS X).symm
      ((forgetRing_map_fSharp B S hS (𝟙 X)).trans (structureSharpSet_id B S hS X))).symm

/-- The isomorphism `L(𝟙 X)^* ≅ 𝟭` induced by that of the pullbacks of modules. -/
def smallEtaleDerivedModulePullbackIdIso (X : AlgebraicSpaces B S hS) :
    smallEtaleDerivedModulePullback B S hS (𝟙 X) ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :=
  letI := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS (𝟙 X))
  letI := Functor.isLeftDerivedFunctor_of_inverts (smallEtaleModuleQuasiIso B S hS X)
    (𝟭 (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))))
    (Functor.rightUnitor DerivedCategory.Qh)
  Functor.leftDerivedNatIso (smallEtaleDerivedModulePullback B S hS (𝟙 X)) _
    (smallEtaleDerivedModulePullbackComparison B S hS (𝟙 X))
    (Functor.rightUnitor DerivedCategory.Qh).hom (smallEtaleModuleQuasiIso B S hS X)
    (Functor.isoWhiskerRight
        (DCAG.Homology.mapHomotopyCategoryIso (smallEtalePullbackModulesIdIso B S hS X)
            (ComplexShape.up ℤ) ≪≫
          DCAG.Cohomology.DerivedPushforwardAssociativity.mapHomotopyCategoryIdIso _ _)
        DerivedCategory.Qh ≪≫ Functor.leftUnitor _)

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ Lk^*` for `f ≫ g = k`. -/
def smallEtaleDerivedPullbackFactorIso {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :
    smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f ≅
      smallEtaleDerivedModulePullback B S hS k :=
  smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f g ≪≫
    eqToIso (congrArg (fun m : X ⟶ Z ↦ smallEtaleDerivedModulePullback B S hS m) h)

/-- The isomorphisms `smallEtaleDerivedPullbackFactorIso` are associative. -/
theorem smallEtaleDerivedPullbackFactorIso_assoc {V W Y Z : AlgebraicSpaces B S hS}
    (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z) (b : W ⟶ Z) (q : V ⟶ Y) (c : V ⟶ Z)
    (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c) (hpb : p ≫ b = c)
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))) :
    (smallEtaleDerivedPullbackFactorIso B S hS p t q hq).app
          ((smallEtaleDerivedModulePullback B S hS a).obj M) ≪≫
        (smallEtaleDerivedPullbackFactorIso B S hS q a c hc).app M =
      (smallEtaleDerivedModulePullback B S hS p).mapIso
          ((smallEtaleDerivedPullbackFactorIso B S hS t a b hb).app M) ≪≫
        (smallEtaleDerivedPullbackFactorIso B S hS p b c hpb).app M := by
  subst hb hq hpb
  refine Iso.ext ?_
  simp only [smallEtaleDerivedPullbackFactorIso, Iso.trans_hom, Iso.app_hom, eqToIso.hom,
    eqToHom_refl, Category.comp_id, Functor.mapIso_hom]
  exact smallEtaleDerivedPullbackCompIsoOfTwoIso_assoc B S hS p t a M

/-- The isomorphism `L(𝟙 X)^* ≅ 𝟭` that is compatible with `smallEtaleDerivedPullbackFactorIso` for
`𝟙 X ≫ 𝟙 X = 𝟙 X`. -/
def smallEtaleDerivedPullbackIdIso (X : AlgebraicSpaces B S hS) :
    smallEtaleDerivedModulePullback B S hS (𝟙 X) ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :=
  Functor.idIsoOfCompIso
    (smallEtaleDerivedPullbackFactorIso B S hS (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _))
    (smallEtaleDerivedModulePullbackIdIso B S hS X)

/-- For the factorization `𝟙 X ≫ a = a`, the isomorphism `smallEtaleDerivedPullbackFactorIso` is
given by `smallEtaleDerivedPullbackIdIso`. -/
theorem smallEtaleDerivedPullbackFactorIso_id {X Z : AlgebraicSpaces B S hS} (a : X ⟶ Z)
    (h : 𝟙 X ≫ a = a) :
    smallEtaleDerivedPullbackFactorIso B S hS (𝟙 X) a a h =
      Functor.isoWhiskerLeft (smallEtaleDerivedModulePullback B S hS a)
          (smallEtaleDerivedPullbackIdIso B S hS X) ≪≫
        (smallEtaleDerivedModulePullback B S hS a).rightUnitor := by
  refine Functor.compIso_eq_isoWhiskerLeft_idIsoOfCompIso _ _ _ fun M ↦ ?_
  have key := congrArg Iso.hom (smallEtaleDerivedPullbackFactorIso_assoc B S hS (𝟙 X) (𝟙 X) a a
    (𝟙 X) a h (Category.id_comp _) h h M)
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at key
  exact (Iso.cancel_iso_hom_right _ _
    ((smallEtaleDerivedPullbackFactorIso B S hS (𝟙 X) a a h).app M)).1 key

/-- The isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` and `L(𝟙 X)^* ≅ 𝟭` with their coherences. -/
def DerivedPullbackComposition.canonical : DerivedPullbackComposition B S hS where
  iso f g k h := smallEtaleDerivedPullbackFactorIso B S hS f g k h
  idIso X := smallEtaleDerivedPullbackIdIso B S hS X
  iso_assoc p t a b q c hb hq hc hpb M :=
    smallEtaleDerivedPullbackFactorIso_assoc B S hS p t a b q c hb hq hc hpb M
  iso_id a h := smallEtaleDerivedPullbackFactorIso_id B S hS a h

end AlgebraicGeometry.Space

end
