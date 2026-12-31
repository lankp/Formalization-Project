/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/UnboundedDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.LongExactSequence
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.DerivedCategories.LocalizationLeftKanExtension
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.ModulesOnSites.Differentials
import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# The relative Mayer–Vietoris triangle

Let `f : X ⟶ Y` be a morphism of ringed spaces and `X = U ∪ V` an open cover.  Write `a`, `b`, `c`
for the restrictions of `f` to `U`, `V`, `U ∩ V`.  For `E` in the unbounded derived category of `X`
there is a distinguished triangle, functorial in `E`:

`Rf_*E ⟶ Ra_*(E|_U) ⊕ Rb_*(E|_V) ⟶ Rc_*(E|_{U ∩ V}) ⟶ (Rf_*E)⟦1⟧`.

## Main definitions

* `restrictedPushforwardAlong f i`: pullback along `i`, followed by direct image along `i ≫ f`.
* `homotopyToDerived F`: `F` on the homotopy category, followed by localization.
* `pushforwardTriangle`: the triangle, for any choice of the four derived functors.

## Main results

* `pushforwardTriangle_distinguished`, `unboundedRelativeMayerVietoris`: the triangle is
  distinguished.

## References

* [Stacks Project, Tag 08HZ](https://stacks.math.columbia.edu/tag/08HZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.RelativeMayerVietoris

attribute [local instance] HasDerivedCategory.standard

section Abstract

/-- Three commuting squares side by side. -/
private lemma comp_transport_comp {D : Type*} [Category D]
    {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : D} {a : X₁ ⟶ X₂} {p : X₁ ⟶ X₃} {q : X₂ ⟶ X₄} {a' : X₃ ⟶ X₄}
    {dp : X₃ ⟶ Y₃} {dq : X₄ ⟶ Y₄} {b : Y₁ ⟶ Y₂} {b' : Y₃ ⟶ Y₄} {p' : Y₃ ⟶ Y₁}
    {q' : Y₄ ⟶ Y₂} (h₁ : a ≫ q = p ≫ a') (h₂ : a' ≫ dq = dp ≫ b')
    (h₃ : b' ≫ q' = p' ≫ b) :
    a ≫ q ≫ dq ≫ q' = (p ≫ dp ≫ p') ≫ b := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- The image of a commuting square two of whose parallel sides become invertible. -/
private lemma map_inv_comm {C : Type*} [Category C] {D : Type*} [Category D] {E : Type*}
    [Category E] {E' : Type*} [Category E'] (Φ : C ⥤ D) (Ψ : D ⥤ E) (Θ : E ⥤ E')
    {K L K' L' : C} (g : K ⟶ L) (g' : K' ⟶ L') (p : K ⟶ K') (q : L ⟶ L')
    (h : g ≫ q = p ≫ g') [IsIso (Ψ.map (Φ.map p))] [IsIso (Ψ.map (Φ.map q))] :
    Θ.map (Ψ.map (Φ.map g')) ≫ Θ.map (inv (Ψ.map (Φ.map q))) =
      Θ.map (inv (Ψ.map (Φ.map p))) ≫ Θ.map (Ψ.map (Φ.map g)) := by
  rw [← Θ.map_comp, ← Θ.map_comp]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Ψ.map_comp, ← Ψ.map_comp,
    ← Φ.map_comp, ← Φ.map_comp, h]

end Abstract

/-- The canonical inclusion of the open subspace cut out by an open subset of a ringed
space. -/
abbrev openSubspaceInclusion (X : RingedSpace.{u, u}) (U : Opens X) :
    openSubspace X U ⟶ X :=
  X.ofRestrict U.isOpenEmbedding

/-- Pullback of a module along `i`, followed by direct image along `i ≫ f`. -/
abbrev restrictedPushforwardAlong {X Y U : RingedSpace.{u, u}} (f : X ⟶ Y) (i : U ⟶ X) :
    SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y) :=
  modulePullback i ⋙ modulePushforward (i ≫ f)

/-- Restriction of a module to the open subspace `U`, followed by pushforward along the
restriction of `f` to `U`. -/
abbrev restrictedPushforward {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (U : Opens X) :
    SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y) :=
  restrictedPushforwardAlong f (openSubspaceInclusion X U)

/-- An additive functor applied degreewise on the homotopy category, followed by localization
to the derived category of its target. -/
abbrev homotopyToDerived {X Y : RingedSpace.{u, u}}
    (F : SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y))
    [F.Additive] :=
  F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

section Comparison

variable {X Y : RingedSpace.{u, u}}
  (F : SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y))
  [F.Additive]

/-- Applying an additive functor degreewise and localizing, through the homotopy category. -/
private def quotientMapComplexIso :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ≅
      HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ) ⋙
        homotopyToDerived F where
  hom :=
    { app := fun K ↦ (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing Y))).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      naturality := fun _ _ g ↦ DerivedCategory.quotientCompQhIso_inv_naturality
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) }
  inv :=
    { app := fun K ↦ (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing Y))).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      naturality := fun _ _ g ↦ DerivedCategory.quotientCompQhIso_hom_naturality
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) }
  hom_inv_id := by
    ext K
    exact (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} (structureSheafRing Y))).inv_hom_id_app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  inv_hom_id := by
    ext K
    exact (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} (structureSheafRing Y))).hom_inv_id_app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)

variable (R : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
  (a : homotopyToDerived F ⟶ DerivedCategory.Qh ⋙ R)

/-- The comparison from the localized degreewise image of a complex to the value of a right
derived functor on that complex. -/
private def derivedComparison :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R :=
  Functor.cochainRightDerivedUnit (quotientMapComplexIso F).hom a

private lemma isIso_derivedComparison_app
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (h : IsIso (a.app ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X))
      (ComplexShape.up ℤ)).obj I))) :
    IsIso ((derivedComparison F R a).app I) := by
  have := h
  exact Functor.isIso_cochainRightDerivedUnit_app _ _ I

/-- The comparison is invertible at a K-injective complex. -/
private lemma isIso_derivedComparison_app_of_isKInjective
    [R.IsRightDerivedFunctor a (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) [I.IsKInjective] :
    IsIso ((derivedComparison F R a).app I) :=
  isIso_derivedComparison_app F R a I
    ((Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective _
      (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)).2
        DerivedCategory.Qh R a I ‹_›)

/-- The comparison at a complex which computes the derived functor, as an isomorphism with its
source and target spelled out. -/
private def derivedComparisonIso
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (h : IsIso ((derivedComparison F R a).app I)) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      R.obj (DerivedCategory.Q.obj I) :=
  have := h
  asIso ((derivedComparison F R a).app I)

private lemma derivedComparisonIso_hom
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (h : IsIso ((derivedComparison F R a).app I)) :
    (derivedComparisonIso F R a I h).hom = (derivedComparison F R a).app I := rfl

private lemma isRightDerivedFunctor_derivedComparison
    [R.IsRightDerivedFunctor a (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    R.IsRightDerivedFunctor (derivedComparison F R a)
      (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing X))
        (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_cochainRightDerivedUnit (quotientMapComplexIso F).hom a

variable {G : SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y)}
  [G.Additive]
  (T : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
  (b : homotopyToDerived G ⟶ DerivedCategory.Qh ⋙ T)

/-- The natural transformation of right derived functors induced, at the cochain level, by a
natural transformation of the underived functors. -/
private def derivedNatTrans
    [R.IsRightDerivedFunctor a (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (α : F ⟶ G) : R ⟶ T :=
  have := isRightDerivedFunctor_derivedComparison F R a
  Functor.rightDerivedNatTrans R T (derivedComparison F R a) (derivedComparison G T b)
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))
      DerivedCategory.Q)

private lemma derivedComparison_derivedNatTrans
    [R.IsRightDerivedFunctor a (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (α : F ⟶ G) (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj K ⟶ E) :
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K) ≫
        ((derivedComparison G T b).app K ≫ T.map e) =
      ((derivedComparison F R a).app K ≫ R.map e) ≫ (derivedNatTrans F R a T b α).app E := by
  have := isRightDerivedFunctor_derivedComparison F R a
  have h := Functor.rightDerivedNatTrans_app R T (derivedComparison F R a)
    (derivedComparison G T b)
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))
      DerivedCategory.Q) K
  simp only [Functor.whiskerRight_app] at h
  dsimp only [derivedNatTrans]
  rw [Category.assoc, NatTrans.naturality, reassoc_of% h]

private def mapComplexBiprodIso {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts D] (F G : C ⥤ D)
    [F.Additive] [G.Additive] [HasBinaryBiproduct F G] (K : CochainComplex C ℤ) :
    ((F ⊞ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⊞
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
  biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal
    { pt := ((F ⊞ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
      fst := (NatTrans.mapHomologicalComplex biprod.fst (ComplexShape.up ℤ)).app K
      snd := (NatTrans.mapHomologicalComplex biprod.snd (ComplexShape.up ℤ)).app K
      inl := (NatTrans.mapHomologicalComplex biprod.inl (ComplexShape.up ℤ)).app K
      inr := (NatTrans.mapHomologicalComplex biprod.inr (ComplexShape.up ℤ)).app K
      inl_fst := by
        ext n
        exact congrArg (fun α ↦ α.app (K.X n)) (biprod.inl_fst (X := F) (Y := G))
      inl_snd := by
        ext n
        exact congrArg (fun α ↦ α.app (K.X n)) (biprod.inl_snd (X := F) (Y := G))
      inr_fst := by
        ext n
        exact congrArg (fun α ↦ α.app (K.X n)) (biprod.inr_fst (X := F) (Y := G))
      inr_snd := by
        ext n
        exact congrArg (fun α ↦ α.app (K.X n)) (biprod.inr_snd (X := F) (Y := G)) }
    (by
      ext n
      exact congrArg (fun α ↦ α.app (K.X n)) (biprod.total (X := F) (Y := G))))

private lemma mapComplexBiprodIso_hom {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts D] (F G : C ⥤ D)
    [F.Additive] [G.Additive] [HasBinaryBiproduct F G] (K : CochainComplex C ℤ) :
    (mapComplexBiprodIso F G K).hom = biprod.lift
      ((NatTrans.mapHomologicalComplex biprod.fst (ComplexShape.up ℤ)).app K)
      ((NatTrans.mapHomologicalComplex biprod.snd (ComplexShape.up ℤ)).app K) := rfl

private lemma mapComplexBiprodIso_inv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts D] (F G : C ⥤ D)
    [F.Additive] [G.Additive] [HasBinaryBiproduct F G] (K : CochainComplex C ℤ) :
    (mapComplexBiprodIso F G K).inv = biprod.desc
      ((NatTrans.mapHomologicalComplex biprod.inl (ComplexShape.up ℤ)).app K)
      ((NatTrans.mapHomologicalComplex biprod.inr (ComplexShape.up ℤ)).app K) := rfl

-- Below these are used through the lemmas above only.  Their bodies contain a left Kan extension,
-- which every later unification would unfold.
attribute [irreducible] derivedComparison derivedComparisonIso derivedNatTrans

end Comparison

section Biprod

variable {X Y : RingedSpace.{u, u}}
  (F G : SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y))
  [F.Additive] [G.Additive]
  (R T : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
  (a : homotopyToDerived F ⟶ DerivedCategory.Qh ⋙ R)
  (b : homotopyToDerived G ⟶ DerivedCategory.Qh ⋙ T)

/-- The localized degreewise image of a complex under a biproduct of two additive functors,
compared with the biproduct of the two right derived functors at the corresponding object. -/
private def biprodComparisonIso
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (ha : IsIso ((derivedComparison F R a).app I))
    (hb : IsIso ((derivedComparison G T b).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    DerivedCategory.Q.obj (((F ⊞ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      R.obj E ⊞ T.obj E :=
  have : PreservesBinaryBiproducts
      (DerivedCategory.Q (C := SheafOfModules.{u} (structureSheafRing Y))) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  DerivedCategory.Q.mapIso (mapComplexBiprodIso F G I) ≪≫
    DerivedCategory.Q.mapBiprod
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≪≫
    biprod.mapIso (derivedComparisonIso F R a I ha ≪≫ R.mapIso e)
      (derivedComparisonIso G T b I hb ≪≫ T.mapIso e)

private lemma biprodComparisonIso_hom_comp_fst
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (ha : IsIso ((derivedComparison F R a).app I))
    (hb : IsIso ((derivedComparison G T b).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    (biprodComparisonIso F G R T a b I ha hb e).hom ≫ biprod.fst (X := R.obj E) (Y := T.obj E) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (biprod.fst (X := F) (Y := G)) (ComplexShape.up ℤ)).app I) ≫
        (derivedComparison F R a).app I ≫ R.map e.hom := by
  dsimp only [biprodComparisonIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, derivedComparisonIso_hom,
    Functor.mapBiprod_hom, biprod.mapIso_hom, Category.assoc, biprod.map_fst,
    biprod.lift_fst_assoc]
  rw [← Functor.map_comp_assoc, mapComplexBiprodIso_hom, biprod.lift_fst]

private lemma biprodComparisonIso_hom_comp_snd
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (ha : IsIso ((derivedComparison F R a).app I))
    (hb : IsIso ((derivedComparison G T b).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    (biprodComparisonIso F G R T a b I ha hb e).hom ≫ biprod.snd (X := R.obj E) (Y := T.obj E) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (biprod.snd (X := F) (Y := G)) (ComplexShape.up ℤ)).app I) ≫
        (derivedComparison G T b).app I ≫ T.map e.hom := by
  dsimp only [biprodComparisonIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, derivedComparisonIso_hom,
    Functor.mapBiprod_hom, biprod.mapIso_hom, Category.assoc, biprod.map_snd,
    biprod.lift_snd_assoc]
  rw [← Functor.map_comp_assoc, mapComplexBiprodIso_hom, biprod.lift_snd]

private lemma biprod_inl_comp_biprodComparisonIso_inv
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (ha : IsIso ((derivedComparison F R a).app I))
    (hb : IsIso ((derivedComparison G T b).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    biprod.inl (X := R.obj E) (Y := T.obj E) ≫
        (biprodComparisonIso F G R T a b I ha hb e).inv =
      (derivedComparisonIso F R a I ha ≪≫ R.mapIso e).inv ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (biprod.inl (X := F) (Y := G)) (ComplexShape.up ℤ)).app I) := by
  dsimp only [biprodComparisonIso]
  simp only [Iso.trans_inv, Functor.mapIso_inv, biprod.mapIso_inv, Functor.mapBiprod_inv]
  rw [Category.assoc, biprod.inl_map_assoc, biprod.inl_desc_assoc, ← Functor.map_comp,
    mapComplexBiprodIso_inv, biprod.inl_desc]

private lemma biprod_inr_comp_biprodComparisonIso_inv
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (ha : IsIso ((derivedComparison F R a).app I))
    (hb : IsIso ((derivedComparison G T b).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    biprod.inr (X := R.obj E) (Y := T.obj E) ≫
        (biprodComparisonIso F G R T a b I ha hb e).inv =
      (derivedComparisonIso G T b I hb ≪≫ T.mapIso e).inv ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (biprod.inr (X := F) (Y := G)) (ComplexShape.up ℤ)).app I) := by
  dsimp only [biprodComparisonIso]
  simp only [Iso.trans_inv, Functor.mapIso_inv, biprod.mapIso_inv, Functor.mapBiprod_inv]
  rw [Category.assoc, biprod.inr_map_assoc, biprod.inr_desc_assoc, ← Functor.map_comp,
    mapComplexBiprodIso_inv, biprod.inr_desc]

-- As above.
attribute [irreducible] biprodComparisonIso

end Biprod

section TriangleSquares

variable {X Y : RingedSpace.{u, u}}
  (P A B Z : SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y))
  [P.Additive] [A.Additive] [B.Additive] [Z.Additive]
  (RP RA RB RZ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
  (aP : homotopyToDerived P ⟶ DerivedCategory.Qh ⋙ RP)
  (aA : homotopyToDerived A ⟶ DerivedCategory.Qh ⋙ RA)
  (aB : homotopyToDerived B ⟶ DerivedCategory.Qh ⋙ RB)
  (aZ : homotopyToDerived Z ⟶ DerivedCategory.Qh ⋙ RZ)
  (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)

/-- The first square of the comparison of the triangle of a short exact sequence of complexes with
the triangle of derived functors. -/
private lemma triangleSquare_mor₁
    [RP.IsRightDerivedFunctor aP (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (α : P ⟶ A ⊞ B)
    (hcP : IsIso ((derivedComparison P RP aP).app I))
    (hcA : IsIso ((derivedComparison A RA aA).app I))
    (hcB : IsIso ((derivedComparison B RB aB).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I) ≫
        (biprodComparisonIso A B RA RB aA aB I hcA hcB e).hom =
      (derivedComparisonIso P RP aP I hcP ≪≫ RP.mapIso e).hom ≫
        biprod.lift ((derivedNatTrans P RP aP RA aA (α ≫ biprod.fst)).app E)
          ((derivedNatTrans P RP aP RB aB (α ≫ biprod.snd)).app E) := by
  have hA := derivedComparison_derivedNatTrans P RP aP RA aA (α ≫ biprod.fst) I e.hom
  have hB := derivedComparison_derivedNatTrans P RP aP RB aB (α ≫ biprod.snd) I e.hom
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.lift_fst]
    rw [biprodComparisonIso_hom_comp_fst, ← Functor.map_comp_assoc]
    simpa only [Iso.trans_hom, Functor.mapIso_hom, derivedComparisonIso_hom, Category.assoc,
      NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] using hA
  · simp only [Category.assoc, biprod.lift_snd]
    rw [biprodComparisonIso_hom_comp_snd, ← Functor.map_comp_assoc]
    simpa only [Iso.trans_hom, Functor.mapIso_hom, derivedComparisonIso_hom, Category.assoc,
      NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] using hB

/-- The second square of that comparison. -/
private lemma triangleSquare_mor₂
    [RA.IsRightDerivedFunctor aA (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [RB.IsRightDerivedFunctor aB (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (β : A ⊞ B ⟶ Z)
    (hcA : IsIso ((derivedComparison A RA aA).app I))
    (hcB : IsIso ((derivedComparison B RB aB).app I))
    (hcZ : IsIso ((derivedComparison Z RZ aZ).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app I) ≫
        (derivedComparisonIso Z RZ aZ I hcZ ≪≫ RZ.mapIso e).hom =
      (biprodComparisonIso A B RA RB aA aB I hcA hcB e).hom ≫
        biprod.desc ((derivedNatTrans A RA aA RZ aZ (biprod.inl ≫ β)).app E)
          ((derivedNatTrans B RB aB RZ aZ (biprod.inr ≫ β)).app E) := by
  have hA := derivedComparison_derivedNatTrans A RA aA RZ aZ (biprod.inl ≫ β) I e.hom
  have hB := derivedComparison_derivedNatTrans B RB aB RZ aZ (biprod.inr ≫ β) I e.hom
  rw [← Iso.inv_comp_eq]
  apply biprod.hom_ext'
  · simp only [biprod.inl_desc, ← Category.assoc]
    rw [biprod_inl_comp_biprodComparisonIso_inv]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_comp_eq]
    simpa only [Iso.trans_hom, Functor.mapIso_hom, derivedComparisonIso_hom, Category.assoc,
      NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] using hA
  · simp only [biprod.inr_desc, ← Category.assoc]
    rw [biprod_inr_comp_biprodComparisonIso_inv]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_comp_eq]
    simpa only [Iso.trans_hom, Functor.mapIso_hom, derivedComparisonIso_hom, Category.assoc,
      NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] using hB

/-- The third square of that comparison: the connecting map descends to the derived functor. -/
private lemma triangleSquare_mor₃
    [RZ.IsRightDerivedFunctor (derivedComparison Z RZ aZ)
      (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]
    (ν : Z.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RP ⋙
        shiftFunctor (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) (1 : ℤ))
    (d : DerivedCategory.Q.obj ((Z.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
      (DerivedCategory.Q.obj ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))⟦(1 : ℤ)⟧)
    (hν : ν.app I = d ≫ ((derivedComparison P RP aP).app I)⟦(1 : ℤ)⟧')
    (hcP : IsIso ((derivedComparison P RP aP).app I))
    (hcZ : IsIso ((derivedComparison Z RZ aZ).app I))
    {E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : DerivedCategory.Q.obj I ≅ E) :
    d ≫ ((derivedComparisonIso P RP aP I hcP ≪≫ RP.mapIso e).hom)⟦(1 : ℤ)⟧' =
      (derivedComparisonIso Z RZ aZ I hcZ ≪≫ RZ.mapIso e).hom ≫
        (RZ.rightDerivedDesc (derivedComparison Z RZ aZ)
          (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing X))
            (ComplexShape.up ℤ)) _ ν).app E := by
  simp only [Iso.trans_hom, derivedComparisonIso_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [(RZ.rightDerivedDesc (derivedComparison Z RZ aZ)
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) _
    ν).naturality e.hom, Functor.rightDerived_fac_app_assoc, hν]
  simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp]

end TriangleSquares

section Sequence

variable {X Y U V W : RingedSpace.{u, u}} (f : X ⟶ Y)
  (iU : U ⟶ X) (iV : V ⟶ X) (iW : W ⟶ X)

private lemma shortExact_relativeMayerVietoris_app_injective
    (S : RelativeMayerVietorisSequence f iU iV iW)
    (I : SheafOfModules.{u} (structureSheafRing X)) [Injective I] :
    ∃ h : (S.toCover 0).app I ≫ (S.toIntersection 0).app I = 0,
      (ShortComplex.mk ((S.toCover 0).app I) ((S.toIntersection 0).app I) h).ShortExact := by
  obtain ⟨h₀, hExact⟩ := S.exact_cover 0 I
  have hmono : Mono ((S.toCover 0).app I) := S.mono_zero I
  obtain ⟨h₁, hExact₁⟩ := S.exact_intersection 0 I
  have hR1 : IsZero (((modulePushforward f).rightDerived 1).obj I) :=
    Functor.isZero_rightDerived_obj_injective_succ (modulePushforward f) 0 I
  have hboundary : (S.boundary 0).app I = 0 := hR1.eq_of_tgt ((S.boundary 0).app I) 0
  have hepi : Epi ((S.toIntersection 0).app I) :=
    ((ShortComplex.mk ((S.toIntersection 0).app I) ((S.boundary 0).app I) h₁).exact_iff_epi
      hboundary).1 hExact₁
  exact ⟨h₀, ShortComplex.ShortExact.mk' hExact hmono hepi⟩

private def pushforwardRightDerivedZeroIso :
    higherDirectImage f 0 ≅ modulePushforward f :=
  have := modulePushforward_isRightAdjoint f
  Functor.rightDerivedZeroIsoSelf _

private def restrictedPushforwardRightDerivedZeroIso :
    restrictedHigherDirectImage f iU 0 ≅ restrictedPushforwardAlong f iU :=
  have := modulePushforward_isRightAdjoint (iU ≫ f)
  Functor.isoWhiskerLeft (modulePullback iU) (Functor.rightDerivedZeroIsoSelf _)

private def restrictedPushforwardPairRightDerivedZeroIso :
    (restrictedPushforwardAlong f iU ⊞ restrictedPushforwardAlong f iV) ≅
      (restrictedHigherDirectImage f iU 0 ⊞ restrictedHigherDirectImage f iV 0) :=
  biprod.mapIso (restrictedPushforwardRightDerivedZeroIso f iU).symm
    (restrictedPushforwardRightDerivedZeroIso f iV).symm

/-- The degree-zero restriction map of the relative Mayer--Vietoris sequence, read as a map
out of pushforward itself. -/
private def pushforwardZeroToCover (S : RelativeMayerVietorisSequence f iU iV iW) :
    modulePushforward f ⟶
      restrictedPushforwardAlong f iU ⊞ restrictedPushforwardAlong f iV :=
  (pushforwardRightDerivedZeroIso f).inv ≫ S.toCover 0 ≫
    (restrictedPushforwardPairRightDerivedZeroIso f iU iV).inv

/-- The degree-zero difference map of the relative Mayer--Vietoris sequence, read as a map
into the pushforward from the intersection. -/
private def pushforwardZeroToIntersection (S : RelativeMayerVietorisSequence f iU iV iW) :
    (restrictedPushforwardAlong f iU ⊞ restrictedPushforwardAlong f iV) ⟶
      restrictedPushforwardAlong f iW :=
  (restrictedPushforwardPairRightDerivedZeroIso f iU iV).hom ≫ S.toIntersection 0 ≫
    (restrictedPushforwardRightDerivedZeroIso f iW).hom

private lemma pushforwardToCover_comp_toIntersection_app
    (S : RelativeMayerVietorisSequence f iU iV iW) (M : SheafOfModules.{u} (structureSheafRing X)) :
    (pushforwardZeroToCover f iU iV iW S).app M ≫
      (pushforwardZeroToIntersection f iU iV iW S).app M = 0 := by
  obtain ⟨h, _⟩ := S.exact_cover 0 M
  dsimp only [pushforwardZeroToCover, pushforwardZeroToIntersection, NatTrans.comp_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((S.toCover 0).app M), h]
  simp

private lemma shortExact_pushforwardShortComplex_app_injective
    (S : RelativeMayerVietorisSequence f iU iV iW)
    (I : SheafOfModules.{u} (structureSheafRing X)) [Injective I] :
    (ShortComplex.mk ((pushforwardZeroToCover f iU iV iW S).app I)
      ((pushforwardZeroToIntersection f iU iV iW S).app I)
      (pushforwardToCover_comp_toIntersection_app f iU iV iW S I)).ShortExact := by
  obtain ⟨h, hS⟩ := shortExact_relativeMayerVietoris_app_injective f iU iV iW S I
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    ((pushforwardRightDerivedZeroIso f).symm.app I)
    ((restrictedPushforwardPairRightDerivedZeroIso f iU iV).app I)
    ((restrictedPushforwardRightDerivedZeroIso f iW).symm.app I) ?_ ?_).symm hS
  · dsimp only [pushforwardZeroToCover, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      NatTrans.comp_app]
    simp
  · dsimp only [pushforwardZeroToIntersection, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      NatTrans.comp_app]
    simp

/-- The Mayer--Vietoris short complex of complexes of modules on the target, obtained by
applying the three functors degreewise. -/
private abbrev pushforwardComplexShortComplex
    (S : RelativeMayerVietorisSequence f iU iV iW)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    ShortComplex (CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex
      (pushforwardZeroToCover f iU iV iW S) (ComplexShape.up ℤ)).app I)
    ((NatTrans.mapHomologicalComplex
      (pushforwardZeroToIntersection f iU iV iW S) (ComplexShape.up ℤ)).app I)
    (by
      ext n : 1
      exact pushforwardToCover_comp_toIntersection_app f iU iV iW S (I.X n))

private lemma shortExact_pushforwardComplexShortComplex
    (S : RelativeMayerVietorisSequence f iU iV iW)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (hI : ∀ n, Injective (I.X n)) :
    (pushforwardComplexShortComplex f iU iV iW S I).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have := hI n
  exact shortExact_pushforwardShortComplex_app_injective f iU iV iW S (I.X n)

/-- The map of Mayer--Vietoris short complexes induced by a map of complexes. -/
private def pushforwardComplexShortComplexMap
    (S : RelativeMayerVietorisSequence f iU iV iW)
    {K L : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ} (g : K ⟶ L) :
    pushforwardComplexShortComplex f iU iV iW S K ⟶
      pushforwardComplexShortComplex f iU iV iW S L :=
  ShortComplex.Hom.mk
    (((modulePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map g)
    (((restrictedPushforwardAlong f iU ⊞
      restrictedPushforwardAlong f iV).mapHomologicalComplex (ComplexShape.up ℤ)).map g)
    (((restrictedPushforwardAlong f iW).mapHomologicalComplex (ComplexShape.up ℤ)).map g)
    ((NatTrans.mapHomologicalComplex
      (pushforwardZeroToCover f iU iV iW S) (ComplexShape.up ℤ)).naturality g)
    ((NatTrans.mapHomologicalComplex
      (pushforwardZeroToIntersection f iU iV iW S) (ComplexShape.up ℤ)).naturality g)

variable (S : RelativeMayerVietorisSequence f iU iV iW)
  (Rf : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
  (af : homotopyToDerived (modulePushforward f) ⟶ DerivedCategory.Qh ⋙ Rf)

/-- The connecting map of the Mayer--Vietoris triangle at a complex with injective terms. -/
private def pushforwardConnectingOfInjective
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (hK : ∀ n, Injective (K.X n)) :
    DerivedCategory.Q.obj
        (((restrictedPushforwardAlong f iW).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ⟶
      (Rf.obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧ :=
  DerivedCategory.triangleOfSESδ
      (shortExact_pushforwardComplexShortComplex f iU iV iW S K hK) ≫
    ((derivedComparison (modulePushforward f) Rf af).app K)⟦(1 : ℤ)⟧'

private lemma pushforwardConnectingOfInjective_naturality
    {K L : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ}
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n)) (g : K ⟶ L) :
    DerivedCategory.Q.map
          (((restrictedPushforwardAlong f iW).mapHomologicalComplex
            (ComplexShape.up ℤ)).map g) ≫
        pushforwardConnectingOfInjective f iU iV iW S Rf af L hL =
      pushforwardConnectingOfInjective f iU iV iW S Rf af K hK ≫
        (Rf.map (DerivedCategory.Q.map g))⟦(1 : ℤ)⟧' := by
  have hδ := DerivedCategory.triangleOfSESδ_naturality
    (shortExact_pushforwardComplexShortComplex f iU iV iW S K hK)
    (shortExact_pushforwardComplexShortComplex f iU iV iW S L hL)
    (pushforwardComplexShortComplexMap f iU iV iW S g)
  dsimp only [pushforwardComplexShortComplexMap] at hδ
  have hc := (derivedComparison (modulePushforward f) Rf af).naturality g
  dsimp only [Functor.comp_map] at hc
  dsimp only [pushforwardConnectingOfInjective]
  rw [← reassoc_of% hδ]
  simp only [← Functor.map_comp]
  rw [hc]
  simp only [Functor.map_comp, Category.assoc]

/-- The connecting map of the Mayer--Vietoris triangle at an arbitrary complex, obtained by
transporting the connecting map of its functorial K-injective resolution. -/
private def pushforwardConnectingAtComplex
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    DerivedCategory.Q.obj
        (((restrictedPushforwardAlong f iW).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ⟶
      (Rf.obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧ :=
  DerivedCategory.Q.map
      (((restrictedPushforwardAlong f iW).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((DCAG.Injectives.kInjectiveResolutionInclusion
          (SheafOfModules.{u} (structureSheafRing X))).app K)) ≫
    pushforwardConnectingOfInjective f iU iV iW S Rf af
      ((DCAG.Injectives.kInjectiveResolutionFunctor
        (SheafOfModules.{u} (structureSheafRing X))).obj K)
      (fun n ↦ DCAG.Injectives.kInjectiveResolutionFunctor_obj_X_injective _ K n) ≫
    (inv (Rf.map (DerivedCategory.Q.map
      ((DCAG.Injectives.kInjectiveResolutionInclusion
        (SheafOfModules.{u} (structureSheafRing X))).app K))))⟦(1 : ℤ)⟧'

private lemma pushforwardConnectingAtComplex_eq
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (hK : ∀ n, Injective (K.X n)) :
    pushforwardConnectingAtComplex f iU iV iW S Rf af K =
      pushforwardConnectingOfInjective f iU iV iW S Rf af K hK := by
  dsimp only [pushforwardConnectingAtComplex]
  rw [reassoc_of% (pushforwardConnectingOfInjective_naturality f iU iV iW S Rf af hK
    (fun n ↦ DCAG.Injectives.kInjectiveResolutionFunctor_obj_X_injective _ K n)
    ((DCAG.Injectives.kInjectiveResolutionInclusion
      (SheafOfModules.{u} (structureSheafRing X))).app K))]
  simp only [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

private lemma pushforwardConnectingAtComplex_naturality
    {K L : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ} (g : K ⟶ L) :
    DerivedCategory.Q.map
          (((restrictedPushforwardAlong f iW).mapHomologicalComplex
            (ComplexShape.up ℤ)).map g) ≫
        pushforwardConnectingAtComplex f iU iV iW S Rf af L =
      pushforwardConnectingAtComplex f iU iV iW S Rf af K ≫
        (Rf.map (DerivedCategory.Q.map g))⟦(1 : ℤ)⟧' := by
  have hι : g ≫ (DCAG.Injectives.kInjectiveResolutionInclusion
        (SheafOfModules.{u} (structureSheafRing X))).app L =
      (DCAG.Injectives.kInjectiveResolutionInclusion
        (SheafOfModules.{u} (structureSheafRing X))).app K ≫
        (DCAG.Injectives.kInjectiveResolutionFunctor
          (SheafOfModules.{u} (structureSheafRing X))).map g :=
    (DCAG.Injectives.kInjectiveResolutionInclusion
      (SheafOfModules.{u} (structureSheafRing X))).naturality g
  have hnat := pushforwardConnectingOfInjective_naturality f iU iV iW S Rf af
    (fun n ↦ DCAG.Injectives.kInjectiveResolutionFunctor_obj_X_injective _ K n)
    (fun n ↦ DCAG.Injectives.kInjectiveResolutionFunctor_obj_X_injective _ L n)
    ((DCAG.Injectives.kInjectiveResolutionFunctor
      (SheafOfModules.{u} (structureSheafRing X))).map g)
  have hres := map_inv_comm DerivedCategory.Q Rf
    (shiftFunctor (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) (1 : ℤ)) g
    ((DCAG.Injectives.kInjectiveResolutionFunctor
      (SheafOfModules.{u} (structureSheafRing X))).map g)
    ((DCAG.Injectives.kInjectiveResolutionInclusion
      (SheafOfModules.{u} (structureSheafRing X))).app K)
    ((DCAG.Injectives.kInjectiveResolutionInclusion
      (SheafOfModules.{u} (structureSheafRing X))).app L) hι
  have hpre := congrArg (fun t ↦ DerivedCategory.Q.map
    (((restrictedPushforwardAlong f iW).mapHomologicalComplex (ComplexShape.up ℤ)).map t)) hι
  simp only [Functor.map_comp] at hpre
  dsimp only [pushforwardConnectingAtComplex]
  exact comp_transport_comp hpre hnat hres

/-- The connecting map of the Mayer--Vietoris triangle, natural in the complex. -/
private def pushforwardConnectingNat :
    (restrictedPushforwardAlong f iW).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ Rf ⋙
        shiftFunctor (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) (1 : ℤ) where
  app K := pushforwardConnectingAtComplex f iU iV iW S Rf af K
  naturality _ _ g := pushforwardConnectingAtComplex_naturality f iU iV iW S Rf af g

/-- Every object of the derived category is represented by a K-injective complex with injective
terms. -/
private lemma exists_isKInjective_iso
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    ∃ (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (_ : I.IsKInjective)
      (_ : ∀ n, Injective (I.X n)), Nonempty (DerivedCategory.Q.obj I ≅ E) := by
  let K := DerivedCategory.Q.objPreimage E
  let ι := (DCAG.Injectives.kInjectiveResolutionInclusion
    (SheafOfModules.{u} (structureSheafRing X))).app K
  have : IsIso (DerivedCategory.Q.map ι) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  exact ⟨_, inferInstance,
    fun n ↦ DCAG.Injectives.kInjectiveResolutionFunctor_obj_X_injective _ K n,
    ⟨(asIso (DerivedCategory.Q.map ι)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso E⟩⟩

end Sequence

section Named

variable {X Y U V W : RingedSpace.{u, u}} (f : X ⟶ Y)
  (iU : U ⟶ X) (iV : V ⟶ X) (iW : W ⟶ X)
  (S : RelativeMayerVietorisSequence f iU iV iW)
  (Rf RU RV RUV : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
  (af : homotopyToDerived (modulePushforward f) ⟶ DerivedCategory.Qh ⋙ Rf)
  (aU : homotopyToDerived (restrictedPushforwardAlong f iU) ⟶ DerivedCategory.Qh ⋙ RU)
  (aV : homotopyToDerived (restrictedPushforwardAlong f iV) ⟶ DerivedCategory.Qh ⋙ RV)
  (aUV : homotopyToDerived (restrictedPushforwardAlong f iW) ⟶ DerivedCategory.Qh ⋙ RUV)
  [Rf.IsRightDerivedFunctor af (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [RU.IsRightDerivedFunctor aU (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [RV.IsRightDerivedFunctor aV (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [RUV.IsRightDerivedFunctor aUV (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]

/-- Restriction of the derived direct image to the first member of the cover. -/
@[no_expose] def pushforwardRestrictFst : Rf ⟶ RU :=
  derivedNatTrans (modulePushforward f) Rf af RU aU
    (pushforwardZeroToCover f iU iV iW S ≫ biprod.fst)

/-- Restriction of the derived direct image to the second member of the cover. -/
@[no_expose] def pushforwardRestrictSnd : Rf ⟶ RV :=
  derivedNatTrans (modulePushforward f) Rf af RV aV
    (pushforwardZeroToCover f iU iV iW S ≫ biprod.snd)

/-- Restriction to the intersection from the first member of the cover. -/
@[no_expose] def pushforwardDiffFst : RU ⟶ RUV :=
  derivedNatTrans (restrictedPushforwardAlong f iU) RU aU RUV aUV
    (biprod.inl ≫ pushforwardZeroToIntersection f iU iV iW S)

/-- Minus the restriction to the intersection from the second member of the cover. -/
@[no_expose] def pushforwardDiffSnd : RV ⟶ RUV :=
  derivedNatTrans (restrictedPushforwardAlong f iV) RV aV RUV aUV
    (biprod.inr ≫ pushforwardZeroToIntersection f iU iV iW S)

/-- The connecting map of the relative Mayer--Vietoris triangle. -/
@[no_expose] def pushforwardDelta : RUV ⟶ Rf ⋙
    shiftFunctor (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) (1 : ℤ) :=
  have := isRightDerivedFunctor_derivedComparison (restrictedPushforwardAlong f iW) RUV aUV
  RUV.rightDerivedDesc (derivedComparison (restrictedPushforwardAlong f iW) RUV aUV)
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) _
    (pushforwardConnectingNat f iU iV iW S Rf af)

/-- The relative Mayer--Vietoris triangle `Rf_*E ⟶ Ra_*(E|_U) ⊞ Rb_*(E|_V) ⟶ Rc_*(E|_{U ∩ V}) ⟶
(Rf_*E)⟦1⟧` at an object `E` of the unbounded derived category. -/
def pushforwardTriangle
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    Triangle (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :=
  Triangle.mk
    (biprod.lift ((pushforwardRestrictFst f iU iV iW S Rf RU af aU).app E)
      ((pushforwardRestrictSnd f iU iV iW S Rf RV af aV).app E))
    (biprod.desc ((pushforwardDiffFst f iU iV iW S RU RUV aU aUV).app E)
      ((pushforwardDiffSnd f iU iV iW S RV RUV aV aUV).app E))
    ((pushforwardDelta f iU iV iW S Rf RUV af aUV).app E)

/-- The first vertex of the relative Mayer--Vietoris triangle is `Rf_*E`. -/
theorem pushforwardTriangle_obj₁
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (pushforwardTriangle f iU iV iW S Rf RU RV RUV af aU aV aUV E).obj₁ = Rf.obj E := rfl

/-- The second vertex of the relative Mayer--Vietoris triangle is the biproduct of the two
restricted direct images. -/
theorem pushforwardTriangle_obj₂
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (pushforwardTriangle f iU iV iW S Rf RU RV RUV af aU aV aUV E).obj₂ =
      (RU.obj E ⊞ RV.obj E) := rfl

/-- The third vertex of the relative Mayer--Vietoris triangle is the direct image restricted to
the intersection of the two members of the cover. -/
theorem pushforwardTriangle_obj₃
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (pushforwardTriangle f iU iV iW S Rf RU RV RUV af aU aV aUV E).obj₃ = RUV.obj E := rfl

/-- **The relative Mayer--Vietoris triangle is distinguished** at every object of the unbounded
derived category. -/
theorem pushforwardTriangle_distinguished
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    pushforwardTriangle f iU iV iW S Rf RU RV RUV af aU aV aUV E ∈
      distTriang (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) := by
  have := isRightDerivedFunctor_derivedComparison (restrictedPushforwardAlong f iW) RUV aUV
  obtain ⟨I, hIK, hIinj, ⟨e⟩⟩ := exists_isKInjective_iso E
  have hcF := isIso_derivedComparison_app_of_isKInjective (modulePushforward f) Rf af I
  have hcU := isIso_derivedComparison_app_of_isKInjective (restrictedPushforwardAlong f iU) RU aU I
  have hcV := isIso_derivedComparison_app_of_isKInjective (restrictedPushforwardAlong f iV) RV aV I
  have hcW :=
    isIso_derivedComparison_app_of_isKInjective (restrictedPushforwardAlong f iW) RUV aUV I
  have hShort := shortExact_pushforwardComplexShortComplex f iU iV iW S I hIinj
  refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hShort) _ ?_
  refine (Triangle.isoMk _ _
      (derivedComparisonIso (modulePushforward f) Rf af I hcF ≪≫ Rf.mapIso e)
      (biprodComparisonIso (restrictedPushforwardAlong f iU) (restrictedPushforwardAlong f iV)
        RU RV aU aV I hcU hcV e)
      (derivedComparisonIso (restrictedPushforwardAlong f iW) RUV aUV I hcW ≪≫
        RUV.mapIso e) ?_ ?_ ?_).symm
  · dsimp only [DerivedCategory.triangleOfSES, Triangle.mk_mor₁]
    exact triangleSquare_mor₁ (modulePushforward f) (restrictedPushforwardAlong f iU)
      (restrictedPushforwardAlong f iV) Rf RU RV af aU aV I
      (pushforwardZeroToCover f iU iV iW S) hcF hcU hcV e
  · dsimp only [DerivedCategory.triangleOfSES, Triangle.mk_mor₂]
    exact triangleSquare_mor₂ (restrictedPushforwardAlong f iU)
      (restrictedPushforwardAlong f iV) (restrictedPushforwardAlong f iW) RU RV RUV aU aV aUV I
      (pushforwardZeroToIntersection f iU iV iW S) hcU hcV hcW e
  · dsimp only [DerivedCategory.triangleOfSES, Triangle.mk_mor₃]
    exact triangleSquare_mor₃ (modulePushforward f) (restrictedPushforwardAlong f iW) Rf RUV
      af aUV I (pushforwardConnectingNat f iU iV iW S Rf af)
      (DerivedCategory.triangleOfSESδ hShort)
      (by
        dsimp only [pushforwardConnectingNat]
        exact pushforwardConnectingAtComplex_eq f iU iV iW S Rf af I hIinj) hcF hcW e

end Named

section Main

variable {X Y : RingedSpace.{u, u}}

private lemma openSubspaceInclusion_range (X : RingedSpace.{u, u}) (U : Opens X) :
    Set.range (openSubspaceInclusion X U).hom.base = U := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact y.2

private lemma nonempty_relativeMayerVietorisSequence
    (f : X ⟶ Y) (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    Nonempty (RelativeMayerVietorisSequence f (openSubspaceInclusion X U)
      (openSubspaceInclusion X V) (openSubspaceInclusion X (U ⊓ V))) := by
  have (W : Opens X) : SheafedSpace.IsOpenImmersion (openSubspaceInclusion X W) :=
    SheafedSpace.IsOpenImmersion.ofRestrict X W.isOpenEmbedding
  refine relativeMayerVietoris f _ _ _ ?_ ?_
  · rw [openSubspaceInclusion_range, openSubspaceInclusion_range, ← Opens.coe_sup, hUV,
      Opens.coe_top]
  · rw [openSubspaceInclusion_range, openSubspaceInclusion_range, openSubspaceInclusion_range,
      Opens.coe_inf]

/-- **The relative Mayer--Vietoris triangle.**  For a morphism of ringed spaces and a cover of its
source by two open subsets, the four derived direct images fit into a distinguished triangle,
naturally in the object of the unbounded derived category.  The four derived functors are arbitrary.
-/
@[stacks 08HZ]
theorem unboundedRelativeMayerVietoris (f : X ⟶ Y) (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (Rf RU RV RUV : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (af : homotopyToDerived (modulePushforward f) ⟶ DerivedCategory.Qh ⋙ Rf)
    (aU : homotopyToDerived (restrictedPushforward f U) ⟶ DerivedCategory.Qh ⋙ RU)
    (aV : homotopyToDerived (restrictedPushforward f V) ⟶ DerivedCategory.Qh ⋙ RV)
    (aUV : homotopyToDerived (restrictedPushforward f (U ⊓ V)) ⟶ DerivedCategory.Qh ⋙ RUV)
    [Rf.IsRightDerivedFunctor af (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [RU.IsRightDerivedFunctor aU (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [RV.IsRightDerivedFunctor aV (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [RUV.IsRightDerivedFunctor aUV (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    ∃ (rU : Rf ⟶ RU) (rV : Rf ⟶ RV) (dU : RU ⟶ RUV) (dV : RV ⟶ RUV)
      (δ : RUV ⟶ Rf ⋙ shiftFunctor
        (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) (1 : ℤ)),
      ∀ E, Triangle.mk (biprod.lift (rU.app E) (rV.app E))
        (biprod.desc (dU.app E) (dV.app E)) (δ.app E) ∈
          distTriang (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) := by
  obtain ⟨S⟩ := nonempty_relativeMayerVietorisSequence f U V hUV
  exact ⟨_, _, _, _, _, pushforwardTriangle_distinguished f _ _ _ S Rf RU RV RUV af aU aV aUV⟩

end Main

end DCAG.Cohomology.RelativeMayerVietoris

end
