/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/EdgeMorphismOnARingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.AbsoluteRightDerived
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# The comparison of the cohomology of a right derived functor with the image of the cohomology

Let `F : A ⥤ B` be a left exact additive functor of abelian categories. For a complex `K` over `A`
there is a comparison `H^q(F K) ⟶ F(H^q K)`. If every complex over `A` has a quasi-isomorphism to a
K-injective complex and `RF` is the unbounded right derived functor of `F`, it extends uniquely to a
natural transformation `H^q(RF K) ⟶ F(H^q K)` on the derived category. For the sections over an
object `U` of a ringed site this is the edge morphism `H^q(U, K) ⟶ Γ(U, H^q(K))`.

## Main definitions

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homologyComparison`: the comparison
  `H^q(F K) ⟶ F(H^q K)` for a complex `K`.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedHomologyComparison`: the comparison
  `H^q(RF K) ⟶ F(H^q K)` for an object `K` of the derived category.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homotopySections`,
  `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedSections`: the sections over `U` on
  the homotopy category and `RΓ(U, -)`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.isIso_cyclesComparison`: the comparison
  `Z^q(F K) ⟶ F(Z^q K)` of cycles is an isomorphism.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedHomologyComparison_fac_app`: the
  property that determines the comparison on the derived category.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
* [Stacks Project, Tag 015J](https://stacks.math.columbia.edu/tag/015J)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe vA uA vB uB

namespace DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]

section Complexes

/-- The comparison `Z^q(F K) ⟶ F(Z^q K)` on cycles. -/
def cyclesComparison (K : CochainComplex A ℤ) (q : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).cycles q ⟶
      F.obj (K.cycles q) :=
  (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι (K.iCycles q) (K.iCycles_d q (q + 1))) F
      (isLimitOfPreserves F (K.cyclesIsKernel q (q + 1) (by simp)))).lift
    (KernelFork.ofι (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q)
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles_d q (q + 1)))

/-- A left exact functor maps the inclusion of the cycles to a monomorphism. -/
lemma mono_map_iCycles (K : CochainComplex A ℤ) (q : ℤ) :
    Mono (F.map (K.iCycles q)) :=
  Fork.IsLimit.mono
    (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι (K.iCycles q) (K.iCycles_d q (q + 1))) F
      (isLimitOfPreserves F (K.cyclesIsKernel q (q + 1) (by simp))))

/-- The composite of `Z^q(F K) ⟶ F(Z^q K)` with the image of the inclusion `Z^q K ⟶ K^q` is the
inclusion `Z^q(F K) ⟶ F(K^q)`. -/
@[reassoc]
lemma cyclesComparison_comp_map_iCycles (K : CochainComplex A ℤ) (q : ℤ) :
    cyclesComparison F K q ≫ F.map (K.iCycles q) =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q :=
  (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι (K.iCycles q) (K.iCycles_d q (q + 1))) F
      (isLimitOfPreserves F (K.cyclesIsKernel q (q + 1) (by simp)))).fac
    (KernelFork.ofι (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q)
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles_d q (q + 1)))
    WalkingParallelPair.zero

/-- The map `F(Z^q K) ⟶ Z^q(F K)`, inverse to `cyclesComparison`. -/
def cyclesComparisonInv (K : CochainComplex A ℤ) (q : ℤ) :
    F.obj (K.cycles q) ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).cycles q :=
  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).liftCycles
    (F.map (K.iCycles q)) (q + 1) (by simp)
    (by rw [show ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d q (q + 1) =
        F.map (K.d q (q + 1)) from rfl, ← F.map_comp, K.iCycles_d, F.map_zero])

/-- For a left exact functor `F` the comparison `Z^q(F K) ⟶ F(Z^q K)` is an isomorphism. -/
instance isIso_cyclesComparison (K : CochainComplex A ℤ) (q : ℤ) :
    IsIso (cyclesComparison F K q) := by
  have := mono_map_iCycles F K q
  refine ⟨cyclesComparisonInv F K q, ?_, ?_⟩
  · apply (cancel_mono
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q)).1
    rw [Category.assoc, cyclesComparisonInv, HomologicalComplex.liftCycles_i,
      cyclesComparison_comp_map_iCycles, Category.id_comp]
  · apply (cancel_mono (F.map (K.iCycles q))).1
    rw [Category.assoc, cyclesComparison_comp_map_iCycles, cyclesComparisonInv,
      HomologicalComplex.liftCycles_i, Category.id_comp]

/-- The comparison of cycles is natural in the complex. -/
@[reassoc]
lemma cyclesComparison_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (q : ℤ) :
    HomologicalComplex.cyclesMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) q ≫
        cyclesComparison F L q =
      cyclesComparison F K q ≫ F.map (HomologicalComplex.cyclesMap f q) := by
  have := mono_map_iCycles F L q
  apply (cancel_mono (F.map (L.iCycles q))).1
  rw [Category.assoc, cyclesComparison_comp_map_iCycles, HomologicalComplex.cyclesMap_i,
    Category.assoc, ← F.map_comp, HomologicalComplex.cyclesMap_i, F.map_comp,
    cyclesComparison_comp_map_iCycles_assoc, Functor.mapHomologicalComplex_map_f]

/-- The composite of `F(K^{q-1}) ⟶ Z^q(F K)` with the comparison of cycles is the image of
`K^{q-1} ⟶ Z^q K`. -/
@[reassoc]
lemma toCycles_comp_cyclesComparison (K : CochainComplex A ℤ) (q : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).toCycles (q - 1) q ≫
      cyclesComparison F K q = F.map (K.toCycles (q - 1) q) := by
  have := mono_map_iCycles F K q
  apply (cancel_mono (F.map (K.iCycles q))).1
  rw [Category.assoc, cyclesComparison_comp_map_iCycles, ← F.map_comp, K.toCycles_i]
  exact ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).toCycles_i (q - 1) q

/-- The comparison `H^q(F K) ⟶ F(H^q K)` with the property that determines it: its composite with
`Z^q(F K) ⟶ H^q(F K)` is the one of `Z^q(F K) ⟶ F(Z^q K)` with `F(Z^q K) ⟶ F(H^q K)`. -/
def homologyComparisonData (K : CochainComplex A ℤ) (q : ℤ) :
    { e : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology q ⟶
        F.obj (K.homology q) //
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q ≫ e =
        cyclesComparison F K q ≫ F.map (K.homologyπ q) } :=
  CokernelCofork.IsColimit.desc'
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyIsCokernel (q - 1) q (by simp))
    (cyclesComparison F K q ≫ F.map (K.homologyπ q)) (by
      rw [← Category.assoc, toCycles_comp_cyclesComparison, ← F.map_comp,
        K.toCycles_comp_homologyπ, F.map_zero])

/-- The comparison `H^q(F K) ⟶ F(H^q K)` for a left exact additive functor `F` and a complex `K`. -/
def homologyComparison (K : CochainComplex A ℤ) (q : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology q ⟶
      F.obj (K.homology q) :=
  (homologyComparisonData F K q).1

/-- The composite of `Z^q(F K) ⟶ H^q(F K)` with the comparison of cohomology is the one of the
comparison of cycles with `F(Z^q K) ⟶ F(H^q K)`. -/
@[reassoc]
lemma homologyπ_comp_homologyComparison (K : CochainComplex A ℤ) (q : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q ≫
        homologyComparison F K q =
      cyclesComparison F K q ≫ F.map (K.homologyπ q) :=
  (homologyComparisonData F K q).2

/-- The comparison of cohomology is natural in the complex. -/
@[reassoc]
lemma homologyComparison_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (q : ℤ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) q ≫
        homologyComparison F L q =
      homologyComparison F K q ≫ F.map (HomologicalComplex.homologyMap f q) := by
  apply (cancel_epi (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q)).1
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
    homologyπ_comp_homologyComparison, ← Category.assoc, cyclesComparison_naturality,
    Category.assoc, ← F.map_comp, ← HomologicalComplex.homologyπ_naturality, F.map_comp,
    homologyπ_comp_homologyComparison_assoc]

/-- The comparison `H^q(F K) ⟶ F(H^q K)` as a natural transformation of functors on complexes. -/
def homologyComparisonNatTrans (q : ℤ) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) q ⟶
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q ⋙ F where
  app K := homologyComparison F K q
  naturality _ _ f := homologyComparison_naturality F f q

end Complexes

section Homotopy

/-- The comparison `H^q(F K) ⟶ F(H^q K)` as a natural transformation of functors on the homotopy
category. -/
def homologyComparisonOnHomotopy (q : ℤ) :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) q ⟶
      HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) q ⋙ F := by
  let c := ComplexShape.up ℤ
  let QA := HomotopyCategory.quotient A c
  let QB := HomotopyCategory.quotient B c
  let hB := HomotopyCategory.homologyFunctor B c q
  let Fcomp := F.mapHomologicalComplex c
  let Fhom := F.mapHomotopyCategory c
  let eL : QA ⋙ HomotopyCategory.homologyFunctor A c q ⋙ F ≅
      HomologicalComplex.homologyFunctor A c q ⋙ F :=
    Functor.isoWhiskerRight (HomotopyCategory.homologyFunctorFactors A c q) F
  let eR : QA ⋙ Fhom ⋙ hB ≅ Fcomp ⋙ HomologicalComplex.homologyFunctor B c q :=
    (Functor.associator QA Fhom hB).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomotopyCategoryFactors F c) hB ≪≫
      Functor.associator Fcomp QB hB ≪≫
      Functor.isoWhiskerLeft Fcomp (HomotopyCategory.homologyFunctorFactors B c q)
  exact Localization.liftNatTrans QA (HomologicalComplex.homotopyEquivalences A c)
    (QA ⋙ Fhom ⋙ hB) (QA ⋙ HomotopyCategory.homologyFunctor A c q ⋙ F)
    (Fhom ⋙ hB) (HomotopyCategory.homologyFunctor A c q ⋙ F)
    (eR.hom ≫ homologyComparisonNatTrans F q ≫ eL.inv)

/-- If the comparison is an isomorphism for a complex `K`, then so is the one on the homotopy
category at `K`. -/
lemma isIso_homologyComparisonOnHomotopy_app (K : CochainComplex A ℤ) (q : ℤ)
    [IsIso (homologyComparison F K q)] :
    IsIso ((homologyComparisonOnHomotopy F q).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) := by
  have : IsIso ((homologyComparisonNatTrans F q).app K) :=
    inferInstanceAs (IsIso (homologyComparison F K q))
  rw [homologyComparisonOnHomotopy, Localization.liftNatTrans_app]
  simp only [NatTrans.comp_app]
  infer_instance

end Homotopy

section Derived

variable [HasDerivedCategory A] [HasDerivedCategory B]

/-- The comparison `H^q(F K) ⟶ F(H^q K)` on the homotopy category, with cohomology taken in the
derived categories. -/
def homotopyHomologyComparisonToDerived (q : ℤ) :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor B q ⟶
      DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor A q ⋙ F := by
  let c := ComplexShape.up ℤ
  let Fh := F.mapHomotopyCategory c
  let HA := DerivedCategory.homologyFunctor A q
  let HB := DerivedCategory.homologyFunctor B q
  let QA : HomotopyCategory A c ⥤ DerivedCategory A := DerivedCategory.Qh
  let QB : HomotopyCategory B c ⥤ DerivedCategory B := DerivedCategory.Qh
  let eSource : (Fh ⋙ QB) ⋙ HB ≅ Fh ⋙ HomotopyCategory.homologyFunctor B c q :=
    Functor.associator Fh QB HB ≪≫
      Functor.isoWhiskerLeft Fh (DerivedCategory.homologyFunctorFactorsh B q)
  let eTarget : (QA ⋙ HA) ⋙ F ≅ HomotopyCategory.homologyFunctor A c q ⋙ F :=
    Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh A q) F
  exact eSource.hom ≫ homologyComparisonOnHomotopy F q ≫ eTarget.inv ≫
    (Functor.associator QA HA F).hom

/-- The comparison `H^q(RF K) ⟶ F(H^q K)` for an unbounded right derived functor `RF`: the natural
transformation on the derived category that extends `H^q(F K) ⟶ F(H^q K)`. For sections over an
object `U` of a ringed site it is the edge morphism `H^q(U, K) ⟶ Γ(U, H^q(K))` ([Stacks, Tag 0BKZ]).
-/
def derivedHomologyComparison
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ) :
    R ⋙ DerivedCategory.homologyFunctor B q ⟶ DerivedCategory.homologyFunctor A q ⋙ F :=
  have := DCAG.SmallDerivedCategory.isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective
    hA _ R α (DerivedCategory.homologyFunctor B q)
  (R ⋙ DerivedCategory.homologyFunctor B q).rightDerivedDesc
    (Functor.whiskerRight α (DerivedCategory.homologyFunctor B q) ≫
      (Functor.associator _ _ _).hom)
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.homologyFunctor A q ⋙ F) (homotopyHomologyComparisonToDerived F q)

/-- The composite of `H^q(F K) ⟶ H^q(RF K)` with `derivedHomologyComparison` is the comparison
`H^q(F K) ⟶ F(H^q K)`. -/
lemma derivedHomologyComparison_fac_app
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ)
    (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    (DerivedCategory.homologyFunctor B q).map (α.app K) ≫
        (derivedHomologyComparison F R α hA q).app (DerivedCategory.Qh.obj K) =
      (homotopyHomologyComparisonToDerived F q).app K := by
  have := DCAG.SmallDerivedCategory.isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective
    hA _ R α (DerivedCategory.homologyFunctor B q)
  simpa [derivedHomologyComparison] using
    (R ⋙ DerivedCategory.homologyFunctor B q).rightDerived_fac_app
      (Functor.whiskerRight α (DerivedCategory.homologyFunctor B q) ≫
        (Functor.associator _ _ _).hom)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctor A q ⋙ F) (homotopyHomologyComparisonToDerived F q) K

/-- If the comparison is an isomorphism for a complex `K`, then so is
`homotopyHomologyComparisonToDerived` at `K`. -/
lemma isIso_homotopyHomologyComparisonToDerived_app (K : CochainComplex A ℤ) (q : ℤ)
    [IsIso (homologyComparison F K q)] :
    IsIso ((homotopyHomologyComparisonToDerived F q).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) := by
  have := isIso_homologyComparisonOnHomotopy_app F K q
  rw [homotopyHomologyComparisonToDerived]
  simp only [NatTrans.comp_app]
  infer_instance

/-- If the comparison `H^q(F I) ⟶ F(H^q I)` is an isomorphism for a K-injective complex `I`, then so
is `H^q(RF I) ⟶ F(H^q I)`. -/
lemma isIso_derivedHomologyComparison_app_of_isKInjective
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ)
    (I : CochainComplex A ℤ) (hI : I.IsKInjective) [IsIso (homologyComparison F I q)] :
    IsIso ((derivedHomologyComparison F R α hA q).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))) := by
  have hα : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hA).2
      (D := DerivedCategory A) (L := DerivedCategory.Qh) R α I hI
  have htarget := isIso_homotopyHomologyComparisonToDerived_app F I q
  have hfac := derivedHomologyComparison_fac_app F R α hA q
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)
  exact IsIso.of_isIso_fac_left hfac

end Derived

section SiteSections

open Opposite

universe u v wRing wModule g

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

attribute [local instance] HasDerivedCategory.standard

/-- Evaluation of sheaves of modules at an object of the site is additive. -/
instance evaluation_additive (O : Sheaf J RingCat.{wRing}) (X : Cᵒᵖ) :
    (SheafOfModules.evaluation.{wModule} O X).Additive := by
  dsimp [SheafOfModules.evaluation]
  infer_instance

/-- If the sheaves of `O`-modules form a Grothendieck abelian category, then every complex of them
has a quasi-isomorphism to a K-injective complex. -/
lemma exists_quasiIso_isKInjective_sheafOfModules (O : Sheaf J RingCat.{wRing})
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
    [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
    (K : CochainComplex (SheafOfModules.{wModule} O) ℤ) :
    ∃ (I : CochainComplex (SheafOfModules.{wModule} O) ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f :=
  ⟨(DCAG.Injectives.kInjectiveResolutionFunctor (SheafOfModules.{wModule} O)).obj K,
    (DCAG.Injectives.kInjectiveResolutionInclusion (SheafOfModules.{wModule} O)).app K,
    inferInstance, inferInstance⟩

/-- The functor of sections over `U` on the homotopy category, whose right derived functor is
`RΓ(U, -)`. -/
abbrev homotopySections (O : Sheaf J RingCat.{wRing}) (U : C)
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}] :
    HomotopyCategory (SheafOfModules.{wModule} O) (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{wModule} (O.obj.obj (op U))) :=
  (SheafOfModules.evaluation O (op U)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh

/-- The unbounded derived functor `RΓ(U, -)` of the sections over an object `U` of a ringed site. -/
abbrev derivedSections (O : Sheaf J RingCat.{wRing}) (U : C)
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
    [(homotopySections O U).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))] :
    DerivedCategory (SheafOfModules.{wModule} O) ⥤
      DerivedCategory (ModuleCat.{wModule} (O.obj.obj (op U))) :=
  (homotopySections O U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))

end SiteSections

end DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

end
