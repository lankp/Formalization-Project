/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionAlgebraSliceRestriction.lean,
CompositionAlgebraSiteEquivalence.lean, CompositionSliceRestriction.lean,
CompositionSiteEquivalence.lean, HomComplexHomologySliceRestriction.lean and
HomComplexHomologySiteEquivalence.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CompositionCohomologyProduct
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorAlgebraSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.GradedSitePushforward
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence

/-!
# The composition product along slices and equivalences of ringed sites

Let `F : Y ⥤ X` be a continuous functor of ringed sites with `O_Y ≅ F_* O_X` that induces
equivalences `Y/W ≌ X/F(W)`, such as the forgetful functor of a slice or an equivalence. The
isomorphism `F_* SheafHom(A, B) ≅ SheafHom(F_* A, F_* B)` is compatible with composition. If `F_*`
is exact, it induces an isomorphism of the graded algebras of cohomology sheaves
`F_* H*(SheafHom(P, P)) ≅ H*(SheafHom(F_* P, F_* P))`.

## Main definitions

* `AlgebraicGeometry.RingedSite.pushforwardHomologyIso`:
  `F_* Hⁿ(SheafHom(A, B)) ≅ Hⁿ(SheafHom(F_* A, F_* B))`.
* `AlgebraicGeometry.RingedSite.pushforwardHomologyGradedAlgebraHom`: the homomorphism of graded
  algebras.
* `AlgebraicGeometry.RingedSite.homologyGradedAlgebraOverHom`: the case of a slice.

## Main results

* `AlgebraicGeometry.RingedSite.pushforwardSheafHomComplexIso_compositionSection`: compatibility
  with the composition of sections.
* `AlgebraicGeometry.RingedSite.pushforwardHomologyIso_homologyMul`: compatibility with the product
  on cohomology.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.SheafOfModules.Tensor Limits Opposite

universe u

namespace AlgebraicGeometry.RingedSite

section Pushforward

variable {X Y : RingedSite.{u, u, u}} (F : Y.C ⥤ X.C) [F.IsContinuous Y.J X.J]
  [∀ W : Y.C, (Over.post (X := W) F).IsEquivalence]
  (φ : ringSheaf Y.O ⟶ (F.sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj (ringSheaf X.O))
  [IsIso φ]

/-- `pushforwardSheafHomComplexIso` is compatible with the composition of sections. -/
theorem pushforwardSheafHomComplexIso_compositionSection
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (V : Y.C) (p q n : ℤ)
    (hn : p + q = n) (β : ((sheafHomComplex X L M).obj.X p).val.obj (op (F.obj V)))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op (F.obj V))) :
    ((pushforwardSheafHomComplexIso F φ K M).hom.f n).val.app (op V)
        (compositionSection X (F.obj V) p q n hn β γ) =
      compositionSection Y V p q n hn
        (((pushforwardSheafHomComplexIso F φ L M).hom.f p).val.app (op V) β)
        (((pushforwardSheafHomComplexIso F φ K L).hom.f q).val.app (op V) γ) := by
  refine homSection_ext Y _ V n fun r t hrt W i x ↦ ?_
  rw [pushforwardSheafHomComplexIso_apply F φ K M V n r t hrt _ i x,
    compositionSection_applyOver X _ _ (F.map i) p q n r (r + q) t hn rfl (by lia) β γ x,
    compositionSection_applyOver Y V W i p q n r (r + q) t hn rfl (by lia) _ _ x,
    pushforwardSheafHomComplexIso_apply F φ K L V q r (r + q) rfl γ i x,
    pushforwardSheafHomComplexIso_apply F φ L M V p (r + q) t (by lia) β i _]

/-- `pushforwardSheafHomComplexIso` sends the identity section to the identity section. -/
theorem pushforwardSheafHomComplexIso_idSection
    (P : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (V : Y.C) :
    ((pushforwardSheafHomComplexIso F φ P P).hom.f 0).val.app (op V) (idSection X P (F.obj V)) =
      idSection Y ((pushforwardComplex F φ).obj P) V := by
  refine homSection_ext Y _ V 0 fun r t hrt W i x ↦ ?_
  obtain rfl : t = r := by lia
  refine (pushforwardSheafHomComplexIso_apply F φ P P V 0 t t hrt _ i x).trans ?_
  exact (applyHomSectionOver_idSection X P _ _ (F.map i) t x).trans
    (applyHomSectionOver_idSection Y ((pushforwardComplex F φ).obj P) V W i t x).symm

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ)]
  [PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ)]
  (K M P : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (n : ℤ)

/-- `F_* Hⁿ(SheafHom(K, M)) ≅ Hⁿ(SheafHom(F_* K, F_* M))`. -/
def pushforwardHomologyIso :
    (SheafOfModules.pushforward.{u} φ).obj ((sheafHomComplex X K M).obj.homology n) ≅
      (sheafHomComplex Y ((pushforwardComplex F φ).obj K)
        ((pushforwardComplex F φ).obj M)).obj.homology n :=
  ((DCAG.Homology.exactHomologyIso (SheafOfModules.pushforward.{u} φ) n).app
      (sheafHomComplex X K M).obj).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
      (pushforwardSheafHomComplexIso F φ K M)

/-- `F_* Zⁿ(SheafHom(K, M)) ⟶ Zⁿ(SheafHom(F_* K, F_* M))` on cocycles. -/
def pushforwardCyclesMap :
    (SheafOfModules.pushforward.{u} φ).obj ((sheafHomComplex X K M).obj.cycles n) ⟶
      (sheafHomComplex Y ((pushforwardComplex F φ).obj K)
        ((pushforwardComplex F φ).obj M)).obj.cycles n :=
  (((sheafHomComplex X K M).obj.sc n).mapCyclesIso (SheafOfModules.pushforward.{u} φ)).inv ≫
    HomologicalComplex.cyclesMap (pushforwardSheafHomComplexIso F φ K M).hom n

/-- `pushforwardCyclesMap` is the restriction of `pushforwardSheafHomComplexIso` to cocycles. -/
lemma pushforwardCyclesMap_iCycles :
    pushforwardCyclesMap F φ K M n ≫
        (sheafHomComplex Y ((pushforwardComplex F φ).obj K)
          ((pushforwardComplex F φ).obj M)).obj.iCycles n =
      (SheafOfModules.pushforward.{u} φ).map ((sheafHomComplex X K M).obj.iCycles n) ≫
        (pushforwardSheafHomComplexIso F φ K M).hom.f n := by
  have hi := (Iso.inv_comp_eq _).2 (ShortComplex.mapCyclesIso_hom_iCycles
    ((sheafHomComplex X K M).obj.sc n) (SheafOfModules.pushforward.{u} φ)).symm
  exact (Category.assoc _ _ _).trans ((congrArg _ (HomologicalComplex.cyclesMap_i _ n)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hi)))

/-- `pushforwardHomologyIso` and `pushforwardCyclesMap` commute with the projections from cocycles
to cohomology. -/
lemma map_homologyπ_pushforwardHomologyIso :
    (SheafOfModules.pushforward.{u} φ).map ((sheafHomComplex X K M).obj.homologyπ n) ≫
        (pushforwardHomologyIso F φ K M n).hom =
      pushforwardCyclesMap F φ K M n ≫
        (sheafHomComplex Y ((pushforwardComplex F φ).obj K)
          ((pushforwardComplex F φ).obj M)).obj.homologyπ n := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (DCAG.Homology.map_homologyπ_exactHomologyIso_inv_app _ n _)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg _
    (HomologicalComplex.homologyπ_naturality _ n)).trans (Category.assoc _ _ _).symm)

/-- `pushforwardCyclesMap_iCycles` on sections. -/
lemma pushforwardCyclesMap_iCycles_apply (V : Y.C)
    (x : ((sheafHomComplex X K M).obj.cycles n).val.obj (op (F.obj V))) :
    ((sheafHomComplex Y ((pushforwardComplex F φ).obj K)
        ((pushforwardComplex F φ).obj M)).obj.iCycles n).val.app (op V)
          ((pushforwardCyclesMap F φ K M n).val.app (op V) x) =
      ((pushforwardSheafHomComplexIso F φ K M).hom.f n).val.app (op V)
        (((sheafHomComplex X K M).obj.iCycles n).val.app (op (F.obj V)) x) :=
  congrArg (fun z ↦ (SheafOfModules.Hom.val z).app (op V) x)
    (pushforwardCyclesMap_iCycles F φ K M n)

/-- `map_homologyπ_pushforwardHomologyIso` on sections. -/
lemma pushforwardHomologyIso_homologyπ_apply (V : Y.C)
    (x : ((sheafHomComplex X K M).obj.cycles n).val.obj (op (F.obj V))) :
    (pushforwardHomologyIso F φ K M n).hom.val.app (op V)
        (((sheafHomComplex X K M).obj.homologyπ n).val.app (op (F.obj V)) x) =
      ((sheafHomComplex Y ((pushforwardComplex F φ).obj K)
        ((pushforwardComplex F φ).obj M)).obj.homologyπ n).val.app (op V)
          ((pushforwardCyclesMap F φ K M n).val.app (op V) x) :=
  congrArg (fun z ↦ (SheafOfModules.Hom.val z).app (op V) x)
    (map_homologyπ_pushforwardHomologyIso F φ K M n)

/-- Two sections of the cocycles with the same image in the complex have the same class. -/
private lemma homologyπ_app_eq_of_iCycles_app_eq
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) (V : Y.C)
    {a b : (E.cycles n).val.obj (op V)}
    (h : (E.iCycles n).val.app (op V) a = (E.iCycles n).val.app (op V) b) :
    (E.homologyπ n).val.app (op V) a = (E.homologyπ n).val.app (op V) b :=
  congrArg _ (DCAG.SheafOfModules.injective_app_of_mono (E.iCycles n) (op V) h)

/-- `pushforwardHomologyIso` is compatible with the product of the classes of two cocycles. -/
private lemma pushforwardHomologyIso_homologyMul_of_cycles (i j : ℤ) (V : Y.C)
    (a : ((endComplex X P).cycles i).val.obj (op (F.obj V)))
    (b : ((endComplex X P).cycles j).val.obj (op (F.obj V))) :
    (pushforwardHomologyIso F φ P P (i + j)).hom.val.app (op V)
        ((homologyMul X P P P i j).app (op (F.obj V))
          (((endComplex X P).homologyπ i).val.app (op (F.obj V)) a)
          (((endComplex X P).homologyπ j).val.app (op (F.obj V)) b)) =
      (homologyMul Y ((pushforwardComplex F φ).obj P) ((pushforwardComplex F φ).obj P)
          ((pushforwardComplex F φ).obj P) i j).app (op V)
        ((pushforwardHomologyIso F φ P P i).hom.val.app (op V)
          (((endComplex X P).homologyπ i).val.app (op (F.obj V)) a))
        ((pushforwardHomologyIso F φ P P j).hom.val.app (op V)
          (((endComplex X P).homologyπ j).val.app (op (F.obj V)) b)) := by
  rw [homologyMul_app_homologyπ, pushforwardHomologyIso_homologyπ_apply,
    pushforwardHomologyIso_homologyπ_apply, pushforwardHomologyIso_homologyπ_apply,
    homologyMul_app_homologyπ]
  refine homologyπ_app_eq_of_iCycles_app_eq _ _ V ?_
  rw [pushforwardCyclesMap_iCycles_apply, iCycles_cycleComposition_pureSection,
    iCycles_cycleComposition_pureSection, pushforwardCyclesMap_iCycles_apply,
    pushforwardCyclesMap_iCycles_apply]
  exact pushforwardSheafHomComplexIso_compositionSection F φ P P P V i j (i + j) rfl _ _

/-- `pushforwardHomologyIso` sends the class of the identity to the class of the identity. -/
theorem pushforwardHomologyIso_homologyOne (V : Y.C) :
    (pushforwardHomologyIso F φ P P 0).hom.val.app (op V)
        ((homologyOne X P).val (op (F.obj V))) =
      (homologyOne Y ((pushforwardComplex F φ).obj P)).val (op V) := by
  rw [homologyOne_eval, pushforwardHomologyIso_homologyπ_apply, homologyOne_eval]
  refine homologyπ_app_eq_of_iCycles_app_eq _ _ V ?_
  rw [pushforwardCyclesMap_iCycles_apply, iCycles_oneCycle, iCycles_oneCycle,
    pushforwardSheafHomComplexIso_idSection]

/-- `pushforwardHomologyIso` is compatible with the product. -/
theorem pushforwardHomologyIso_homologyMul (i j : ℤ) (V : Y.Cᵒᵖ)
    (x : ((endComplex X P).homology i).val.obj (op (F.obj V.unop)))
    (y : ((endComplex X P).homology j).val.obj (op (F.obj V.unop))) :
    (pushforwardHomologyIso F φ P P (i + j)).hom.val.app V
        ((homologyMul X P P P i j).app (op (F.obj V.unop)) x y) =
      (homologyMul Y ((pushforwardComplex F φ).obj P) ((pushforwardComplex F φ).obj P)
          ((pushforwardComplex F φ).obj P) i j).app V
        ((pushforwardHomologyIso F φ P P i).hom.val.app V x)
        ((pushforwardHomologyIso F φ P P j).hom.val.app V y) := by
  have := preservesEpimorphisms_of_preservesColimitsOfShape (SheafOfModules.pushforward.{u} φ)
  have hs (k : ℤ) : PresheafOfModules.IsLocallySurjective Y.J
      ((SheafOfModules.pushforward.{u} φ).map ((endComplex X P).homologyπ k)).val :=
    DCAG.SheafOfModules.ImageSubsheaf.isLocallySurjective_of_epi _
  refine eq_of_forall_lift₃ Y
    (((endComplex Y ((pushforwardComplex F φ).obj P)).homology (i + j)).isSheaf.isSeparated)
    ((SheafOfModules.pushforward.{u} φ).map ((endComplex X P).homologyπ i)).val
    ((SheafOfModules.pushforward.{u} φ).map ((endComplex X P).homologyπ j)).val
    ((SheafOfModules.pushforward.{u} φ).map ((endComplex X P).homologyπ j)).val x y y _ _
    fun {W} f a b _ ha hb _ ↦ ?_
  refine (PresheafOfModules.naturality_apply (pushforwardHomologyIso F φ P P (i + j)).hom.val f
    _).symm.trans (Eq.trans ?_ (DCAG.BilinearMap.naturality _ f _ _).symm)
  refine Eq.trans ?_ (congrArg₂ (fun s t ↦ (homologyMul Y _ _ _ i j).app W s t)
    ((congrArg ((pushforwardHomologyIso F φ P P i).hom.val.app W) ha).trans
      (PresheafOfModules.naturality_apply (pushforwardHomologyIso F φ P P i).hom.val f x))
    ((congrArg ((pushforwardHomologyIso F φ P P j).hom.val.app W) hb).trans
      (PresheafOfModules.naturality_apply (pushforwardHomologyIso F φ P P j).hom.val f y)))
  refine (congrArg ((pushforwardHomologyIso F φ P P (i + j)).hom.val.app W) ?_).trans
    (pushforwardHomologyIso_homologyMul_of_cycles F φ P i j W.unop a b)
  exact (DCAG.BilinearMap.naturality (homologyMul X P P P i j) (F.map f.unop).op x y).trans
    (congrArg₂ (fun s t ↦ (homologyMul X P P P i j).app (op (F.obj W.unop)) s t) ha.symm hb.symm)

/-- The homomorphism of graded algebras `F_* H*(SheafHom(P, P)) ⟶ H*(SheafHom(F_* P, F_* P))`. -/
def pushforwardHomologyGradedAlgebraHom :
    SheafOfModules.GradedAlgebra.UnitalHom
      (SheafOfModules.GradedAlgebra.pushforward φ (homologyGradedAlgebra X P))
      (homologyGradedAlgebra Y ((pushforwardComplex F φ).obj P)) where
  app n := (pushforwardHomologyIso F φ P P n).hom
  map_mul i j V x y := pushforwardHomologyIso_homologyMul F φ P i j V x y
  map_one V := pushforwardHomologyIso_homologyOne F φ P V.unop

/-- `pushforwardHomologyGradedAlgebraHom` is an isomorphism in every degree. -/
instance isIso_pushforwardHomologyGradedAlgebraHom_app :
    IsIso ((pushforwardHomologyGradedAlgebraHom F φ P).app n) :=
  (pushforwardHomologyIso F φ P P n).isIso_hom

end Pushforward

section Slice

variable (X : RingedSite.{u, u, u}) (U : X.C)
  (P : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The homomorphism of graded algebras `H*(SheafHom(P, P))|_U ⟶ H*(SheafHom(P|_U, P|_U))`. -/
def homologyGradedAlgebraOverHom :
    SheafOfModules.GradedAlgebra.UnitalHom ((homologyGradedAlgebra X P).over U)
      (homologyGradedAlgebra (X.over U) (restrictComplex X P U)) where
  app n := (pushforwardHomologyIso (overForget X U) (overRingHom X U) P P n).hom
  map_mul i j V x y :=
    pushforwardHomologyIso_homologyMul (overForget X U) (overRingHom X U) P i j V x y
  map_one V := pushforwardHomologyIso_homologyOne (overForget X U) (overRingHom X U) P V.unop

/-- `homologyGradedAlgebraOverHom` is an isomorphism in every degree. -/
instance isIso_homologyGradedAlgebraOverHom_app (n : ℤ) :
    IsIso ((homologyGradedAlgebraOverHom X U P).app n) :=
  (pushforwardHomologyIso (overForget X U) (overRingHom X U) P P n).isIso_hom

end Slice

end AlgebraicGeometry.RingedSite

end
