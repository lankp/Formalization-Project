/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
QuasiCoherentCohomologyUnderFlatRestrictions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherenceOnAChaoticSite
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherentObjects
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorsTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-coherent objects and quasi-coherent cohomology

Let `C` be a category with the chaotic topology and `O` a sheaf of commutative rings on `C`. If the
restriction maps of `O` are flat, then `QC(O)` is the category of the objects of `D(O)` with
quasi-coherent cohomology sheaves.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentCohomology.isIso_comparison_iff`: over an exact base change
  the comparison map is an isomorphism if and only if it is one on cohomology.
* `DCAG.ModulesOnACategory.QuasiCoherentCohomology.isQC_iff_hasQuasicoherentCohomology`: if the
  restriction maps of `O` are flat, `QC(O)` consists of the objects with quasi-coherent cohomology
  ([Stacks, Tag 0GZR]).

## References

* [Stacks Project, Tag 0GZR](https://stacks.math.columbia.edu/tag/0GZR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open DCAG.ModulesOnACategory.QuasiCoherentEquivalence

namespace DCAG.ModulesOnACategory.QuasiCoherentCohomology

universe w u v r

section Mate

variable {A B : Type*} [Category A] [Category B]

/-- Let `F` and `F'` be left adjoint to `G`. The transpose of a morphism `X ⟶ G Y` under one
adjunction is an isomorphism if and only if that under the other is. -/
lemma isIso_homEquiv_symm_iff {F F' : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G)
    {X : A} {Y : B} (f : X ⟶ G.obj Y) :
    IsIso ((adj.homEquiv X Y).symm f) ↔ IsIso ((adj'.homEquiv X Y).symm f) := by
  have h : (adj.homEquiv X Y).symm f =
      (adj.leftAdjointUniq adj').hom.app X ≫ (adj'.homEquiv X Y).symm f := by
    simp only [Adjunction.homEquiv_counit]
    rw [← adj'.leftAdjointUniq_hom_app_counit adj Y]
    simp only [← Category.assoc]
    rw [← NatTrans.naturality]
    simp
  rw [h]
  exact isIso_comp_left_iff _ _

end Mate

section Derived

variable {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category B] [Abelian B] [HasDerivedCategory B]

/-- The morphism of derived functors that `α : F ⟶ G` induces is an isomorphism at `K` if and only
if `α` is one at every cohomology object of `K`. -/
private lemma isIso_mapDerivedNatTrans_iff {F G : A ⥤ B} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : F ⟶ G) (K : DerivedCategory A) :
    IsIso ((derivedNatTrans _ _ α).app K) ↔
      ∀ n : ℤ, IsIso (α.app ((DerivedCategory.homologyFunctor A n).obj K)) := by
  have e : DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage K) ≅ K :=
    DerivedCategory.Q.objObjPreimageIso K
  rw [← NatTrans.isIso_app_iff_of_iso (derivedNatTrans _ _ α) e]
  have he (n : ℤ) := NatTrans.isIso_app_iff_of_iso α
    ((DerivedCategory.homologyFunctor A n).mapIso e)
  simp only [← he]
  simp only [derivedNatTrans, Localization.liftNatTrans_app, whiskerRight_app,
    isIso_comp_left_iff, isIso_comp_right_iff, DerivedCategory.isIso_Q_map_iff_quasiIso,
    quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]
  refine forall_congr' fun n ↦ ?_
  have hn := NatTrans.isIso_app_iff_of_iso α
    ((DerivedCategory.homologyFunctorFactors A n).app (DerivedCategory.Q.objPreimage K))
  dsimp only [Functor.comp_obj] at hn
  rw [hn]
  change IsIso (ShortComplex.homologyMap
    (((DerivedCategory.Q.objPreimage K).sc n).mapNatTrans α)) ↔ _
  rw [ShortComplex.homologyMap_mapNatTrans, isIso_comp_left_iff, isIso_comp_right_iff]
  exact Iff.rfl

/-- The transpose of a morphism of complexes under the derived adjunction is the image of its
transpose under the adjunction on complexes. -/
private lemma mapDerivedCategory_homEquiv_symm {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G)
    (P : CochainComplex A ℤ) (T : CochainComplex B ℤ)
    (f : P ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj T) :
    (((Adjunction.mapDerivedCategory adj).homEquiv
      (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj T)).symm
        (DerivedCategory.Q.map f ≫ G.mapDerivedCategoryFactors.inv.app T)) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map (((adj.mapHomologicalComplex (ComplexShape.up ℤ)).homEquiv
          P T).symm f) := by
  simp only [Adjunction.homEquiv_counit]
  dsimp only [Adjunction.mapDerivedCategory]
  rw [Adjunction.localization_counit_app]
  dsimp only [CatCommSq.iso, Iso.symm_inv]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]
  exact F.mapDerivedCategoryFactors_hom_naturality_assoc f _

end Derived

section Comparison

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})

attribute [local instance] HasDerivedCategory.standard

/-- The base change map on sections `M(V) ⊗_{O(V)} O(U) ⟶ M(U)` for `a : V ⟶ U` in `Cᵒᵖ`, natural in
`M`: the adjoint transpose of the restriction map. Any left adjoint of restriction of scalars can be
used. -/
def sectionsBaseChange {U V : Cᵒᵖ} (a : V ⟶ U)
    {E : ModuleCat.{max u v r w} (O.obj V) ⥤ ModuleCat.{max u v r w} (O.obj U)}
    (adj : E ⊣ ModuleCat.restrictScalars.{max u v r w} (O.map a).hom) :
    PresheafOfModules.evaluation.{max u v r w} O V ⋙ E ⟶
      PresheafOfModules.evaluation.{max u v r w} O U where
  app M := (adj.homEquiv _ _).symm (M.map a)
  naturality {M N} φ :=
    ((adj.homEquiv_naturality_left_symm
        ((PresheafOfModules.evaluation.{max u v r w} O V).map φ) (N.map a)).symm.trans
      ((congrArg (fun x ↦ (adj.homEquiv (M.obj V) (N.obj U)).symm x)
          ((PresheafOfModules.restriction O a).naturality φ)).trans
        (adj.homEquiv_naturality_right_symm (M.map a)
          ((PresheafOfModules.evaluation.{max u v r w} O U).map φ))))

/-- The transpose of the restriction map of a complex is the base change map in every degree. -/
private lemma homEquiv_symm_mapHomologicalComplex_restriction {U V : Cᵒᵖ} (a : V ⟶ U)
    {E : ModuleCat.{max u v r w} (O.obj V) ⥤ ModuleCat.{max u v r w} (O.obj U)}
    [E.Additive] (adj : E ⊣ ModuleCat.restrictScalars.{max u v r w} (O.map a).hom)
    (P : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) :
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).homEquiv
          (((PresheafOfModules.evaluation.{max u v r w} O V).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)
          (((PresheafOfModules.evaluation.{max u v r w} O U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)).symm
        ((NatTrans.mapHomologicalComplex (PresheafOfModules.restriction O a)
          (ComplexShape.up ℤ)).app P) =
      (NatTrans.mapHomologicalComplex (sectionsBaseChange.{w} O a adj)
        (ComplexShape.up ℤ)).app P :=
  rfl

/-- The comparison map at a complex is an isomorphism if and only if the derived base change map of
sections is. -/
private lemma isIso_comparison_Q_iff {U V : Cᵒᵖ} (a : V ⟶ U)
    {E : ModuleCat.{max u v r w} (O.obj V) ⥤ ModuleCat.{max u v r w} (O.obj U)}
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (adj : E ⊣ ModuleCat.restrictScalars.{max u v r w} (O.map a).hom)
    (bc : BaseChangeData.{w} O) (P : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) :
    IsIso (comparison.{w} bc a (DerivedCategory.Q.obj P)) ↔
      IsIso ((derivedNatTrans _ _ (sectionsBaseChange.{w} O a adj)).app
        (DerivedCategory.Q.obj P)) := by
  unfold comparison
  rw [isIso_homEquiv_symm_iff (bc.baseChangeAdj a) (Adjunction.mapDerivedCategory adj),
    restrictionMap_Q]
  simp only [← Category.assoc, Adjunction.homEquiv_naturality_right_symm, isIso_comp_right_iff]
  rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, isIso_comp_left_iff]
  dsimp only [Functor.comp_obj]
  rw [mapDerivedCategory_homEquiv_symm, homEquiv_symm_mapHomologicalComplex_restriction]
  simp only [derivedNatTrans, Localization.liftNatTrans_app, whiskerRight_app,
    isIso_comp_left_iff, isIso_comp_right_iff]

/-- Let `E` be an exact left adjoint of restriction of scalars along `O(V) → O(U)`. The comparison
map at `K` is an isomorphism if and only if the base change map of sections is one at every
cohomology module of `K`. -/
lemma isIso_comparison_iff {U V : Cᵒᵖ} (a : V ⟶ U)
    {E : ModuleCat.{max u v r w} (O.obj V) ⥤ ModuleCat.{max u v r w} (O.obj U)}
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (adj : E ⊣ ModuleCat.restrictScalars.{max u v r w} (O.map a).hom)
    (bc : BaseChangeData.{w} O) (K : DMod.{w} O) :
    IsIso (comparison.{w} bc a K) ↔
      ∀ n : ℤ, IsIso ((sectionsBaseChange.{w} O a adj).app
        ((DerivedCategory.homologyFunctor (PresheafOfModules.{max u v r w} O) n).obj K)) := by
  refine Iff.trans ?_ (isIso_mapDerivedNatTrans_iff (sectionsBaseChange.{w} O a adj) K)
  rw [show comparison.{w} bc a K = (comparisonNatTrans.{w} bc a).app K from rfl,
    ← NatTrans.isIso_app_iff_of_iso (comparisonNatTrans.{w} bc a)
      (DerivedCategory.Q.objObjPreimageIso K),
    ← NatTrans.isIso_app_iff_of_iso (derivedNatTrans _ _ (sectionsBaseChange.{w} O a adj))
      (DerivedCategory.Q.objObjPreimageIso K)]
  exact isIso_comparison_Q_iff O a adj bc _

end Comparison

section RingedSite

open _root_.AlgebraicGeometry

/-- The sections of the sheaf of rings of a ringed site form a commutative ring. -/
@[instance_reducible]
private instance sectionCommRing (X : RingedSite.{u, v, r}) (U : X.Cᵒᵖ) :
    CommRing ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) :=
  { (inferInstance : Ring ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U)) with
    mul_comm := fun x y ↦
      mul_comm (show X.O.obj.obj U from x) (show X.O.obj.obj U from y) }

/-- Extension of scalars along a restriction map is left adjoint to restriction of scalars. -/
private def extendScalarsAdj (X : RingedSite.{u, v, r}) {U V : X.Cᵒᵖ} (a : V ⟶ U) :
    ModuleCat.extendScalars.{r, r, max u v r w}
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map a).hom ⊣
      ModuleCat.restrictScalars.{max u v r w}
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map a).hom :=
  ModuleCat.extendRestrictScalarsAdj.{max u v w, r, r}
    ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map a).hom

/-- Extension of scalars is additive. -/
private instance extendScalarsAdditive (X : RingedSite.{u, v, r}) {U V : X.Cᵒᵖ} (a : V ⟶ U) :
    (ModuleCat.extendScalars.{r, r, max u v r w}
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map a).hom).Additive :=
  ModuleCat.additive_extendScalars.{r, r, max u v r w} _

/-- Extension of scalars preserves finite colimits. -/
private instance extendScalarsPreservesFiniteColimits (X : RingedSite.{u, v, r})
    {U V : X.Cᵒᵖ} (a : V ⟶ U) :
    PreservesFiniteColimits
      (ModuleCat.extendScalars.{r, r, max u v r w}
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map a).hom) := by
  have : PreservesColimitsOfSize.{0, 0}
      (ModuleCat.extendScalars.{r, r, max u v r w}
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map a).hom) :=
    (extendScalarsAdj.{w} X a).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- The cohomology sheaves of the object `K` of `D(O)` are quasi-coherent. -/
def hasQuasicoherentCohomology (X : RingedSite.{u, v, r})
    (K : DMod.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) : Prop :=
  ∀ n : ℤ, ∃ hM : Presheaf.IsSheaf X.J ((DerivedCategory.homologyFunctor
      (PresheafOfModules.{max u v r w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) n).obj
        K).presheaf,
    (⟨_, hM⟩ : SheafOfModules.{max u v r w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).IsQuasicoherentOnSite

/-- Let `O` be a sheaf of commutative rings on a category with the chaotic topology, and let the
restriction maps of `O` be flat. An object of `D(O)` is in `QC(O)` if and only if its cohomology is
quasi-coherent. -/
@[stacks 0GZR]
theorem isQC_iff_hasQuasicoherentCohomology (X : RingedSite.{u, v, r}) (hX : X.J = ⊥)
    (hflat : ∀ {U V : X.Cᵒᵖ} (a : V ⟶ U), RingHom.Flat (X.O.obj.map a).hom)
    (bc : BaseChangeData.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
    (K : DMod.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    IsQC.{w} bc K ↔ hasQuasicoherentCohomology.{w} X K := by
  have hpl : ∀ {U V : X.Cᵒᵖ} (a : V ⟶ U), PreservesFiniteLimits
      (ModuleCat.extendScalars.{r, r, max u v r w}
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map a).hom) :=
    fun a ↦ ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{r, max u v w} _ (hflat a)
  constructor
  · intro h n
    refine ⟨hX.symm.subst (motive := fun J ↦ Presheaf.IsSheaf J
      ((DerivedCategory.homologyFunctor
        (PresheafOfModules.{max u v r w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) n).obj
          K).presheaf)
      (Presheaf.isSheaf_bot _), ?_⟩
    rw [DCAG.ModulesOnACategory.isQuasicoherentOnSite_iff_isUniversalArrow.{u, v, r, w} hX]
    intro U V a
    exact (Functor.isUniversalArrow_iff_isIso (extendScalarsAdj.{w} X a) _).mpr
      ((isIso_comparison_iff _ a _ bc K).mp (h a) n)
  · intro h U V a
    refine (isIso_comparison_iff _ a (extendScalarsAdj.{w} X a) bc K).mpr fun n ↦ ?_
    obtain ⟨hM, hQC⟩ := h n
    rw [DCAG.ModulesOnACategory.isQuasicoherentOnSite_iff_isUniversalArrow.{u, v, r, w}
      hX] at hQC
    exact (Functor.isUniversalArrow_iff_isIso (extendScalarsAdj.{w} X a) _).mp (hQC a)

end RingedSite

end DCAG.ModulesOnACategory.QuasiCoherentCohomology

end
