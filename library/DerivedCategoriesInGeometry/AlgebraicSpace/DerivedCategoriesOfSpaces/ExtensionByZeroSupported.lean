/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ExtensionByZeroSupported.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardOfSupportedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# The support of the extension by zero along an étale morphism

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces.  If the support of `G` lies in the
preimage of `T ⊆ |Y|`, then the support of `f_! G` lies in `T`.

## Main results

* `AlgebraicGeometry.Space.mem_supportOfSheaf_iff_exists_not_isZero_sheafFiber`: the support in
  terms of the fibres at geometric points.
* `AlgebraicGeometry.Space.supportOfSheaf_abelianEtaleExtensionByZero_subset`,
  `AlgebraicGeometry.Space.supportOfSheaf_toSheaf_etaleModuleLowerShriek_subset`

## References

* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The stalk of an abelian sheaf at a geometric point, as a set, has one element if and only if the
fibre at the corresponding point of the site is zero. -/
theorem subsingleton_stalkSet_iff_isZero_sheafFiber {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (x : GeometricPoint B S hS F)
    (G : Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}) :
    Subsingleton (stalkSet x (G.obj ⋙ forget AddCommGrpCat.{u})) ↔
      IsZero ((etaleSitePoint B S hS F x hF).sheafFiber.obj G) := by
  let p := etaleSitePoint B S hS F x hF
  let D := (Functor.Elements.π p.fiber).op ⋙ G.obj
  let e₀ : (D ⋙ forget AddCommGrpCat.{u}).ColimitType ≃
      stalkSet x (G.obj ⋙ forget AddCommGrpCat.{u}) :=
    { toFun := Quot.map
        (fun a ↦ ⟨op ((fiberElementsToNeighborhood B S hS F x).obj a.1.unop), a.2⟩)
        (by
          rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
          exact ⟨((fiberElementsToNeighborhood B S hS F x).map f.unop).op, h⟩)
      invFun := Quot.map
        (fun a ↦ ⟨op ((neighborhoodToFiberElements B S hS F x).obj a.1.unop), a.2⟩)
        (by
          rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
          exact ⟨((neighborhoodToFiberElements B S hS F x).map f.unop).op, h⟩)
      left_inv := fun a ↦ by induction a using Quot.inductionOn; rfl
      right_inv := fun a ↦ by induction a using Quot.inductionOn; rfl }
  have hc := (Types.isColimit_iff_coconeTypesIsColimit _).1
    ⟨isColimitOfPreserves (forget AddCommGrpCat.{u}) (colimit.isColimit D)⟩
  let e : stalkSet x (G.obj ⋙ forget AddCommGrpCat.{u}) ≃ ToType (p.sheafFiber.obj G) :=
    e₀.symm.trans hc.equiv
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  exact e.subsingleton_congr

/-- A coproduct of zero abelian groups is zero. -/
theorem isZero_sigma_of_forall_isZero {I : Type u} (K : I → AddCommGrpCat.{u})
    (h : ∀ i, IsZero (K i)) : IsZero (∐ K) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i ↦ (h i).eq_of_src _ _

/-- A point lies in the support of an abelian sheaf if and only if the fibre at some geometric point
over it is not zero. -/
theorem mem_supportOfSheaf_iff_exists_not_isZero_sheafFiber (Z : AlgebraicSpaces B S hS)
    (G : Sheaf (SmallEtale.topology B S hS Z.1) AddCommGrpCat.{u}) (pt : points B S hS Z.1) :
    pt ∈ supportOfSheaf B S hS Z.1 G ↔
      ∃ p : GeometricPoint B S hS Z.1, p.LiesOver pt ∧
        ¬ IsZero ((etaleSitePoint B S hS Z.1 p Z.2).sheafFiber.obj G) := by
  simp only [mem_supportOfSheaf_iff_exists, subsingleton_stalkSet_iff_isZero_sheafFiber B S hS Z.2]

/-- The fibre of an abelian sheaf at a geometric point whose image is outside the support is zero.
-/
theorem isZero_sheafFiber_of_image_notMem_supportOfSheaf (Z : AlgebraicSpaces B S hS)
    (G : Sheaf (SmallEtale.topology B S hS Z.1) AddCommGrpCat.{u}) (p : GeometricPoint B S hS Z.1)
    (hp : p.image ∉ supportOfSheaf B S hS Z.1 G) :
    IsZero ((etaleSitePoint B S hS Z.1 p Z.2).sheafFiber.obj G) := by
  by_contra h
  exact hp ((mem_supportOfSheaf_iff_exists_not_isZero_sheafFiber B S hS Z G _).2 ⟨p, rfl, h⟩)

/-- The support of an abelian sheaf is contained in that of an isomorphic sheaf. -/
private theorem supportOfSheaf_subset_of_isIso (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    {F G : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{u}} (e : F ≅ G) :
    supportOfSheaf B S hS X F ⊆ supportOfSheaf B S hS X G :=
  have : Mono e.hom := ⟨fun a b h ↦ (e.cancel_iso_hom_right a b).1 h⟩
  supportOfSheaf_subset_of_mono B S hS X hX e.hom

section Etale

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- Let `f : X ⟶ Y` be étale.  If the support of an abelian sheaf `G` on `X` lies in the preimage of
`T ⊆ |Y|`, then the support of `f_! G` lies in `T`. -/
theorem supportOfSheaf_abelianEtaleExtensionByZero_subset
    (G : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) (T : Set (points B S hS Y.1))
    (hG : supportOfSheaf B S hS X.1 G ⊆ pointsMap B S hS X.1 f.hom ⁻¹' T) :
    supportOfSheaf B S hS Y.1 ((abelianEtaleExtensionByZero B S hS f hf).obj G) ⊆ T := by
  intro pt hpt
  obtain ⟨p, rfl, hp⟩ := (mem_supportOfSheaf_iff_exists_not_isZero_sheafFiber B S hS Y _ pt).1 hpt
  by_contra hT
  refine hp (IsZero.of_iso (isZero_sigma_of_forall_isZero _ fun t ↦ ?_)
    (EtaleShriekStalk.stalkExtensionByZeroIso B S hS f hf p G))
  refine isZero_sheafFiber_of_image_notMem_supportOfSheaf B S hS X G _ fun h ↦ hT ?_
  have h' := hG h
  rwa [Set.mem_preimage, ← geometricPointMap_image, geometricPointMap_liftGeometricPoint] at h'

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

/-- Let `f : X ⟶ Y` be étale.  If the support of an `𝒪_X`-module `M` lies in the preimage of `T ⊆
|Y|`, then the support of `f_! M` lies in `T`. -/
theorem supportOfSheaf_toSheaf_etaleModuleLowerShriek_subset
    (M : Modules.{u, u} B S hS X.1 X.2) (T : Set (points B S hS Y.1))
    (hM : supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj M) ⊆
      pointsMap B S hS X.1 f.hom ⁻¹' T) :
    supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj
      ((etaleModuleLowerShriek B S hS f hf).obj M)) ⊆ T :=
  (supportOfSheaf_subset_of_isIso B S hS Y.1 Y.2
    ((etaleModuleShriekForgetIso B S hS f hf).app M).symm).trans
    (supportOfSheaf_abelianEtaleExtensionByZero_subset B S hS f hf _ T hM)

end Etale

end AlgebraicGeometry.Space
