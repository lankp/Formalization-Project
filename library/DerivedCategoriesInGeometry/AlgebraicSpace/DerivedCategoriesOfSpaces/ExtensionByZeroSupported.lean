/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ExtensionByZeroSupported.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardOfSupportedPerfect
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction

/-!
# Extension by zero of objects supported on the closed complement of an elementary square

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over a scheme `S`.  The stalk of the
extension by zero `f_!G` at a geometric point `x̄` of `Y` is the direct sum of the stalks of `G`
at the lifts of `x̄` (Equation 08GU).  This file draws the consequences of that formula for
supports, and specializes them to an elementary distinguished square `(U ⊆ X, j : V ⟶ X)` with
`T = |X| \ |U|`, where every geometric point over `T` has exactly one lift to `V`:

* the support of `f_!G` lies in `T` as soon as that of `G` lies in `f^{-1}T`;
* for `G` supported on `j^{-1}T` the unit `G ⟶ (j_!G)|_V` is an isomorphism — clause (2)(a) of
  Stacks 08GG — and `(j_!G)|_U = 0`;
* for `F` supported on `T` the counit `j_!(F|_V) ⟶ F` is an isomorphism.

All of these hold for modules and, by exactness of `j_!` and of restriction, degreewise for
objects of the derived categories.

## Main results

* `AlgebraicGeometry.Space.subsingleton_stalkSet_iff_isZero_sheafFiber`: the set-valued stalk of
  Stacks 04JY, through which `AlgebraicGeometry.Space.supportOfSheaf` is defined, is trivial
  exactly when the fibre at the point of the site of Stacks 04K0 vanishes.
* `AlgebraicGeometry.Space.supportOfSheaf_abelianEtaleExtensionByZero_subset` and
  `AlgebraicGeometry.Space.cohomologySupportedOn_etaleModuleLowerShriek_mapDerivedCategory`:
  Equation 08GU on supports, for sheaves and for derived objects.
* `isIso_etaleModuleLowerShriekAdjunction_unit_app_of_supportOfSheaf_subset` and
  `..._counit_app_...`, in the namespace `AlgebraicGeometry.Space`: the unit and counit of
  `f_! ⊣ f^*` on supported modules.
* `CategoryTheory.Adjunction.isIso_homologyFunctor_map_mapDerivedCategory_counit_app` and
  `..._unit_app`: the unit and counit of `CategoryTheory.Adjunction.mapDerivedCategory`, degree by
  degree.

## Implementation notes

The extension by zero is the one the library constructs,
`AlgebraicGeometry.Space.etaleModuleLowerShriek`, with its adjunction
`AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction`; on derived categories the adjunction
is `CategoryTheory.Adjunction.mapDerivedCategory` of it, both functors being exact (Stacks 03DJ).
The stalk computations are done on underlying abelian sheaves, at the points
`AlgebraicGeometry.Space.etaleSitePoint`, where Equation 08GU and Equation 08GT are available, and
are carried to modules through Tag 0798.  The source proves clause (2)(a) by a base change of the
square to `V`; at the level of stalks it is immediate, and that is the proof given here.

## References

* [Stacks Project, Tag 08GG](https://stacks.math.columbia.edu/tag/08GG)
* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
* [Stacks Project, Tag 08GT](https://stacks.math.columbia.edu/tag/08GT)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The set-valued geometric stalk and the fibre at the point of the site agree on
vanishing.**  Both are filtered colimits of the same sections, over the small étale
neighbourhoods of `x̄` and over the elements of the geometric fibre respectively, and those two
index categories are isomorphic. -/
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
        (fun a => ⟨op ((fiberElementsToNeighborhood B S hS F x).obj a.1.unop), a.2⟩)
        (by
          rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
          exact ⟨((fiberElementsToNeighborhood B S hS F x).map f.unop).op, h⟩)
      invFun := Quot.map
        (fun a => ⟨op ((neighborhoodToFiberElements B S hS F x).obj a.1.unop), a.2⟩)
        (by
          rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
          exact ⟨((neighborhoodToFiberElements B S hS F x).map f.unop).op, h⟩)
      left_inv := fun a => by induction a using Quot.inductionOn; rfl
      right_inv := fun a => by induction a using Quot.inductionOn; rfl }
  have hc := (Types.isColimit_iff_coconeTypesIsColimit _).1
    ⟨isColimitOfPreserves (forget AddCommGrpCat.{u}) (colimit.isColimit D)⟩
  let e : stalkSet x (G.obj ⋙ forget AddCommGrpCat.{u}) ≃ ToType (p.sheafFiber.obj G) :=
    e₀.symm.trans hc.equiv
  rw [isZero_addCommGrpCat_iff_subsingleton]
  exact e.subsingleton_congr

/-- A coproduct of zero abelian groups is zero. -/
theorem isZero_sigma_of_forall_isZero {I : Type u} (K : I → AddCommGrpCat.{u})
    (h : ∀ i, IsZero (K i)) : IsZero (∐ K) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i => (h i).eq_of_src _ _

/-- **Stacks 04KA through the points of the site.**  A point lies in the support of an abelian
sheaf exactly when the fibre of the sheaf at some geometric point above it is nonzero. -/
theorem mem_supportOfSheaf_iff_exists_not_isZero_sheafFiber (Z : AlgebraicSpaces B S hS)
    (G : Sheaf (SmallEtale.topology B S hS Z.1) AddCommGrpCat.{u}) (pt : points B S hS Z.1) :
    pt ∈ supportOfSheaf B S hS Z.1 G ↔
      ∃ p : GeometricPoint B S hS Z.1, p.LiesOver pt ∧
        ¬ IsZero ((etaleSitePoint B S hS Z.1 p Z.2).sheafFiber.obj G) := by
  simp only [mem_supportOfSheaf_iff_exists, subsingleton_stalkSet_iff_isZero_sheafFiber B S hS Z.2]

/-- The fibre of an abelian sheaf at a geometric point whose image is outside the support
vanishes. -/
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
  supportOfSheaf_subset_of_mono B S hS X hX e.hom

section Etale

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- **Equation 08GU, on supports.**  If the support of an abelian sheaf `G` on `X` lies in the
inverse image of `T ⊆ |Y|` along an étale morphism `f : X ⟶ Y`, then the support of `f_!G`
lies in `T`: the stalk of `f_!G` at a geometric point is the direct sum of the stalks of `G` at
its lifts. -/
theorem supportOfSheaf_abelianEtaleExtensionByZero_subset
    (G : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) (T : Set (points B S hS Y.1))
    (hG : supportOfSheaf B S hS X.1 G ⊆ pointsMap B S hS X.1 f.hom ⁻¹' T) :
    supportOfSheaf B S hS Y.1 ((abelianEtaleExtensionByZero B S hS f hf).obj G) ⊆ T := by
  intro pt hpt
  obtain ⟨p, rfl, hp⟩ := (mem_supportOfSheaf_iff_exists_not_isZero_sheafFiber B S hS Y _ pt).1 hpt
  by_contra hT
  refine hp (IsZero.of_iso (isZero_sigma_of_forall_isZero _ fun t => ?_)
    (EtaleShriekStalk.stalkExtensionByZeroIso B S hS f hf p G))
  refine isZero_sheafFiber_of_image_notMem_supportOfSheaf B S hS X G _ fun h => hT ?_
  have h' := hG h
  rwa [Set.mem_preimage, ← geometricPointMap_image, geometricPointMap_liftGeometricPoint] at h'

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

/-- The support of the module extension by zero, through Tag 0798. -/
theorem supportOfSheaf_toSheaf_etaleModuleLowerShriek_subset
    (M : Modules.{u, u} B S hS X.1 X.2) (T : Set (points B S hS Y.1))
    (hM : supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf (etaleRingSheaf B S hS X)).obj M) ⊆
      pointsMap B S hS X.1 f.hom ⁻¹' T) :
    supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf (etaleRingSheaf B S hS Y)).obj
      ((etaleModuleLowerShriek B S hS f hf).obj M)) ⊆ T :=
  (supportOfSheaf_subset_of_isIso B S hS Y.1 Y.2
    ((etaleModuleShriekForgetIso B S hS f hf).app M).symm).trans
    (supportOfSheaf_abelianEtaleExtensionByZero_subset B S hS f hf _ T hM)

end Etale

end AlgebraicGeometry.Space
