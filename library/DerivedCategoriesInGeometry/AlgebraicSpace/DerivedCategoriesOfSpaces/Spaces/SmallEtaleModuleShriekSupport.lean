/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleShriekSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ExtensionByZeroSupported
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType

/-!
# The support of an extension by zero along an étale morphism

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over a scheme `S` and `T` a subset of
`|Y|`.  If an object `K` of `D(𝒪_X)` is supported on `|f|⁻¹(T)`, then `f_!K` is supported on `T`.

## Main definitions

* `AlgebraicGeometry.Space.stalkSetEquivPresheafFiber`: the stalk at a geometric point is the fiber
  at the corresponding point of the small étale site

## Main results

* `AlgebraicGeometry.Space.notMem_supportOfSheaf_iff_forall_isZero_sheafFiber`
* `AlgebraicGeometry.Space.cohomologySupportedOn_mapDerivedCategory_etaleModuleLowerShriek`

## References

* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
* [Stacks Project, Tag 04JY](https://stacks.math.columbia.edu/tag/04JY)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The fibre at the point of the site and the set-valued geometric stalk -/

section Bridge

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The stalk of a presheaf of sets at a geometric point is its fiber at the corresponding point of
the small étale site. See also [SGA, 4½ Arcata 2.3.2]. -/
def stalkSetEquivPresheafFiber (x : GeometricPoint B S hS F)
    (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type u) :
    stalkSet x P ≃ (etaleSitePoint B S hS F x hF).presheafFiber.obj P :=
  letI D := (Functor.Elements.π (etaleSitePoint B S hS F x hF).fiber).op ⋙ P
  (Equiv.ofBijective _ (Functor.bijective_colimitTypePrecomp
      (neighborhoodFiberElementsEquiv B S hS F x).functor.op D)).trans
    (Types.colimitEquivColimitType D).symm

/-- The fiber of a presheaf of sets at the point of the small étale site given by a geometric point
has at most one element if and only if the stalk there has. -/
theorem subsingleton_presheafFiber_iff_subsingleton_stalkSet (x : GeometricPoint B S hS F)
    (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type u) :
    Subsingleton ((etaleSitePoint B S hS F x hF).presheafFiber.obj P) ↔
      Subsingleton (stalkSet x P) :=
  (stalkSetEquivPresheafFiber B S hS F hF x P).subsingleton_congr.symm

/-- The fiber of an abelian sheaf at the point of the small étale site given by a geometric point is
zero if and only if the stalk there has at most one element. -/
theorem isZero_sheafFiber_iff_subsingleton_stalkSet (x : GeometricPoint B S hS F)
    (A : Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}) :
    IsZero ((etaleSitePoint B S hS F x hF).sheafFiber.obj A) ↔
      Subsingleton (stalkSet x (A.obj ⋙ forget AddCommGrpCat.{u})) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine Iff.trans ?_ (subsingleton_presheafFiber_iff_subsingleton_stalkSet B S hS F hF x
    (A.obj ⋙ forget AddCommGrpCat.{u}))
  exact (((etaleSitePoint B S hS F x hF).presheafFiberCompIso
    (forget AddCommGrpCat.{u})).app A.obj).symm.toEquiv.subsingleton_congr

/-- A point of `|F|` is not in the support of an abelian sheaf if and only if the fiber at every
geometric point over it is zero. -/
theorem notMem_supportOfSheaf_iff_forall_isZero_sheafFiber
    (A : Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}) (y : points B S hS F) :
    y ∉ supportOfSheaf B S hS F A ↔
      ∀ p : GeometricPoint B S hS F, p.LiesOver y →
        IsZero ((etaleSitePoint B S hS F p hF).sheafFiber.obj A) := by
  simp only [mem_supportOfSheaf_iff_exists, not_exists, not_and, not_not]
  exact forall_congr' fun p ↦ imp_congr_right fun _ ↦
    (isZero_sheafFiber_iff_subsingleton_stalkSet B S hS F hF p A).symm

end Bridge

/-! ### The support of an extension by zero -/

section Shriek

attribute [local instance] HasDerivedCategory.standard

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- Let `f : X ⟶ Y` be an étale morphism of algebraic spaces and `T` a subset of `|Y|`.  If an
object `K` of `D(𝒪_X)` is supported on `|f|⁻¹(T)`, then `f_!K` is supported on `T`. -/
@[stacks 08GU "support"]
theorem cohomologySupportedOn_mapDerivedCategory_etaleModuleLowerShriek
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (T : Set (points B S hS Y.1))
    (hK : CohomologySupportedOn B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T) K) :
    CohomologySupportedOn B S hS Y.1 Y.2 T
      ((etaleModuleLowerShriek B S hS f hf).mapDerivedCategory.obj K) := by
  intro i
  have he := ((etaleModuleLowerShriek B S hS f hf).mapDerivedCategoryHomologyIso i).app K
  have h2 : supportOfSheaf B S hS Y.1
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj
          ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).obj
            ((etaleModuleLowerShriek B S hS f hf).mapDerivedCategory.obj K))) =
      supportOfSheaf B S hS Y.1
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj
          ((etaleModuleLowerShriek B S hS f hf).obj
            ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj K))) :=
    supportOfSheaf_eq_of_iso B S hS Y he
  exact h2.subset.trans
    (supportOfSheaf_toSheaf_etaleModuleLowerShriek_subset B S hS f hf _ T (hK i))

end Shriek

end AlgebraicGeometry.Space
