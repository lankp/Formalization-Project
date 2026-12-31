/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/PushforwardAndRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
import Preliminaries.SheavesOfModules.StalkExactness

/-!
# Restriction of a complex to the complement of its support

Let $T \subseteq X$ be closed.  If the cohomology sheaves of $E \in D(\mathcal O_X)$ are supported
on $T$, then $E|_{X \setminus T} = 0$.

## Main results

* `SheafOfModules.isZero_of_isZero_stalk`: a sheaf of modules with zero stalks is zero.
* `ExtensionByZeroModules.isZero_jStar_obj_of_isZero_stalk`: the restriction to $V$ of a sheaf whose
  stalks at the points of $V$ are zero is zero.
* `AlgebraicGeometry.CohomologySupportedOn.isZero_mapDerivedCategory_jStar_obj`: the statement
  above.
* `CochainComplex.isZero_quotient_obj_of_isKInjective`: an acyclic K-injective complex is zero in
  the homotopy category. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ExtensionByZeroModules

universe u

/-- An acyclic K-injective complex is zero in the homotopy category. -/
theorem CochainComplex.isZero_quotient_obj_of_isKInjective {A : Type*} [Category* A] [Abelian A]
    (I : CochainComplex A ℤ) [I.IsKInjective] (hI : I.Acyclic) :
    IsZero ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) :=
  (HomotopyCategory.isZero_quotient_obj_iff _).2
    (CochainComplex.IsKInjective.nonempty_homotopy_zero (𝟙 I) hI)

/-- A sheaf of modules with zero stalks is zero. -/
theorem SheafOfModules.isZero_of_isZero_stalk {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (M : SheafOfModules.{u} O)
    (hM : ∀ x : X, IsZero (TopCat.Presheaf.stalk (X := X) M.val.presheaf x)) : IsZero M :=
  (AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj _ M).2 fun x ↦
    (AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff O x M).2 (hM x)

/-- The restriction to $V$ of a sheaf of modules whose stalks at the points of $V$ are zero is zero.
-/
theorem ExtensionByZeroModules.isZero_jStar_obj_of_isZero_stalk {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X) (M : SheafOfModules.{u} O)
    (hM : ∀ x : X, x ∈ V → IsZero (TopCat.Presheaf.stalk (X := X) M.val.presheaf x)) :
    IsZero ((jStar V O).obj M) :=
  SheafOfModules.isZero_of_isZero_stalk (resRing V O) _ fun x ↦
    (hM x.1 x.2).of_iso (TopCat.Presheaf.stalkRestrictIso V M.val.presheaf x)

/-- If the cohomology sheaves of $E$ are supported on the closed subset $T$, then $E|_{X \setminus
T} = 0$. -/
theorem AlgebraicGeometry.CohomologySupportedOn.isZero_mapDerivedCategory_jStar_obj {X : TopCat.{u}}
    {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {T : Set X} (hT : IsClosed T)
    [HasDerivedCategory (SheafOfModules.{u} O)]
    [HasDerivedCategory (SheafOfModules.{u} (resRing ⟨Tᶜ, hT.isOpen_compl⟩ O))]
    {E : DerivedCategory (SheafOfModules.{u} O)} (hE : CohomologySupportedOn O T E) :
    IsZero ((jStar ⟨Tᶜ, hT.isOpen_compl⟩ O).mapDerivedCategory.obj E) :=
  (DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun i ↦
    (isZero_jStar_obj_of_isZero_stalk O _ _ fun x hx ↦ hE i x hx).of_iso
      (((jStar _ O).mapDerivedCategoryHomologyIso i).app E)

end
