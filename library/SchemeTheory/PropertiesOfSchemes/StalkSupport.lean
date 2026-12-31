/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/StalkSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Order.WithBotTop
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Sober.Generization
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.GenericPointSheaf.Sections
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.NoEmbeddedPoints
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# Stalks and the support of a cokernel

Let `f : A ⟶ B` be a morphism of modules on a scheme.

## Main results

* `AlgebraicGeometry.Scheme.Modules.surjective_stalkLinearMap_iff_notMem_supp_cokernel`: `f` is
  surjective on the stalk at `x` if and only if `x` is not in the support of the cokernel.
* `AlgebraicGeometry.Scheme.Modules.supp_cokernel_subset_supp`: the support of the cokernel is
  contained in that of `B`.
* `AlgebraicGeometry.Scheme.Modules.isFiniteType_cokernel` and
  `AlgebraicGeometry.Scheme.Modules.isClosed_supp_cokernel`: if `B` is of finite type, then so is
  the cokernel, and its support is closed.
* `AlgebraicGeometry.Scheme.Modules.notMem_supp_iff_isZero_stalk`: a point is not in the support of
  a module if and only if the stalk is zero.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- An epimorphism in `X.Modules` is an epimorphism of sheaves of modules over the structure sheaf.
-/
theorem epi_sheafOfModules {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    @Epi (SheafOfModules.{u} X.ringCatSheaf) (inferInstance) M N f :=
  ⟨fun g h hcomp ↦ (‹Epi f›).left_cancellation g h hcomp⟩

/-- The cokernel of a morphism to a module of finite type is of finite type. -/
theorem isFiniteType_cokernel {A B : X.Modules} (f : A ⟶ B) (hB : B.IsFiniteType) :
    (cokernel f).IsFiniteType := by
  have := epi_sheafOfModules (cokernel.π f)
  exact DCAG.SheafOfModules.SliceFinite.isFiniteType_of_epi.{u, u, u} (cokernel.π f) hB

/-- The support of the cokernel of a morphism to a module of finite type is closed. -/
theorem isClosed_supp_cokernel {A B : X.Modules} (f : A ⟶ B) (hB : B.IsFiniteType) :
    IsClosed (SheafOfModules.supp (cokernel f)) :=
  @SheafOfModules.isClosed_supp _ X.ringCatSheaf (cokernel f) (isFiniteType_cokernel f hB)

/-- The stalk at `x`, as a functor to modules over the local ring. It is reducible, so that its
exactness properties are found. -/
abbrev stalkFunctor (X : Scheme.{u}) (x : X) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x

/-- A point is not in the support of a module if and only if the stalk at the point is zero. -/
theorem notMem_supp_iff_isZero_stalk (F : X.Modules) (x : X) :
    x ∉ SheafOfModules.supp F ↔ IsZero ((stalkFunctor X x).obj F) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun h ⟨a, ha⟩ ↦ ha (h.elim a 0)⟩
  exact sub_eq_zero.mp (not_not.mp (not_exists.mp h (a - b)))

/-- The morphism `f` is surjective on the stalk at `x` if and only if `x` is not in the support of
the cokernel of `f`. -/
theorem surjective_stalkLinearMap_iff_notMem_supp_cokernel {A B : X.Modules} (f : A ⟶ B)
    (x : X) :
    Function.Surjective (stalkLinearMap A B f x) ↔ x ∉ SheafOfModules.supp (cokernel f) := by
  refine Iff.trans (Iff.symm (ModuleCat.epi_iff_surjective ((stalkFunctor X x).map f)))
    (Iff.trans ?_ (notMem_supp_iff_isZero_stalk (cokernel f) x).symm)
  exact ⟨fun _ ↦ IsZero.of_iso (isZero_cokernel_of_epi ((stalkFunctor X x).map f))
      (PreservesCokernel.iso (stalkFunctor X x) f),
    fun h ↦ Abelian.epi_of_cokernel_π_eq_zero _
      ((IsZero.of_iso h (PreservesCokernel.iso (stalkFunctor X x) f).symm).eq_of_tgt _ _)⟩

/-- The support of the cokernel of a morphism is contained in that of the target. -/
theorem supp_cokernel_subset_supp {A B : X.Modules} (f : A ⟶ B) :
    SheafOfModules.supp (cokernel f) ⊆ SheafOfModules.supp B := by
  intro x hx
  by_contra hB
  refine (surjective_stalkLinearMap_iff_notMem_supp_cokernel f x).1 (fun w ↦ ⟨0, ?_⟩) hx
  exact (ModuleCat.isZero_iff_subsingleton.mp
    ((notMem_supp_iff_isZero_stalk B x).1 hB)).elim _ _

end AlgebraicGeometry.Scheme.Modules
