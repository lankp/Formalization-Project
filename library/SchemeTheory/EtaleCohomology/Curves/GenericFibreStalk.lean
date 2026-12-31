/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Curves/GenericFibreStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.EtaleCohomology.Sheafification.SmallEtaleAbelian
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# The local rings of a flat preimmersion
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry

/-- A flat preimmersion induces isomorphisms of local rings. -/
theorem isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (w : X ⟶ Y) [Flat w]
    [IsPreimmersion w] (x : X) : IsIso (w.stalkMap x) := by
  have hinj : Function.Injective (w.stalkMap x).hom := by
    algebraize [(w.stalkMap x).hom]
    have : Module.FaithfullyFlat (Y.presheaf.stalk (w x)) (X.presheaf.stalk x) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap w x) (w.toLRSHom.prop x)
    exact ‹RingHom.FaithfullyFlat _›.injective
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, w.stalkMap_surjective x⟩

end AlgebraicGeometry
