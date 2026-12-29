/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Curves/GenericFibreStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.EtaleCohomology.Sheafification.SmallEtaleAbelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic

/-!
# The local rings of the generic fibre

Let `X` be an irreducible scheme with generic point inclusion `j : Spec K ⟶ X`, and let
`g : U ⟶ X` be a morphism of schemes. The projection `U ×_X Spec K ⟶ U` is injective on points
and induces an isomorphism on every stalk; in particular the generic fibre of an étale `X`-scheme
carries the local ring of that scheme at the generic point of each of its irreducible components.

## Main results

* `AlgebraicGeometry.isIso_stalkMap_of_flat_of_isPreimmersion`: a flat preimmersion induces an
  isomorphism on every stalk.

## References

* [Stacks Project, Tag 03RM](https://stacks.math.columbia.edu/tag/03RM)
* [Stacks Project, Tag 01J7](https://stacks.math.columbia.edu/tag/01J7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry

/-- A flat preimmersion induces an isomorphism on every stalk. -/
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

end
