/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/PointwiseOpenLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import SchemeTheory.MoreOnMorphisms.FlatLocus

/-!
# The flat locus of a morphism

The set of points at which a morphism locally of finite presentation is flat is open.

## Main results

* `AlgebraicGeometry.isOpen_setOf_isFlatAt`: openness of the flat locus
* `AlgebraicGeometry.flat_of_subset_setOf_isFlatAt`: a morphism is flat on an open subscheme
  contained in its flat locus

## References

* [Stacks Project, Tag 0399](https://stacks.math.columbia.edu/tag/0399)
* [Stacks Project, Tag 05IM](https://stacks.math.columbia.edu/tag/05IM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `φ : A →+* B` be a ring homomorphism. A `B`-module isomorphic to `B` is flat over `A` if and
only if `φ` is flat. -/
private theorem flat_compHom_iff_flat {A B G : Type*} [CommRing A] [CommRing B] [AddCommGroup G]
    [Module B G] (φ : A →+* B) (e : B ≃ₗ[B] G) :
    letI : Module A G := Module.compHom G φ
    (Module.Flat A G ↔ φ.Flat) := by
  let : Algebra A B := φ.toAlgebra
  let : Module A G := Module.compHom G φ
  have : IsScalarTower A B G := .of_algebraMap_smul fun _ _ ↦ rfl
  exact (Module.Flat.equiv_iff (e.restrictScalars A)).symm

/-- The structure sheaf is flat over the target at a point if and only if the morphism is flat at
the point. -/
theorem isFlatOverAt_unit_iff_isFlatAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    IsFlatOverAt f.toLRSHom.toShHom (SheafOfModules.unit X.ringCatSheaf) x ↔
      IsFlatAt f.toLRSHom.toShHom x := by
  have key := flat_compHom_iff_flat (f.stalkMap x).hom
    (DCAG.SheafOfModules.unitStalkLinearEquiv X.toSheafedSpace x)
  rw [DCAG.SheafOfModules.stalkModule_eq] at key
  exact key

/-- The set of points at which a morphism locally of finite presentation is flat is open [Stacks
0399]. -/
theorem isOpen_setOf_isFlatAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] :
    IsOpen {x : X | IsFlatAt f.toLRSHom.toShHom x} := by
  simpa only [isFlatOverAt_unit_iff_isFlatAt] using
    isOpen_setOf_flatOverAt f (SheafOfModules.unit X.ringCatSheaf)

/-- A morphism is flat on an open subscheme at whose points it is flat. -/
@[stacks 05IM "the flat locus is flat over the base"]
theorem flat_of_subset_setOf_isFlatAt {X S : Scheme.{u}} (f : X ⟶ S) (V : X.Opens)
    (hV : (V : Set X) ⊆ {x : X | IsFlatAt f.toLRSHom.toShHom x}) :
    Flat (V.ι ≫ f) := by
  rw [AlgebraicGeometry.Flat.iff_flat_stalkMap]
  intro z
  have hz : IsFlatAt f.toLRSHom.toShHom (V.ι z) := hV z.property
  have hiso : IsIso (V.ι.stalkMap z) := inferInstance
  have hcomp : ((V.ι ≫ f).stalkMap z).hom = (f.stalkMap (V.ι z) ≫ V.ι.stalkMap z).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp V.ι f z)
  rw [hcomp]
  exact (RingHom.Flat.respectsIso.cancel_right_isIso
    (f.stalkMap (V.ι z)) (V.ι.stalkMap z)).mpr hz

end AlgebraicGeometry

end
