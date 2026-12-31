/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineFppfFaithfullyFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import SchemeTheory.Descent.MorphismProperty.StandardFpqcRefinement

/-!
# Faithful flatness of coverings by affine schemes

## Main results

* `AlgebraicGeometry.faithfullyFlat_appTop_of_flat_of_surjective`: a flat surjective morphism of
  affine schemes is faithfully flat on global functions.
* `AlgebraicGeometry.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage`: for a finite fppf
  covering of an affine scheme by affine schemes, the product of the rings of global functions is
  faithfully flat.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w v u

namespace AlgebraicGeometry

section OneMorphism

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A flat surjective morphism of affine schemes is faithfully flat on global functions. -/
theorem faithfullyFlat_appTop_of_flat_of_surjective [IsAffine X] [IsAffine Y] [Flat f]
    [Surjective f] : f.appTop.hom.FaithfullyFlat :=
  (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).1 ⟨inferInstance, inferInstance⟩

end OneMorphism

section FinitePi

/-- For a finite jointly surjective family of flat morphisms from affine schemes to an affine
scheme, the product of the rings of global functions is faithfully flat. -/
theorem faithfullyFlat_pi_gamma_of_iUnion_range_eq_univ {Z : Scheme.{u}} [IsAffine Z]
    {ι : Type w} [Finite ι] {Y : ι → Scheme.{u}} [∀ i, IsAffine (Y i)] (g : ∀ i, Y i ⟶ Z)
    [∀ i, Flat (g i)] (hsurj : (⋃ i, Set.range (g i)) = Set.univ)
    [∀ i, Algebra Γ(Z, ⊤) Γ(Y i, ⊤)]
    (halg : ∀ i, algebraMap Γ(Z, ⊤) Γ(Y i, ⊤) = (g i).appTop.hom) :
    Module.FaithfullyFlat Γ(Z, ⊤) (∀ i, Γ(Y i, ⊤)) := by
  refine RingHom.faithfullyFlat_algebraMap_iff.mp (RingHom.FaithfullyFlat.pi
    (fun i ↦ algebraMap Γ(Z, ⊤) Γ(Y i, ⊤)) (fun i ↦ ?_) fun q ↦ ?_)
  · rw [halg i]
    exact (g i).flat_appTop
  · simpa only [halg] using exists_comap_appTop_eq g hsurj q

/-- For a finite fppf covering of an affine scheme by affine schemes, the product of the rings of
global functions is faithfully flat. -/
theorem faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage {Z : Scheme.{u}} [IsAffine Z]
    {ι : Type w} [Finite ι] {Y : ι → Scheme.{u}} [∀ i, IsAffine (Y i)] (g : ∀ i, Y i ⟶ Z)
    (hg : Presieve.ofArrows Y g ∈ Scheme.fppfPrecoverage Z)
    [∀ i, Algebra Γ(Z, ⊤) Γ(Y i, ⊤)]
    (halg : ∀ i, algebraMap Γ(Z, ⊤) Γ(Y i, ⊤) = (g i).appTop.hom) :
    Module.FaithfullyFlat Γ(Z, ⊤) (∀ i, Γ(Y i, ⊤)) := by
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at hg
  have _ : ∀ i, Flat (g i) := fun i ↦ (hg.2 i).1
  exact faithfullyFlat_pi_gamma_of_iUnion_range_eq_univ g
    (Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 (hg.1 z)) halg

end FinitePi

end AlgebraicGeometry
