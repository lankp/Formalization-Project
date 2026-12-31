/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/BirationalIsomorphismLocusCodimensionZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocus
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic

/-!
# Birational morphisms are isomorphisms near the points of codimension zero

Let `f : Y ⟶ X` be a separated birational morphism locally of finite type, with `X` Noetherian.
Then `f` is an isomorphism over a dense open subset of `X`, which contains every point of
codimension zero.

## Main results

* `AlgebraicGeometry.finite_irreducibleComponents_of_isBirational`
* `AlgebraicGeometry.exists_dense_open_isIso_morphismRestrict_of_isBirational_of_isNoetherian`
* `AlgebraicGeometry.exists_isIso_restrict_of_mem_genericPoints`

## References

* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
* [Stacks Project, Tag 0BAJ](https://stacks.math.columbia.edu/tag/0BAJ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

namespace AlgebraicGeometry

universe u

/-- If the target of a birational morphism has finitely many irreducible components, then so has the
source. -/
theorem finite_irreducibleComponents_of_isBirational {X Y : Scheme.{u}} (f : Y ⟶ X)
    [Finite (irreducibleComponents X)] (hf : IsBirational f) :
    Finite (irreducibleComponents Y) := by
  have hX : (genericPoints X).Finite := genericPoints.finite (Set.toFinite _)
  have himage : (f '' genericPoints Y).Finite := by
    rw [hf.bijOn.image_eq]
    exact hX
  have : Finite (genericPoints Y) :=
    (Set.Finite.of_finite_image himage hf.bijOn.injOn).to_subtype
  exact Finite.of_equiv _ (genericPoints.equiv (α := Y))

/-- A separated birational morphism locally of finite type to a Noetherian scheme is an isomorphism
over a dense open subset of its target. -/
@[ega "I 6.5.5" "sufficiency in (ii)"]
theorem exists_dense_open_isIso_morphismRestrict_of_isBirational_of_isNoetherian
    {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X) [IsSeparated f] [LocallyOfFiniteType f]
    (hf : IsBirational f) :
    ∃ V : X.Opens, Dense (V : Set X) ∧ IsIso (f ∣_ V) := by
  have : Finite (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have : Finite (irreducibleComponents Y) := finite_irreducibleComponents_of_isBirational f hf
  exact exists_dense_open_isIso_morphismRestrict_of_isBirational f hf (Or.inr inferInstance)
    (Or.inr inferInstance)

/-- **Stacks Project, Tag 0BFP (1).** A separated birational morphism locally of finite type to a
Noetherian scheme is an isomorphism over a neighbourhood of every generic point of an irreducible
component of its target. -/
@[ega "I 6.5.5" "sufficiency in (ii)"]
theorem exists_isIso_restrict_of_mem_genericPoints
    {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X) [IsSeparated f] [LocallyOfFiniteType f]
    (hf : IsBirational f) (x : X) (hx : x ∈ genericPoints X) :
    ∃ V : X.Opens, x ∈ V ∧ IsIso (f ∣_ V) := by
  obtain ⟨V, hVdense, hViso⟩ :=
    exists_dense_open_isIso_morphismRestrict_of_isBirational_of_isNoetherian f hf
  exact ⟨V, NoetherianSpace.mem_of_mem_genericPoints_of_dense V.isOpen hVdense hx, hViso⟩

end AlgebraicGeometry

end
