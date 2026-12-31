/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/GeometricFieldChange/QuasiFiniteCodimensionOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; proofs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Sober.Generization
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.CodimensionOne
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Locus

/-!
# Quasi-finiteness above a point of codimension at most one

Let `f : X ⟶ Y` be locally of finite type, and let the local ring of `Y` at `y` be Noetherian of
dimension at most one. If `f` is generically quasi-finite, then `f` is quasi-finite at every point
above `y`.

## Main results

* `AlgebraicGeometry.mem_of_mem_genericPoints_of_isOpen_of_dense`,
  `AlgebraicGeometry.Scheme.mem_of_mem_genericPoints_of_isOpen_of_dense`:
  generic points lie in dense open subsets.
* `AlgebraicGeometry.quasiFiniteAt_of_ringKrullDim_stalk_le_one`: quasi-finiteness above `y`.

## References

* [Stacks, Tag 0AB6]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism is quasi-finite at a generic point whose residue field extension is algebraic. -/
private lemma quasiFiniteAt_of_genericPoint_of_isAlgebraic
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (η : X)
    (hη : η ∈ genericPoints X)
    (hηalg : letI := (f.residueFieldMap η).hom.toAlgebra
      Algebra.IsAlgebraic (Y.residueField (f η)) (X.residueField η)) :
    quasiFiniteAt f η := by
  have hnoGeneralization :
      ¬ ∃ z : f.fiber (f η), z ≠ f.asFiber η ∧ z ⤳ f.asFiber η := by
    rintro ⟨z, hzne, hspec⟩
    have hspec' : Specializes (f.fiberι (f η) z) η := by
      simpa only [Scheme.Hom.fiberι_asFiber] using
        hspec.map (f.fiberι (f η)).continuous
    exact hzne ((f.fiberι (f η)).isEmbedding.injective (by
      rw [Scheme.Hom.fiberι_asFiber]
      exact TopologicalSpace.forall_specializes_eq_of_mem_genericPoints hη _ hspec'))
  have hchar := (quasiFiniteAt_tfae f η).out 3 1
  exact hchar.mp ⟨isClosed_asFiber_of_isAlgebraic_residueField f η hηalg,
    hnoGeneralization⟩

/-- A generic point of a Noetherian space lies in every dense open subset. -/
lemma mem_of_mem_genericPoints_of_isOpen_of_dense {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.NoetherianSpace Y] {D : Set Y} (hD : IsOpen D)
    (hd : Dense D) {y : Y} (hy : y ∈ genericPoints Y) : y ∈ D := by
  obtain ⟨V, hV, hVne, hVZ⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (closure {y}) hy
  obtain ⟨z, hzV, hzD⟩ := hd.inter_open_nonempty V hV hVne
  exact (specializes_iff_mem_closure.mpr (hVZ hzV)).mem_open hD hzD

/-- A generic point of a locally Noetherian scheme lies in every dense open subset. -/
lemma Scheme.mem_of_mem_genericPoints_of_isOpen_of_dense (Y : Scheme.{u})
    [IsLocallyNoetherian Y] {D : Set Y} (hD : IsOpen D)
    (hd : Dense D) {y : Y} (hy : y ∈ genericPoints Y) : y ∈ D := by
  obtain ⟨_, ⟨V : Y.Opens, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
  have : IsNoetherian V := { __ := isLocallyNoetherian_of_isOpenImmersion V.ι }
  let v : V := ⟨y, hyV⟩
  have hcomp : V.ι ⁻¹' closure ({y} : Set Y) ∈ irreducibleComponents V :=
    preimage_mem_irreducibleComponents hy V.ι.isOpenEmbedding
      ⟨y, subset_closure (Set.mem_singleton y), v, rfl⟩
  have hv : v ∈ genericPoints V := by
    change closure ({v} : Set V) ∈ irreducibleComponents V
    convert hcomp using 1
    rw [V.ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      V.ι.continuous]
    congr 1
    ext z
    exact Subtype.ext_iff
  have hvD := AlgebraicGeometry.mem_of_mem_genericPoints_of_isOpen_of_dense
    (hD.preimage V.ι.continuous) (hd.preimage V.ι.isOpenEmbedding.isOpenMap) hv
  change V.ι v ∈ D at hvD
  simpa [v] using hvD

/-- Over a locally Noetherian scheme, a morphism that is quasi-finite on a dense set is quasi-finite
at the generic points. -/
private lemma quasiFiniteAt_of_genericPoint_of_isLocallyNoetherian_dense
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [IsLocallyNoetherian Y]
    (hD : Dense {x : X | quasiFiniteAt f x})
    (η : X) (hη : η ∈ genericPoints X) : quasiFiniteAt f η := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact (mem_quasiFiniteLocus_iff f η).mp
    (Scheme.mem_of_mem_genericPoints_of_isOpen_of_dense X (quasiFiniteLocus f).2
      (hD.mono fun x hx ↦ (mem_quasiFiniteLocus_iff f x).mpr hx) hη)

/-- **[Stacks, Tag 0AB6]** Let the local ring of `Y` at `y` be Noetherian of dimension at most one.
A morphism `f : X ⟶ Y` locally of finite type is quasi-finite at every point above `y` in each of
the following cases: the residue field extensions at the generic points of `X` are algebraic; those
at the generic points whose image specializes to `y` are algebraic; `f` is quasi-finite at the
generic points of `X`; `Y` is locally Noetherian and `f` is quasi-finite on a dense set. -/
@[stacks 0AB6]
theorem quasiFiniteAt_of_ringKrullDim_stalk_le_one
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y)
    (hyNoetherian : IsNoetherianRing (Y.presheaf.stalk y))
    (hyDimension : ringKrullDim (Y.presheaf.stalk y) ≤ 1)
    (hgeneric :
      (∀ η : X, η ∈ genericPoints X →
        letI := (f.residueFieldMap η).hom.toAlgebra
        Algebra.IsAlgebraic (Y.residueField (f η)) (X.residueField η)) ∨
      (∀ η : X, η ∈ genericPoints X → Specializes (f η) y →
        letI := (f.residueFieldMap η).hom.toAlgebra
        Algebra.IsAlgebraic (Y.residueField (f η)) (X.residueField η)) ∨
      (∀ η : X, η ∈ genericPoints X → quasiFiniteAt f η) ∨
      (IsLocallyNoetherian Y ∧ Dense {x : X | quasiFiniteAt f x})) :
    ∀ x : X, f x = y → quasiFiniteAt f x := by
  rintro x rfl
  refine (quasiFiniteAt_iff_fiberDimensionAt_eq_zero f x).mpr
    (topologicalKrullDimAt_fiber_eq_zero_of_ringKrullDim_stalk_le_one f x hyNoetherian hyDimension
      fun η hη hηx ↦ (quasiFiniteAt_iff_fiberDimensionAt_eq_zero f η).mp ?_)
  rcases hgeneric with h | h | h | ⟨hY, hD⟩
  · exact quasiFiniteAt_of_genericPoint_of_isAlgebraic f η hη (h η hη)
  · exact quasiFiniteAt_of_genericPoint_of_isAlgebraic f η hη
      (h η hη ((specializes_iff_mem_closure.mpr hηx).map f.continuous))
  · exact h η hη
  · exact quasiFiniteAt_of_genericPoint_of_isLocallyNoetherian_dense f hD η hη

end AlgebraicGeometry
