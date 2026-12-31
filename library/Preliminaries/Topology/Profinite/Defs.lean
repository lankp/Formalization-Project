/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Profinite/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Category.Profinite.AsLimit
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Connected

/-!
# Profinite spaces

A space is profinite if it is homeomorphic to a limit of finite discrete spaces.

## Main definitions

* `IsProfiniteStacks`: the space is homeomorphic to a limit of finite discrete spaces.

## Main results

* `isProfiniteStacks_iff_exists_profinite`: a space is profinite if and only if it is homeomorphic
  to an object of `Profinite`.
* `isProfiniteStacks_iff_compact_t2_totallyDisconnected`: a space is profinite if and only if it is
  quasi-compact, Hausdorff and totally disconnected.

## References

* [Stacks Project, Tag 08ZX](https://stacks.math.columbia.edu/tag/08ZX)
-/

@[expose] public section

open CategoryTheory Limits

universe u v

/-- A topological space is profinite if it is homeomorphic to the limit of a diagram of finite
discrete spaces. -/
@[stacks 08ZX]
def IsProfiniteStacks (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ TopCat.{u}) (c : Cone F),
    (∀ j, Finite (F.obj j) ∧ DiscreteTopology (F.obj j)) ∧
    Nonempty (IsLimit c) ∧
    Nonempty (c.pt ≃ₜ X)

/-- A space is homeomorphic to an object of `Profinite` if and only if it is quasi-compact,
Hausdorff and totally disconnected. -/
lemma exists_profinite_homeomorph_iff (X : Type u) [TopologicalSpace X] :
    (∃ Y : Profinite.{u}, Nonempty (Y ≃ₜ X)) ↔
      CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X := by
  refine ⟨fun ⟨_, ⟨e⟩⟩ ↦ ⟨e.compactSpace, e.t2Space, e.totallyDisconnectedSpace⟩,
    fun ⟨_, _, _⟩ ↦ ?_⟩
  exact ⟨Profinite.of X, ⟨Homeomorph.refl X⟩⟩

/-- A diagram of finite discrete spaces as a diagram in `Profinite`. -/
noncomputable def liftToProfinite (J : Type v) [SmallCategory J] (F : J ⥤ TopCat.{u})
    (hfd : ∀ j, Finite (F.obj j) ∧ DiscreteTopology (F.obj j)) :
    J ⥤ Profinite.{u} :=
  letI (j : J) : Finite ((F.obj j) : Type u) := (hfd j).1
  letI (j : J) : DiscreteTopology ((F.obj j) : Type u) := (hfd j).2
  { obj := fun j ↦ Profinite.of (F.obj j)
    map := fun {_ _} f ↦ CompHausLike.ofHom _ (F.map f).hom
    map_id := fun _ ↦ by ext; simp
    map_comp := fun _ _ ↦ by ext; simp }

/-- The diagram `liftToProfinite J F hfd` of profinite spaces is `F` as a diagram of topological
spaces. -/
noncomputable def liftToProfiniteNatIso (J : Type v) [SmallCategory J]
    (F : J ⥤ TopCat.{u})
    (hfd : ∀ j, Finite (F.obj j) ∧ DiscreteTopology (F.obj j)) :
    liftToProfinite J F hfd ⋙ Profinite.toTopCat ≅ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; rfl)

/-- A limit of finite discrete spaces is homeomorphic to an object of `Profinite`. -/
lemma IsProfiniteStacks.exists_profinite (X : Type u) [TopologicalSpace X]
    (h : IsProfiniteStacks X) :
    ∃ Y : Profinite.{u}, Nonempty (Y ≃ₜ X) := by
  obtain ⟨J, _, F, c, hfd, ⟨isLimC⟩, ⟨homX⟩⟩ := h
  let F' : J ⥤ Profinite.{u} := liftToProfinite J F hfd
  have isLimC' : IsLimit ((Cone.postcompose (liftToProfiniteNatIso J F hfd).hom).obj
      (Profinite.toTopCat.mapCone (limit.cone F'))) :=
    (IsLimit.postcomposeHomEquiv _ _).symm
      (isLimitOfPreserves Profinite.toTopCat (limit.isLimit F'))
  have e : ((limit F' : Profinite.{u}) : Type u) ≃ₜ X :=
    (TopCat.homeoOfIso (IsLimit.conePointUniqueUpToIso isLimC' isLimC)).trans homX
  exact ⟨limit F', ⟨e⟩⟩

/-- A space that is homeomorphic to an object of `Profinite` is a limit of finite discrete spaces.
-/
lemma isProfiniteStacks_of_exists_profinite (X : Type u) [TopologicalSpace X]
    (h : ∃ Y : Profinite.{u}, Nonempty (Y ≃ₜ X)) :
    IsProfiniteStacks X := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  obtain ⟨_, _, _⟩ := (exists_profinite_homeomorph_iff X).1 ⟨Y, ⟨e⟩⟩
  let XProf : Profinite.{u} := Profinite.of X
  refine ⟨DiscreteQuotient X, inferInstance,
    XProf.diagram ⋙ Profinite.toTopCat,
    Profinite.toTopCat.mapCone XProf.asLimitCone,
    fun j ↦ ⟨?_, ?_⟩,
    ⟨isLimitOfPreserves Profinite.toTopCat XProf.asLimit⟩,
    ⟨Homeomorph.refl X⟩⟩
  all_goals
    rw [Functor.comp_obj, Profinite.toTopCat, CompHausLike.compHausLikeToTop, inducedFunctor_obj,
      Profinite.diagram, Functor.comp_obj]
    infer_instance

/-- A space is a limit of finite discrete spaces if and only if it is homeomorphic to an object of
`Profinite`. -/
theorem isProfiniteStacks_iff_exists_profinite (X : Type u) [TopologicalSpace X] :
    IsProfiniteStacks X ↔ ∃ Y : Profinite.{u}, Nonempty (Y ≃ₜ X) :=
  ⟨IsProfiniteStacks.exists_profinite X, isProfiniteStacks_of_exists_profinite X⟩

/-- A space is a limit of finite discrete spaces if and only if it is quasi-compact, Hausdorff and
totally disconnected. -/
theorem isProfiniteStacks_iff_compact_t2_totallyDisconnected
    (X : Type u) [TopologicalSpace X] :
    IsProfiniteStacks X ↔
      CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X :=
  (isProfiniteStacks_iff_exists_profinite X).trans (exists_profinite_homeomorph_iff X)
