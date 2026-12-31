/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Limits/CofilteredSliceLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Preliminaries.Topology.Spectral.LimitNonempty

/-!
# Points of a cofiltered limit from a slice category

Let `J` be a cofiltered category, `F : J ⥤ TopCat` a diagram and `j` an object of `J`.

## Main results

* `SpectralLimits.exists_mem_limitSet_of_over_compatible`: a compatible family of points indexed
  by `Over j` extends to a point of the limit of `F`.
* `SpectralLimits.nonempty_limitSet_inter_over`: for a diagram of spectral spaces, a compatible
  system of nonempty subsets closed in the constructible topology, indexed by `Over j`, contains a
  point of the limit.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe v w
universe v'

namespace SpectralLimits

variable {J : Type v} [Category.{v'} J] [IsCofiltered J]

/-- Let `y` be a compatible family of points indexed by `Over j`. For `u : n ⟶ m` and `v : n ⟶ j`
the point `F(u)(y_v)` of `F(m)` does not depend on `n`, `u` and `v`. -/
theorem eq_of_over_compatible {j : J} (F : J ⥤ TopCat.{w}) (y : ∀ B : Over j, F.obj B.left)
    (hy : ∀ {B B' : Over j} (f : B' ⟶ B), F.map f.left (y B') = y B)
    {m n n' : J} (u : n ⟶ m) (v : n ⟶ j) (u' : n' ⟶ m) (v' : n' ⟶ j) :
    F.map u (y (Over.mk v)) = F.map u' (y (Over.mk v')) := by
  obtain ⟨q, a, b, hu, hv⟩ := IsCofiltered.bowtie u u' v v'
  have h : F.map a (y (Over.mk (a ≫ v))) = y (Over.mk v) :=
    hy (B := Over.mk v) (B' := Over.mk (a ≫ v)) (Over.homMk a rfl)
  have h' : F.map b (y (Over.mk (a ≫ v))) = y (Over.mk v') :=
    hy (B := Over.mk v') (B' := Over.mk (a ≫ v)) (Over.homMk b hv.symm)
  rw [← h, ← h']
  simpa using congrArg (fun w : q ⟶ m ↦ F.map w (y (Over.mk (a ≫ v)))) hu

/-- A compatible family of points indexed by `Over j` extends to a point of the limit of `F`. -/
theorem exists_mem_limitSet_of_over_compatible {j : J} (F : J ⥤ TopCat.{w})
    (y : ∀ B : Over j, F.obj B.left)
    (hy : ∀ {B B' : Over j} (f : B' ⟶ B), F.map f.left (y B') = y B) :
    ∃ x : ∀ m : J, F.obj m, x ∈ limitSet F ∧ ∀ B : Over j, x B.left = y B := by
  have key : ∀ (m : J) {n : J} (u : n ⟶ m) (v : n ⟶ j),
      F.map (IsCofiltered.minToLeft m j) (y (Over.mk (IsCofiltered.minToRight m j)))
        = F.map u (y (Over.mk v)) := fun m _ u v ↦ eq_of_over_compatible F y hy _ _ u v
  refine ⟨fun m ↦ F.map (IsCofiltered.minToLeft m j)
    (y (Over.mk (IsCofiltered.minToRight m j))), ?_, ?_⟩
  · intro n m c
    have h := key m (IsCofiltered.minToLeft n j ≫ c) (IsCofiltered.minToRight n j)
    rw [F.map_comp] at h
    exact h.symm
  · intro B
    have h := key B.left (𝟙 B.left) B.hom
    rw [F.map_id] at h
    exact h

/-- Let `F` be a diagram of spectral spaces with spectral maps. A compatible system of nonempty
subsets `Z B ⊆ F(B.left)` closed in the constructible topology, indexed by `Over j`, contains a
point of the limit. -/
theorem nonempty_limitSet_inter_over {F : J ⥤ TopCat.{w}} (hF : IsSpectralDiagram F) (j : J)
    (Z : ∀ B : Over j, Set (F.obj B.left)) (hZ_ne : ∀ B, (Z B).Nonempty)
    (hZ_cl : ∀ B, @IsClosed (F.obj B.left) (constructibleTopology (F.obj B.left)) (Z B))
    (hZ_comp : ∀ {B B' : Over j} (f : B' ⟶ B), F.map f.left '' Z B' ⊆ Z B) :
    ∃ x : ∀ m : J, F.obj m, x ∈ limitSet F ∧ ∀ B : Over j, x B.left ∈ Z B := by
  have hF' : IsSpectralDiagram (Over.forget j ⋙ F) :=
    { spectral_obj := fun B ↦ hF.spectral_obj B.left
      spectral_map := fun {_ _} f ↦ hF.spectral_map f.left }
  obtain ⟨y, hy_lim, hy_mem⟩ :=
    nonempty_limitSet_inter_of_isClosed_constructible hF' Z hZ_ne hZ_cl fun {_ _} f ↦ hZ_comp f
  obtain ⟨x, hx_lim, hx⟩ := exists_mem_limitSet_of_over_compatible F y fun {_ _} f ↦ hy_lim f
  exact ⟨x, hx_lim, fun B ↦ (hx B).symm ▸ hy_mem B⟩

end SpectralLimits
