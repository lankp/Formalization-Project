/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Limits/PullbackSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Limits.CofilteredSliceLimit
public import Preliminaries.Topology.Spectral.InverseLimits

/-!
# Points of the inverse limit of a diagram of spectral spaces

Let `D` be a cofiltered diagram of spectral spaces with spectral transition maps.

## Main definitions

* `SpectralDiagram.mapFun`: a transition map, as a function.

## Main results

* `SpectralDiagram.exists_projFun_eq`: a compatible family of points comes from a point of the
  inverse limit.
* `SpectralDiagram.exists_projFun_mem_diff_of_forall_nonempty`: let `W` be a quasi-compact open
  and `S` an open subset of a space of the diagram. If the preimages of `W \ S` under all
  transition maps are nonempty, so is its preimage in the inverse limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite

universe v u
universe v'

noncomputable section

namespace SpectralDiagram

variable {J : Type v} [Category.{v'} J] [IsCofiltered J] (D : SpectralDiagram.{v, u} J)

attribute [local instance] SpectralDiagram.isSpectralSpace

/-- A transition map of the diagram, as a function. -/
def mapFun {j i : J} (a : j ⟶ i) : D.F.obj j → D.F.obj i := ConcreteCategory.hom (D.F.map a)

/-- A transition map of the diagram is continuous. -/
lemma mapFun_continuous {j i : J} (a : j ⟶ i) : Continuous (D.mapFun a) :=
  (D.F.map a).hom.continuous

/-- The transition map of a composition is the composition of the transition maps. -/
lemma mapFun_comp {k j i : J} (a : k ⟶ j) (b : j ⟶ i) (z : D.F.obj k) :
    D.mapFun (a ≫ b) z = D.mapFun b (D.mapFun a z) := by
  unfold mapFun
  rw [D.F.map_comp, ConcreteCategory.comp_apply]

/-- The transition map of an identity is the identity. -/
lemma mapFun_id {j : J} (z : D.F.obj j) : D.mapFun (𝟙 j) z = z := by
  unfold mapFun
  rw [D.F.map_id, ConcreteCategory.id_apply]

/-- The value of a transition map at a point, in terms of `mapFun`. -/
lemma map_apply_eq_mapFun {j i : J} (a : j ⟶ i) (z : D.F.obj j) : D.F.map a z = D.mapFun a z :=
  rfl

/-- The diagram consists of spectral spaces and spectral maps. -/
lemma isSpectralDiagram : SpectralLimits.IsSpectralDiagram D.F :=
  ⟨D.isSpectralSpace, fun {_ _} a ↦ D.isSpectralMap a⟩

/-- A transition map of the diagram is spectral. -/
lemma isSpectralMap_mapFun {j k : J} (a : j ⟶ k) : IsSpectralMap (D.mapFun a) :=
  D.isSpectralMap a

/-- A compatible family of points of the diagram comes from a point of the inverse limit. -/
lemma exists_projFun_eq (x : ∀ m : J, D.F.obj m) (hx : x ∈ SpectralLimits.limitSet D.F) :
    ∃ w : D.invLimit, ∀ m : J, D.projFun m w = x m := by
  let t : LimitCone D.F := ⟨TopCat.limitCone D.F, TopCat.limitConeIsLimit D.F⟩
  refine ⟨(limit.isoLimitCone t).inv ⟨x, fun {_ _} c ↦ hx c⟩, fun m ↦ ?_⟩
  have h := ConcreteCategory.comp_apply (limit.isoLimitCone t).inv (limit.π D.F m)
    ⟨x, fun {_ _} c ↦ hx c⟩
  rw [limit.isoLimitCone_inv_π] at h
  exact h.symm

/-- Let `W` be a quasi-compact open and `S` an open subset of `X_j`. If the preimage of `W \ S` in
`X_m` is nonempty for every `m ⟶ j`, then so is its preimage in the inverse limit. -/
lemma exists_projFun_mem_diff_of_forall_nonempty {j : J} {W S : Set (D.F.obj j)} (hWo : IsOpen W)
    (hWc : IsCompact W) (hS : IsOpen S)
    (hne : ∀ (m : J) (c : m ⟶ j), (D.mapFun c ⁻¹' (W \ S)).Nonempty) :
    ∃ x : D.invLimit, D.projFun j x ∈ W \ S := by
  have hcl : ∀ B : Over j, @IsClosed (D.F.obj B.left) (constructibleTopology (D.F.obj B.left))
      (D.mapFun B.hom ⁻¹' (W \ S)) := by
    intro B
    rw [Set.sdiff_eq, Set.preimage_inter]
    refine @IsClosed.inter _ _ _ (constructibleTopology _) ?_ ?_
    · exact (((D.isSpectralMap_mapFun B.hom).isCompact_preimage_of_isOpen hWo
        hWc).isClopen_constructibleTopology_of_isOpen (hWo.preimage (D.mapFun_continuous B.hom))).1
    · exact (hS.isClosed_compl.preimage
        (D.mapFun_continuous B.hom)).isClosed_constructibleTopology
  have hcomp : ∀ {B B' : Over j} (f : B' ⟶ B),
      D.F.map f.left '' (D.mapFun B'.hom ⁻¹' (W \ S)) ⊆ D.mapFun B.hom ⁻¹' (W \ S) := by
    rintro B B' f z ⟨y, hy, rfl⟩
    rw [Set.mem_preimage, D.map_apply_eq_mapFun, ← D.mapFun_comp, Over.w]
    exact hy
  obtain ⟨x, hx_lim, hxZ⟩ := SpectralLimits.nonempty_limitSet_inter_over D.isSpectralDiagram j
    (fun B ↦ D.mapFun B.hom ⁻¹' (W \ S)) (fun B ↦ hne B.left B.hom) hcl hcomp
  have hx0 : D.mapFun (𝟙 j) (x j) ∈ W \ S := hxZ (Over.mk (𝟙 j))
  rw [D.mapFun_id] at hx0
  obtain ⟨w, hw⟩ := D.exists_projFun_eq x hx_lim
  exact ⟨w, by rw [hw j]; exact hx0⟩

end SpectralDiagram
