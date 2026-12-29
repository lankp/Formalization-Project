/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Limits/PullbackSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Spectral.InverseLimits
public import Preliminaries.SheavesOnSpaces.Limits.GermPullback
public import Preliminaries.SheavesOnSpaces.Limits.CofilteredSliceLimit
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Spectral.Basic
public import Preliminaries.Topology.Limits.Defs
public import Preliminaries.Topology.Spectral.ConstructibleTopology

/-!
# Sections of a pullback sheaf on a cofiltered limit of spectral spaces

Let `J` be a cofiltered index category and `D : SpectralDiagram J` a diagram `j ↦ X_j` of
spectral spaces whose transition maps `f_a : X_j → X_i` are spectral.  Write `X = lim X_j` with
projections `p_j : X → X_j`.  Fix `i : J`, a sheaf of sets `𝒢` on `X_i`, and a quasi-compact
open `U ⊆ X_i`.

Every object `a : j ⟶ i` of the slice `Over i` gives the set of sections `(f_a⁻¹𝒢)(f_a⁻¹ U)`, and a
morphism `b` of the slice gives the pullback map along `f_b`; this is the functor
`SpectralDiagram.sliceFunctor`. Pullback along `p_j` assembles these into a cocone with vertex
`(p_i⁻¹𝒢)(p_i⁻¹ U)`, and `SpectralDiagram.canonicalMap` is the induced map out of the colimit,
which is bijective. Pullback sheaves are taken in the germ model `GermPullback.sheaf`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite

universe v u
universe v'

noncomputable section

namespace SpectralDiagram

variable {J : Type v} [Category.{v'} J] [IsCofiltered J] (D : SpectralDiagram.{v, u} J)

attribute [local instance] SpectralDiagram.isSpectralSpace

/-! ### Transition maps as bare functions -/

/-- A transition map of the diagram, as a bare function on underlying spaces. -/
def mapFun {j i : J} (a : j ⟶ i) : D.F.obj j → D.F.obj i := ConcreteCategory.hom (D.F.map a)

/-- A transition map of the diagram is continuous. -/
lemma mapFun_continuous {j i : J} (a : j ⟶ i) : Continuous (D.mapFun a) :=
  (D.F.map a).hom.continuous

/-- The transition maps compose as bare functions: `f_{a ≫ b} = f_b ∘ f_a`, pointwise. -/
lemma mapFun_comp {k j i : J} (a : k ⟶ j) (b : j ⟶ i) (z : D.F.obj k) :
    D.mapFun (a ≫ b) z = D.mapFun b (D.mapFun a z) := by
  unfold mapFun
  rw [D.F.map_comp, ConcreteCategory.comp_apply]

/-- The transition map along an identity morphism is the identity function. -/
lemma mapFun_id {j : J} (z : D.F.obj j) : D.mapFun (𝟙 j) z = z := by
  unfold mapFun
  rw [D.F.map_id, ConcreteCategory.id_apply]

/-- Applying a transition map of the diagram to a point is `mapFun`. -/
lemma map_apply_eq_mapFun {j i : J} (a : j ⟶ i) (z : D.F.obj j) : D.F.map a z = D.mapFun a z :=
  rfl

variable {i : J} (U : Opens (D.F.obj i))

/-! ### The diagram over the slice, and the canonical map -/

variable (𝒢 : (D.F.obj i).Sheaf (Type max v u))

/-! ### Injectivity of the canonical map -/

/-- The diagram of a `SpectralDiagram` is a spectral diagram: its objects are spectral spaces and
its transition maps are spectral maps. -/
lemma isSpectralDiagram : SpectralLimits.IsSpectralDiagram D.F :=
  ⟨D.isSpectralSpace, fun {_ _} a ↦ D.isSpectralMap a⟩

/-- A transition map of the diagram is spectral, as a bare function on underlying spaces. -/
lemma isSpectralMap_mapFun {j k : J} (a : j ⟶ k) : IsSpectralMap (D.mapFun a) :=
  D.isSpectralMap a

/-- A compatible family of points of the diagram is the family of coordinates of a point of the
inverse limit. -/
lemma exists_projFun_eq (x : ∀ m : J, D.F.obj m) (hx : x ∈ SpectralLimits.limitSet D.F) :
    ∃ w : D.invLimit, ∀ m : J, D.projFun m w = x m := by
  let t : LimitCone D.F := ⟨TopCat.limitCone D.F, TopCat.limitConeIsLimit D.F⟩
  refine ⟨(limit.isoLimitCone t).inv ⟨x, fun {_ _} c ↦ hx c⟩, fun m ↦ ?_⟩
  have h := ConcreteCategory.comp_apply (limit.isoLimitCone t).inv (limit.π D.F m)
    ⟨x, fun {_ _} c ↦ hx c⟩
  rw [limit.isoLimitCone_inv_π] at h
  unfold projFun proj invLimit
  rw [← h]
  rfl

private lemma isClosed_inter_constructible {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : @IsClosed X (constructibleTopology X) s)
    (ht : @IsClosed X (constructibleTopology X) t) :
    @IsClosed X (constructibleTopology X) (s ∩ t) :=
  @IsClosed.inter X s t (constructibleTopology X) hs ht

/-- A point of the limit whose `j`-th coordinate lies in a quasi-compact open `W ⊆ X_j` but outside
an open `S`, given that at every stage over `j` some point lying over `W` lies outside `S`. -/
lemma exists_projFun_mem_diff_of_forall_nonempty {j : J} {W S : Set (D.F.obj j)} (hWo : IsOpen W)
    (hWc : IsCompact W) (hS : IsOpen S)
    (hne : ∀ (m : J) (c : m ⟶ j), (D.mapFun c ⁻¹' (W \ S)).Nonempty) :
    ∃ x : D.invLimit, D.projFun j x ∈ W \ S := by
  have hcl : ∀ B : Over j, @IsClosed (D.F.obj B.left) (constructibleTopology (D.F.obj B.left))
      (D.mapFun B.hom ⁻¹' (W \ S)) := by
    intro B
    rw [Set.sdiff_eq, Set.preimage_inter]
    refine isClosed_inter_constructible ?_ ?_
    · exact (((D.isSpectralMap_mapFun B.hom).isCompact_preimage_of_isOpen hWo
        hWc).isClopen_constructibleTopology (hWo.preimage (D.mapFun_continuous B.hom))).1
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
