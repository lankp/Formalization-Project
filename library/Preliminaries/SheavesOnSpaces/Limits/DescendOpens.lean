/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Limits/DescendOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Stalks

public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.Topology.Spectral.InverseLimits
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Sheafify

/-!
# Sections of a colimit of sheaves on a cofiltered limit of spectral spaces (Stacks 0A33)

Let `J` be a cofiltered category, `X_j` a diagram of spectral spaces over `J` with spectral
transition maps `f_a`, and `X = lim_j X_j` the limit with projections `p_j`.  Give each `X_j` a
sheaf of sets `F_j` and each `a : j ⟶ i` an `f_a`-map `φ_a : F_i → F_j`, subject to the cocycle
condition; this is exactly a functor `E : J ⥤ PresheafedSpace` whose spaces are the `X_j`, and it
is packaged as `SpectralSheafSystem`.  Write `F = colim_j p_j⁻¹F_j` on `X`.

**Stacks 0A33** asserts that for `U ⊆ X_i` a quasi-compact open the canonical map
`colim_{a : j → i} F_j(f_a⁻¹U) → F(p_i⁻¹U)` is bijective.

The proof is the source's own.  `p_i⁻¹U` is a quasi-compact open of the spectral space `X` by
Stacks 0A2Z, so Stacks 009F (4) identifies `F(p_i⁻¹U)` with `colim_j (p_j⁻¹F_j)(p_i⁻¹U)`; a section
of `p_j⁻¹F_j` over `p_i⁻¹U` is a section over `p_k⁻¹(f_a⁻¹U)` for any stage `a : k ⟶ i` below `j`
and `i`, and Stacks 0A32 — applied to the single sheaf `F_k` and the quasi-compact open `f_a⁻¹U` —
writes it as coming from a section of `f_b⁻¹F_k` at a further stage, which the adjunction map turns
into a section of `F_{k'}`.  Injectivity runs the same identifications backwards, the equality of
two sections at a finite stage coming from the argument of Stacks 0A2W.

## Contents

* `SpectralSheafSystem`, and `diagram`/`sheafAt` presenting its underlying `SpectralDiagram`.
* The `f_a`-maps on sections and germs — `push`, `pushGerm`, `pushRes` — with the cocycle laws
  `germ_push_push`, `germ_push_id`, `pushRes_id`, `pushRes_pushRes`.
* `pullback j`, the germ-model `p_j⁻¹F_j`, and `pullbackSystem : Jᵒᵖ ⥤ Sheaf`, the system
  `j ↦ p_j⁻¹F_j`, strictly functorial.
* `exists_adj`: a section of `f_b⁻¹F_j` over `W ⊆ X_k` comes from a section of `F_k` over `W`.
  This is the surjectivity input for 0A33.
* `exists_stage_germ_eq` / `exists_stage_push_eq`: two sections of `F_k` over a quasi-compact
  `W` whose germs agree at every point of `X` over `W` become equal at a finite stage.  This is
  the Stacks 0A2W argument and the injectivity input for 0A33.
* `colimitPullback`, the sheaf `F = colim_j p_j⁻¹F_j`, and `bijective_colimitCanonicalMap`:
  `colim_j (p_j⁻¹F_j)(p_i⁻¹U) → F(p_i⁻¹U)` is bijective for `U` quasi-compact.  This is part (4)
  of Stacks 009F applied to `pullbackSystem`, its hypothesis supplied by
  `SpectralDiagram.hasFiniteCompactCofinalCovers_comapProj`.
* `comapProj_stageOpen` (`p_i⁻¹U = p_j⁻¹(f_a⁻¹U)`, which lets sections of the different `F_j` be
  compared over one open of the limit), and `stageFunctor`, the diagram `a ↦ F_j(f_a⁻¹U)` over
  `(Over i)ᵒᵖ` that is the left-hand side of 0A33.
* `stageColimitMap`, the canonical map of 0A33, and `bijective_stageColimitMap`, which is the
  lemma.

Note that `bijective_colimitCanonicalMap` is **not** 0A33: it concerns `(p_j⁻¹F_j)(p_i⁻¹U)`,
whereas the tag concerns `F_j(f_a⁻¹U)`.  The reindexing along `comapProj_stageOpen` is a required
step, not a formality, and the two must not be conflated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite
open AlgebraicGeometry

universe v u w
universe v'

noncomputable section

namespace SpectralSheafSystem

variable {J : Type v} [Category.{v'} J] [IsCofiltered J]




/-! ### Two general facts about sheaves of sets -/

/-- Two germs of a sheaf at the same point are equal as soon as they are equal as elements of the
total space of germs. -/
lemma germs_snd_eq {Y : TopCat.{w}} {𝒢 : Y.Presheaf (Type w)} {y : Y} {ξ ζ : 𝒢.stalk y}
    (h : (⟨y, ξ⟩ : GermPullback.Germs 𝒢) = ⟨y, ζ⟩) : ξ = ζ :=
  eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp h).2

/-- A family of sections of a sheaf on a covering of `U`, any two of which have the same germ at
every common point, comes from a section over `U` with those germs. -/
lemma exists_section_of_germ_agree {Y : TopCat.{w}} (𝒢 : Y.Sheaf (Type w)) (U : Opens Y)
    {ι : Type w} (A : ι → Opens Y) (hA : ∀ l, A l ≤ U) (hcov : ∀ x ∈ U, ∃ l, x ∈ A l)
    (s : ∀ l, 𝒢.presheaf.obj (op (A l)))
    (hagree : ∀ (l l' : ι) (x : Y) (hx : x ∈ A l) (hx' : x ∈ A l'),
      𝒢.presheaf.germ (A l) x hx (s l) = 𝒢.presheaf.germ (A l') x hx' (s l')) :
    ∃ t : 𝒢.presheaf.obj (op U), ∀ (l : ι) (x : Y) (hx : x ∈ A l) (hxU : x ∈ U),
      𝒢.presheaf.germ U x hxU t = 𝒢.presheaf.germ (A l) x hx (s l) := by
  have hcompat : Presheaf.IsCompatible 𝒢.presheaf A s := by
    intro l l'
    refine Presheaf.section_ext 𝒢 (A l ⊓ A l') _ _ fun x hx ↦ ?_
    rw [𝒢.presheaf.germ_res_apply, 𝒢.presheaf.germ_res_apply]
    exact hagree l l' x hx.1 hx.2
  obtain ⟨t, ht, -⟩ := 𝒢.existsUnique_gluing' A U (fun l ↦ homOfLE (hA l))
    (fun x hx ↦ Opens.mem_iSup.mpr (hcov x hx)) s hcompat
  refine ⟨t, fun l x hx hxU ↦ ?_⟩
  rw [← ht l]
  exact (𝒢.presheaf.germ_res_apply (homOfLE (hA l)) x hx t).symm

/-! ### The colimit `F = colim_j p_j⁻¹F_j` -/

omit [Category.{v'} J] [IsCofiltered J] in
/-- `Jᵒᵖ` is small relative to the universe `max v u` of the sheaves of the system, which is what
the colimit constructions of `DirectedColimitOfSheaves` require of their index category. -/
lemma small_indexOp : Small.{max v u} Jᵒᵖ := small_max.{u} _

attribute [local instance] small_indexOp

/-! ### The left-hand side of Stacks 0A33: the diagram of stage sections -/

section StageSections

variable {i : J}

omit [IsCofiltered J] in
/-- The opposite slice `(Over i)ᵒᵖ`, the index shape of the left-hand side of Stacks 0A33, is
small relative to the universe `max v u` of the sheaves of the system.  Its objects live in
`Type (max v v')`, so this is exactly `UnivLE.{max v v', max v u}`; when the index morphisms
live in the same universe as the index objects it is automatic.

Stated and installed as a local instance of its own because the floating `small_indexOp` above
would otherwise be tried here with its universes undetermined, which leaves instance search
stuck on `max u v =?= max (max v v') ?u` rather than failing. -/
lemma small_sliceOp [UnivLE.{max v v', max v u}] : Small.{max v u} ((Over i)ᵒᵖ) :=
  UnivLE.small _

end StageSections

end SpectralSheafSystem

end
