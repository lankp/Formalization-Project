/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Essential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Preliminaries.Tags.StacksAttribute

/-!
# Essential monomorphisms

A monomorphism `i : A ⟶ B` is *essential* if every nonzero subobject of `B` meets the image of `i`;
then `B` is an *essential extension* of `A`.

## Main definitions

* `Module.IsEssentialMono` — every nonzero subobject of the target of the monomorphism `i` has
  nonzero intersection with the image of `i`.

## Main results

* `Module.isEssentialMono_comp` — closure under composition.
* `Module.isEssentialMono_subtype_iff` — the elementwise criterion for submodules.

## References

* [Stacks Project, Tag 08XJ](https://stacks.math.columbia.edu/tag/08XJ)
* [Stacks Project, Tag 08XK](https://stacks.math.columbia.edu/tag/08XK)
* [Stacks Project, Tag 08XL](https://stacks.math.columbia.edu/tag/08XL)
* [Stacks Project, Tag 08XM](https://stacks.math.columbia.edu/tag/08XM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w z v u

namespace Module

/-- A monomorphism is essential if every nonzero subobject of its codomain has nonzero
intersection with its image. -/
@[stacks 08XJ "essential_injection"]
abbrev IsEssentialMono {𝒜 : Type u} [Category.{v} 𝒜] [HasZeroObject 𝒜] [HasPullbacks 𝒜]
    {A B : 𝒜} (i : A ⟶ B) [Mono i] : Prop :=
  ∀ B' : Subobject B, B' ≠ ⊥ → B' ⊓ Subobject.mk i ≠ ⊥

section Injections

variable {𝒜 : Type u} [Category.{v} 𝒜] [HasZeroObject 𝒜] [HasPullbacks 𝒜]

/-- The composite of two essential monomorphisms is essential. -/
@[stacks 08XK "essential_extension_trans"]
theorem isEssentialMono_comp {A B C : 𝒜} (i : A ⟶ B) (j : B ⟶ C) [Mono i] [Mono j]
    (hi : IsEssentialMono i) (hj : IsEssentialMono j) : IsEssentialMono (i ≫ j) := by
  intro X hX
  let P : Subobject B := (Subobject.pullback j).obj X
  have hPX : (Subobject.map j).obj P = X ⊓ Subobject.mk j := by
    rw [inf_comm]
    change (Subobject.map j).obj P = (Subobject.inf.obj (Quotient.mk'' (MonoOver.mk j))).obj X
    exact (Subobject.inf_eq_map_pullback' (MonoOver.mk j) X).symm
  have hP : P ≠ ⊥ := fun h ↦ hj X hX (by rw [← hPX, h, Subobject.map_bot])
  rw [show X ⊓ Subobject.mk (i ≫ j) =
      (Subobject.map j).obj (P ⊓ Subobject.mk i) by
    rw [Subobject.inf_map, hPX, Subobject.map_mk, inf_assoc,
      inf_eq_right.mpr (Subobject.mk_le_mk_of_comm i (by simp))]]
  exact fun h ↦ hi P hP (Subobject.map_obj_injective j (h.trans (Subobject.map_bot j).symm))

end Injections

private lemma subobjectModule_mk_eq_range {R : Type u} [Ring R]
    {A B : ModuleCat.{z, u} R} (f : A ⟶ B) [Mono f] :
    ModuleCat.subobjectModule B (Subobject.mk f) = LinearMap.range f.hom := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact ⟨(Subobject.underlyingIso f).hom y,
      ConcreteCategory.congr_hom (Subobject.underlyingIso_hom_comp_eq_mk f) y⟩
  · rintro x ⟨y, rfl⟩
    refine ⟨(Subobject.underlyingIso f).inv y, ?_⟩
    simp

/-- A nonzero element has a nonzero multiple in the image of an essential monomorphism. -/
private theorem IsEssentialMono.exists_smul_mem_range {R : Type u} [Ring R]
    {A B : ModuleCat.{z, u} R} {f : A ⟶ B} [Mono f] (h : IsEssentialMono f) (x : (↑B : Type z))
    (hx : x ≠ 0) :
    ∃ (r : R),
      Membership.mem (γ := Submodule R (↑B : Type z))
      ((B.subobjectModule : Subobject B → Submodule R (↑B : Type z)) (Subobject.mk f) : Submodule R
      (↑B : Type z)) (r • x) ∧ r • x ≠ 0 := by
  let P : Submodule R B := R ∙ x
  have hP : P ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨x, Submodule.mem_span_singleton_self x, hx⟩
  have hcat := h ((ModuleCat.subobjectModule B).symm P) (by
    intro hbot
    apply hP
    have := congrArg (ModuleCat.subobjectModule B) hbot
    rw [OrderIso.apply_symm_apply] at this
    exact this.trans (ModuleCat.subobjectModule B).map_bot)
  have hmeet : P ⊓ ModuleCat.subobjectModule B (Subobject.mk f) ≠ ⊥ := by
    intro hbot
    apply hcat
    apply (ModuleCat.subobjectModule B).injective
    rw [OrderIso.map_inf, OrderIso.apply_symm_apply]
    exact hbot.trans (ModuleCat.subobjectModule B).map_bot.symm
  obtain ⟨y, hy⟩ := Submodule.nonzero_mem_of_bot_lt ((bot_lt_iff_ne_bot).2 hmeet)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp y.2).1
  exact ⟨r, by simpa [hr] using (Submodule.mem_inf.mp y.2).2,
    by simpa [hr] using fun hzero ↦ hy (Subtype.ext hzero)⟩

private lemma isEssentialMono_iff_smul_mem_range {R : Type u} [Ring R]
    {A B : ModuleCat.{z, u} R} (f : A ⟶ B) [Mono f] :
    IsEssentialMono f ↔
      ∀ x : B, x ≠ 0 → ∃ r : R, r • x ∈ LinearMap.range f.hom ∧ r • x ≠ 0 := by
  rw [← subobjectModule_mk_eq_range f]
  constructor
  · exact IsEssentialMono.exists_smul_mem_range
  · intro h B' hB' hbot
    have hbot' := congrArg (ModuleCat.subobjectModule B) hbot
    rw [OrderIso.map_inf] at hbot'
    have hBsub : ModuleCat.subobjectModule B B' ≠ ⊥ := by
      intro hz
      apply hB'
      apply (ModuleCat.subobjectModule B).injective
      exact hz.trans (ModuleCat.subobjectModule B).map_bot.symm
    obtain ⟨x, hx⟩ := Submodule.nonzero_mem_of_bot_lt ((bot_lt_iff_ne_bot).2 hBsub)
    have hx0 : x.1 ≠ 0 := fun hx0 ↦ hx (Subtype.ext hx0)
    obtain ⟨r, hrange, hr0⟩ := h x.1 hx0
    have hz : r • x.1 ∈ ModuleCat.subobjectModule B B' ⊓
        ModuleCat.subobjectModule B (Subobject.mk f) :=
      ⟨by simpa using Submodule.smul_mem _ r x.2, hrange⟩
    rw [hbot', (ModuleCat.subobjectModule B).map_bot] at hz
    exact hr0 (by simpa using hz)

/-- A submodule inclusion is essential if and only if every nonzero element of the ambient
module has a nonzero scalar multiple lying in the submodule. -/
@[stacks 08XM]
theorem isEssentialMono_subtype_iff {R : Type u} [Ring R]
    {N : ModuleCat.{v} R} (M : Submodule R N) :
    IsEssentialMono (ModuleCat.ofHom M.subtype) ↔
      ∀ x : N, x ≠ 0 → ∃ f : R, (f • x ∈ M ∧ f • x ≠ 0) := by
  simpa using isEssentialMono_iff_smul_mem_range (ModuleCat.ofHom M.subtype)

section FilteredColimit

noncomputable section

-- The abelian finite-limits instance is pinned at a high priority: the `ModuleCat`
-- countable-limits API in scope supplies a second, definitionally equal instance.
end

end FilteredColimit

end Module
