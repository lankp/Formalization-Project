/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/
AffineEssentialSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineDescent

/-!
# Being locally spanned by global sections is local

## Main definitions

* `SheafOfModules.IsLocallySpannedBySectionsAt`: every section over one object is locally a linear
  combination of restrictions of sections over the terminal object.

## Main results

* `SheafOfModules.isLocallySpannedBySectionsAt_of_sieve`: this holds at an object if it holds at the
  sources of a covering sieve.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w' w v u r m

namespace SheafOfModules

universe uC vC t

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- Restriction along a composite is the composite of the restrictions. -/
lemma restrictₛₗ_comp_apply (N : SheafOfModules.{m} R) {U V W : C} (h : V ⟶ U) (g : W ⟶ V)
    (n : N.val.obj (op U)) :
    N.val.restrictₛₗ (g ≫ h).op n = N.val.restrictₛₗ g.op (N.val.restrictₛₗ h.op n) := by
  simp only [PresheafOfModules.restrictₛₗ_apply, op_comp]
  exact N.val.map_comp_apply _ _ n

/-- Every section of `N` over `V` is locally a linear combination of restrictions of sections over
the terminal object `T`. -/
def IsLocallySpannedBySectionsAt {T : C} (hT : IsTerminal T) (N : SheafOfModules.{m} R)
    (V : C) : Prop :=
  ∀ n : N.val.obj (op V), ∃ S : Sieve V, S ∈ J V ∧
    ∀ ⦃W : C⦄ (g : W ⟶ V), S g → N.val.restrictₛₗ g.op n ∈ N.globalSectionSpan hT W

/-- The property `IsLocallySpannedBySectionsAt` holds at `V` if `V` has a covering whose members
have all their sections spanned by restrictions from `T`. -/
theorem isLocallySpannedBySectionsAt_of_exists_cover {T : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R) {V : C} {I : Type w'} (Y : I → C) (g : ∀ i, Y i ⟶ V)
    (hcov : Sieve.ofArrows Y g ∈ J V) (htop : ∀ i, N.globalSectionSpan hT (Y i) = ⊤) :
    N.IsLocallySpannedBySectionsAt hT V := by
  intro n
  refine ⟨Sieve.ofArrows Y g, hcov, fun {W} a ha ↦ ?_⟩
  rw [Sieve.mem_ofArrows_iff] at ha
  obtain ⟨i, c, rfl⟩ := ha
  rw [N.restrictₛₗ_comp_apply (g i) c n]
  exact N.restrict_mem_globalSectionSpan hT c
    (_root_.Submodule.eq_top_iff'.1 (htop i) (N.val.restrictₛₗ (g i).op n))

/-- The property `IsLocallySpannedBySectionsAt` holds at `V` if it holds at the sources of a
covering sieve of `V`. -/
theorem isLocallySpannedBySectionsAt_of_sieve {T : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R) {V : C} (Sv : Sieve V) (hSv : Sv ∈ J V)
    (h : ∀ ⦃Z : C⦄ (f : Z ⟶ V), Sv f → N.IsLocallySpannedBySectionsAt hT Z) :
    N.IsLocallySpannedBySectionsAt hT V := by
  intro n
  refine ⟨{ arrows := fun W g ↦ N.val.restrictₛₗ g.op n ∈ N.globalSectionSpan hT W
            downward_closed := fun {W W'} {g} hg c ↦ ?_ }, ?_, fun {W} g hg ↦ hg⟩
  · rw [N.restrictₛₗ_comp_apply g c n]
    exact N.restrict_mem_globalSectionSpan hT c hg
  · refine J.transitive hSv _ fun {Z} {f} hf ↦ ?_
    obtain ⟨Sz, hSz, hmem⟩ := h f hf (N.val.restrictₛₗ f.op n)
    refine J.superset_covering (fun {W} c hc ↦ ?_) hSz
    change N.val.restrictₛₗ (c ≫ f).op n ∈ N.globalSectionSpan hT W
    rw [N.restrictₛₗ_comp_apply f c n]
    exact hmem c hc

/-- A sheaf of modules is locally spanned by its sections over `T` if every object has a covering
sieve at whose sources `IsLocallySpannedBySectionsAt` holds. -/
theorem isLocallySpannedBySections_of_forall_sieve {T : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R)
    (h : ∀ V : C, ∃ Sv : Sieve V, Sv ∈ J V ∧
      ∀ ⦃Z : C⦄ (f : Z ⟶ V), Sv f → N.IsLocallySpannedBySectionsAt hT Z) :
    N.IsLocallySpannedBySections hT := fun V ↦
  let ⟨Sv, hSv, hZ⟩ := h V
  isLocallySpannedBySectionsAt_of_sieve hT N Sv hSv hZ

end SheafOfModules
