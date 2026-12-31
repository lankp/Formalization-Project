/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FibreSupportDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.MoreOnFlatness.Devissage.Defs
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.FreeMap
public import SchemeTheory.MorphismsOfSchemes.Support.Functoriality
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.KernelGlue
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Dimension of the supports in the fibres

## Main results

* `AlgebraicGeometry.exists_topologicalKrullDim_supp_fiber_lt`: the supports of a module in the
  fibres of a morphism of finite type to a quasi-compact scheme have bounded dimension.
* `AlgebraicGeometry.topologicalKrullDim_supp_cokernel_fiber_lt`: let the fibres of `f : X ⟶ S` be
  irreducible of dimension at most `n` and `α` a homomorphism of modules on `X` that is an
  isomorphism on an open that surjects onto `S`. The supports of the cokernel in the fibres have
  dimension less than `n`.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
* [Stacks Project, Tag 057S](https://stacks.math.columbia.edu/tag/057S)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 0A3V](https://stacks.math.columbia.edu/tag/0A3V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The supports of a module in the fibres of a morphism of finite type to a quasi-compact scheme
have dimension less than some `n`.  See also [SGA, 4 XVII 5.1.4]. -/
theorem exists_topologicalKrullDim_supp_fiber_lt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] [CompactSpace S] (F : X.Modules) :
    ∃ n : ℕ, ∀ s : S, topologicalKrullDim
      (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F)) < n := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_fiber_le f
  refine ⟨n + 1, fun s ↦ lt_of_le_of_lt
    ((topologicalKrullDim_subspace_le (f.fiber s) _).trans (hn s)) ?_⟩
  exact_mod_cast Nat.lt_succ_self n

/-- A module is flat over the base at every point outside its support. -/
theorem isFlatOverAt_of_notMem_supp {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    (hx : x ∉ SheafOfModules.supp F) :
    IsFlatOverAt f.toLRSHom.toShHom F x := by
  have : Subsingleton (F.presheaf.stalk x) :=
    not_nontrivial_iff_subsingleton.mp fun _ ↦
      let ⟨a, ha⟩ := exists_ne (0 : F.presheaf.stalk x)
      hx ⟨a, ha⟩
  let : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  change Module.Flat (S.presheaf.stalk (f x)) (F.presheaf.stalk x)
  infer_instance

/-- The relative dimension of an elementary dévissage of `F` at `x` is less than every strict bound
for the dimension of the support of `F` in the fibre through `x`. -/
theorem ElementaryDevissage.dimension_lt {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (D : ElementaryDevissage f F x hx) {n : ℕ}
    (hdim : topologicalKrullDim
      (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) < n) :
    D.n < n := by
  have hle := topologicalKrullDimAt_le_topologicalKrullDim
    (X := SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    ⟨f.asFiber x, hx⟩
  rw [D.dimension] at hle
  exact_mod_cast lt_of_le_of_lt hle hdim

/-- An open that surjects onto the base contains the generic points of the irreducible fibres. -/
theorem genericPoint_mem_open_of_surjective_on_base {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ s : S, IrreducibleSpace (f.fiber s)] (V : X.Opens)
    (hV : Function.Surjective (V.ι ≫ f).base) (s : S) :
    f.fiberι s (genericPoint (f.fiber s)) ∈ V := by
  obtain ⟨v, hv⟩ := hV s
  change f (V.ι v) = s at hv
  subst s
  have hv' : f.asFiber (V.ι v) ∈ (f.fiberι (f (V.ι v))) ⁻¹' (V : Set X) := by
    change f.fiberι (f (V.ι v)) (f.asFiber (V.ι v)) ∈ V
    rw [f.fiberι_asFiber]
    exact v.2
  have hopen : IsOpen ((f.fiberι (f (V.ι v))) ⁻¹' (V : Set X)) :=
    V.2.preimage (f.fiberι (f (V.ι v))).continuous
  exact (IsGenericPoint.mem_open_set_iff
    (genericPoint_spec (f.fiber (f (V.ι v)))) hopen).2
    ⟨f.asFiber (V.ι v), by simpa using hv'⟩

/-- Let the fibres of `f` be irreducible of dimension at most `n`.  If the support of `F` is
disjoint from an open that surjects onto the base, then the supports of `F` in the fibres have
dimension less than `n`. -/
theorem topologicalKrullDim_supp_fiber_lt_of_disjoint_surjective_open {X S : Scheme.{u}}
    (f : X ⟶ S) [∀ s : S, IrreducibleSpace (f.fiber s)] (F : X.Modules) [F.IsFiniteType]
    (V : X.Opens) (hV : Function.Surjective (V.ι ≫ f).base)
    (hFV : Disjoint (SheafOfModules.supp F) (V : Set X)) {n : ℕ}
    (hdim : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ n) :
    ∀ s : S, topologicalKrullDim
      (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F)) < n := by
  intro s
  have : ((Scheme.Modules.pullback (f.fiberι s)).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (f.fiberι s).toLRSHom.toShHom F
  have hmiss : genericPoint (f.fiber s) ∉
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
    rw [DCAG.Modules.supp_pullback]
    exact fun hmem ↦ Set.disjoint_left.mp hFV hmem
      (genericPoint_mem_open_of_surjective_on_base f V hV s)
  have hfin : topologicalKrullDim (f.fiber s) ≠ ⊤ :=
    ne_top_of_le_ne_top (fun he ↦ ENat.natCast_ne_top n (WithBot.coe_eq_coe.mp he)) (hdim s)
  exact lt_of_lt_of_le (topologicalKrullDim_supp_lt_of_notMem hfin _ hmiss) (hdim s)

/-- If the restriction of `F` to `V` is zero, then the support of `F` is disjoint from `V`. -/
theorem disjoint_supp_of_isZero_pullback_open {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType]
    (V : X.Opens) (hV : IsZero ((Scheme.Modules.pullback V.ι).obj F)) :
    Disjoint (SheafOfModules.supp F) (V : Set X) := by
  rw [Set.disjoint_left]
  intro x hx hxV
  have h := SheafOfModules.supp_eq_empty_of_isZero hV
  rw [DCAG.Modules.supp_pullback] at h
  have hx' : (⟨x, hxV⟩ : V) ∈ V.ι ⁻¹' SheafOfModules.supp F := hx
  rw [h] at hx'
  exact hx'

/-- Let the fibres of `f` be irreducible of dimension at most `n` and `α` a homomorphism that is an
isomorphism on an open that surjects onto the base.  The supports of the cokernel of `α` in the
fibres have dimension less than `n`. -/
theorem topologicalKrullDim_supp_cokernel_fiber_lt {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ s : S, IrreducibleSpace (f.fiber s)] {G F : X.Modules} [F.IsFiniteType] (α : G ⟶ F)
    (V : X.Opens) (hV : Function.Surjective (V.ι ≫ f).base)
    (hα : IsIso ((Scheme.Modules.pullback V.ι).map α)) {n : ℕ}
    (hdim : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ n) :
    ∀ s : S, topologicalKrullDim
      (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj (cokernel α))) < n := by
  have hepi : Epi (cokernel.π α) := inferInstance
  have : (cokernel α).IsFiniteType :=
    @DCAG.SheafOfModules.isFiniteType_of_epi'.{u} _ _ _ _ _ _ _ _ _ (cokernel.π α)
      inferInstance hepi
  exact topologicalKrullDim_supp_fiber_lt_of_disjoint_surjective_open f (cokernel α) V hV
    (disjoint_supp_of_isZero_pullback_open _ V
      ((CategoryTheory.Limits.isZero_cokernel_of_epi
        ((Scheme.Modules.pullback V.ι).map α)).of_iso
          (PreservesCokernel.iso (Scheme.Modules.pullback V.ι) α))) hdim

end AlgebraicGeometry
