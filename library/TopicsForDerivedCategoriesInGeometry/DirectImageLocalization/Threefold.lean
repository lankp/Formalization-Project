/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.FibreClosure
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.NowhereDense
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs

/-!
# Fibres of proper birational morphisms from threefolds

Let $f \colon Y \to X$ be a proper birational morphism of integral Noetherian algebraic spaces with
$\dim Y \leq 3$.  Then every fibre of $f$ has dimension at most $2$.

## Main results

* `DCAG.AlgebraicSpace.IsBirationalHom.fibreDimensionLE_two`: the bound.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Corollary A.7.

## Tags

algebraic space, birational morphism, dimension of fibres
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space TopologicalSpace

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- In `WithBot ℕ∞`, if $a + 1 \leq 3$, then $a \leq 2$. -/
private theorem le_two_of_add_one_le_three {a : WithBot ℕ∞} (h : a + 1 ≤ 3) : a ≤ 2 :=
  ENat.WithBot.add_le_add_one_right_iff.1 (h.trans_eq (by norm_num))

/-- In a Noetherian integral algebraic space the closure of a point which is not generic has
dimension less than the space. -/
private theorem topologicalKrullDim_closure_add_one_le (hX : IsNoetherianSpace X)
    (hXi : IsIntegralSpace B S hS X.1) {x : Pts X} (hx : ¬ IsGenericPoint x Set.univ) :
    topologicalKrullDim (closure ({x} : Set (Pts X))) + 1 ≤ topologicalKrullDim (Pts X) := by
  have : NoetherianSpace (Pts X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  have : IrreducibleSpace (Pts X) := hXi.2.2
  exact Topology.topologicalKrullDim_add_one_le_of_ne_univ isClosed_closure hx

attribute [local instance] pointTopology in
/-- The fibre of an isomorphism over the spectrum of a field has dimension $0$. -/
private theorem dimension_pullback_eq_zero_of_isIso (f : Y ⟶ X) [IsIso f] (s : Representative X) :
    dimension B S hS (pullback f s.hom).1 (pullback f s.hom).2 = 0 := by
  have := subsingleton_pts_space s
  have hs := isDecentSpace_of_isNoetherianSpace (BaseChange.isNoetherianSpace_space s)
  have : Nonempty (Pts s.space) :=
    ⟨(pointsEquivScheme B S hS (s.siteObject B S hS X.1)).symm (⊥ : PrimeSpectrum s.carrier)⟩
  have : IsIso (pullback.snd f s.hom).hom :=
    (ObjectProperty.ι (IsAlgebraicSpace B S hS)).map_isIso (pullback.snd f s.hom)
  rw [dimension_eq_of_iso B S hS (pullback f s.hom).2 s.space.2 (asIso (pullback.snd f s.hom).hom),
    ← topologicalKrullDim_points_eq_dimension_of_isDecentSpace B S hS s.space.2 hs,
    topologicalKrullDim_eq_zero_of_discreteTopology_nonempty]

namespace IsBirationalHom

variable {f : Y ⟶ X}

/-- A birational morphism to an integral Noetherian algebraic space of dimension $0$ is an
isomorphism: the space is a single point, so the dense open subspace over which the morphism is an
isomorphism is the whole space. -/
theorem isIso_of_topologicalKrullDim_lt_one (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hXi : IsIntegralSpace B S hS X.1) (hd : topologicalKrullDim (Pts X) < 1) :
    Subsingleton (Pts X) ∧ IsIso f := by
  have : T0Space (Pts X) := t0Space_points_of_isDecentSpace B S hS X.2 hXi.2.1
  have hgen (x : Pts X) : IsGenericPoint x Set.univ := by
    by_contra hx
    have : Nonempty (closure ({x} : Set (Pts X))) := ⟨x, subset_closure rfl⟩
    refine ((topologicalKrullDim_closure_add_one_le hX hXi hx).trans_lt hd).not_ge ?_
    exact le_add_of_nonneg_left topologicalKrullDim_nonneg
  have hs : Subsingleton (Pts X) := ⟨fun x y ↦ (hgen x).eq (hgen y)⟩
  refine ⟨hs, ?_⟩
  obtain ⟨U, hU, hUX, -, hfU⟩ := h
  have : Nonempty (Pts X) := hXi.2.2.toNonempty
  have hUu : Set.range (pointsMap B S hS U.toFunctor U.ι) = Set.univ :=
    Set.Nonempty.eq_univ hUX.nonempty
  have hU' : (⊤ : Subfunctor X.1) ≤ U :=
    le_of_range_pointsMap_ι_subset B S hS hU (hUu ▸ Set.subset_univ _)
  have : IsIso f.hom := (NatTrans.isIso_iff_isIso_app _).2 fun T ↦
    (isIso_iff_bijective _).2 ((Function.bijective_iff_existsUnique _).2 fun t ↦
      (isIso_pullback_snd_iff f.hom U).1 hfU T t (hU' T trivial))
  have : IsIso ((ObjectProperty.ι (IsAlgebraicSpace B S hS)).map f) := this
  exact isIso_of_reflects_iso f (ObjectProperty.ι _)

/-- **Corollary A.7** (`cor:appendix-generation-threefold`).  The fibres of a proper birational
morphism of integral Noetherian algebraic spaces have dimension at most $2$ if the source has
dimension at most $3$.

Source statement: Let $f \colon Y \to X$ be a proper birational morphism of integral Noetherian
algebraic spaces.  Suppose that $\dim Y \leq 3$.  Then
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$. -/
@[paper Lan26m "cor:appendix-generation-threefold"]
theorem fibreDimensionLE_two (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hXi : IsIntegralSpace B S hS X.1) (hYi : IsIntegralSpace B S hS Y.1)
    (hd : dimension B S hS Y.1 Y.2 ≤ 3) :
    DirectImageLocalization.FibreDimensionLE f hX.2.1 2 := by
  intro x
  rw [Nat.cast_ofNat]
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have : Nonempty (Pts X) := ⟨x⟩
  have : QuasiSober (Pts Y) := quasiSober_points_of_isDecentSpace B S hS Y.2 hYi.2.1
  have : IrreducibleSpace (Pts Y) := hYi.2.2
  rw [← topologicalKrullDim_points_eq_dimension_of_isDecentSpace B S hS Y.2 hYi.2.1] at hd
  obtain ⟨y, hyx, hy⟩ := exists_ptsMap_eq_topologicalKrullDim_closure_eq f hX hf
    (h.surjective_ptsMap hf x)
  by_cases hx : IsGenericPoint x Set.univ
  · have hy' : closure {y} = Set.univ := by
      rw [(h.ptsMap_eq_iff hX hx (genericPoint_spec (Pts Y)) y).1 hyx]
      exact genericPoint_spec (Pts Y)
    rw [hy', hx.def, (Homeomorph.Set.univ (Pts Y)).isHomeomorph.topologicalKrullDim_eq,
      (Homeomorph.Set.univ (Pts X)).isHomeomorph.topologicalKrullDim_eq] at hy
    by_cases hd1 : 1 ≤ topologicalKrullDim (Pts X)
    · exact le_two_of_add_one_le_three ((add_le_add_right hd1 _).trans (hy ▸ hd))
    · obtain ⟨-, hfi⟩ := h.isIso_of_topologicalKrullDim_lt_one hX hXi (not_le.1 hd1)
      exact (dimension_pullback_eq_zero_of_isIso f _).trans_le (by norm_num)
  · have : QuasiSober (Pts X) := quasiSober_points_of_isDecentSpace B S hS X.2 hXi.2.1
    have : IrreducibleSpace (Pts X) := hXi.2.2
    have hyg : ¬ IsGenericPoint y Set.univ := fun hy' ↦ hx <| by
      rw [← hyx, (h.ptsMap_eq_iff hX (genericPoint_spec (Pts X)) hy' y).2 rfl]
      exact genericPoint_spec (Pts X)
    have h₁ := le_two_of_add_one_le_three
      ((topologicalKrullDim_closure_add_one_le hY hYi hyg).trans hd)
    have : Nonempty (closure ({x} : Set (Pts X))) := ⟨x, subset_closure rfl⟩
    exact (le_add_of_nonneg_right topologicalKrullDim_nonneg).trans (hy ▸ h₁)

end IsBirationalHom

end DCAG.AlgebraicSpace
