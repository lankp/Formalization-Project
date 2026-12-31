/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompactImageFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SchemeImageDominant
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HomOfCompEq
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver

/-!
# Closed subspaces of a represented algebraic space and ideal sheaves

A closed subspace of the algebraic space which an object `V` of the site represents is the range of
a closed immersion `j : R ⟶ V`, and `j` is determined by its kernel, an ideal sheaf on the scheme
`V`.  In these terms the scheme-theoretic image of a morphism `f : T ⟶ V` is given by the kernel of
`f`.

## Main results

* `AlgebraicGeometry.Space.range_yoneda_map_le_iff_ker_le`: `f` factors through a closed immersion
  `j` if and only if the kernel of `j` lies in that of `f`.
* `AlgebraicGeometry.Space.exists_isClosedImmersion_schemeTheoreticImageSubfunctor_eq_range`: the
  scheme-theoretic image of `f` is the range of a closed immersion with the kernel of `f`.
* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_yoneda_eq_top_iff`: the scheme-theoretic
  image of `f` is everything if and only if `f` is scheme-theoretically dominant.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {A R T V : BigFppfOver B S hS}

/-- A morphism `g` of the site factors through a closed immersion `j` if and only if the kernel of
`j` is contained in the kernel of `g`. -/
theorem range_yoneda_map_le_iff_ker_le (j : R ⟶ V) (g : T ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)] :
    Subfunctor.range (yoneda.map g) ≤ Subfunctor.range (yoneda.map j) ↔
      ((BigFppfOver.toScheme B S hS).map j).ker ≤ ((BigFppfOver.toScheme B S hS).map g).ker := by
  constructor
  · intro h
    obtain ⟨l, hl : l ≫ j = g⟩ := h (op T) ⟨𝟙 T, Category.id_comp g⟩
    rw [← hl, Functor.map_comp]
    exact Scheme.Hom.le_ker_comp _ _
  · intro h
    let k := IsClosedImmersion.lift ((BigFppfOver.toScheme B S hS).map j)
      ((BigFppfOver.toScheme B S hS).map g) h
    have hk : k ≫ (BigFppfOver.toScheme B S hS).map j = (BigFppfOver.toScheme B S hS).map g :=
      IsClosedImmersion.lift_fac _ _ h
    let l : T ⟶ R := BigFppfOver.homOfCompEq B S hS k (by
      rw [← BigFppfOver.toScheme_map_comp_hom j, ← Category.assoc, hk,
        BigFppfOver.toScheme_map_comp_hom])
    have hl : l ≫ j = g := (BigFppfOver.toScheme B S hS).map_injective (by
      rw [Functor.map_comp, BigFppfOver.toScheme_map_homOfCompEq, hk])
    rw [← hl, Functor.map_comp]
    exact Subfunctor.range_comp_le _ _

/-- Two closed immersions of the site have the same range if and only if they have the same
kernel. -/
theorem range_yoneda_map_eq_iff_ker_eq (j : R ⟶ V) (k : T ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)]
    [AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map k)] :
    Subfunctor.range (yoneda.map j) = Subfunctor.range (yoneda.map k) ↔
      ((BigFppfOver.toScheme B S hS).map j).ker = ((BigFppfOver.toScheme B S hS).map k).ker := by
  rw [le_antisymm_iff, le_antisymm_iff, range_yoneda_map_le_iff_ker_le,
    range_yoneda_map_le_iff_ker_le, and_comm]

/-- The scheme-theoretic image of a morphism `f` of the site is the range of a closed immersion with
the same kernel as `f`. -/
theorem exists_isClosedImmersion_schemeTheoreticImageSubfunctor_eq_range (f : A ⟶ V) :
    ∃ (R : BigFppfOver B S hS) (j : R ⟶ V),
      AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
      ((BigFppfOver.toScheme B S hS).map j).ker = ((BigFppfOver.toScheme B S hS).map f).ker ∧
      schemeTheoreticImageSubfunctor B S hS (yoneda.map f) = Subfunctor.range (yoneda.map j) := by
  let i := ((BigFppfOver.toScheme B S hS).map f).imageι
  let j := BigFppfOver.siteMapOver B S hS V
    ((Scheme.size_le_of_mono_quasiCompact i).trans_lt V.left.property) i
  have hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j) :=
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion i)
  have hker : ((BigFppfOver.toScheme B S hS).map j).ker =
      ((BigFppfOver.toScheme B S hS).map f).ker := by
    rw [BigFppfOver.toScheme_map_siteMapOver]
    exact Scheme.IdealSheafData.ker_subschemeι _
  refine ⟨_, j, hj, hker, le_antisymm (schemeTheoreticImageSubfunctor_le B S hS _
    (isClosedSubspace_range_yoneda_map B S hS j hj)
    ((range_yoneda_map_le_iff_ker_le B S hS j f).2 hker.le)) ?_⟩
  obtain ⟨T, k, hk, hT⟩ := exists_closedImmersion_range B S hS
    (schemeTheoreticImageSubfunctor B S hS (yoneda.map f))
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS _ (isAlgebraicSpace_yoneda B S hS V))
  rw [hT, range_yoneda_map_le_iff_ker_le, hker, ← range_yoneda_map_le_iff_ker_le, ← hT]
  exact range_le_schemeTheoreticImageSubfunctor B S hS _

/-- **The scheme-theoretic image of a morphism of the site is everything if and only if the morphism
is scheme-theoretically dominant.** -/
theorem schemeTheoreticImageSubfunctor_yoneda_eq_top_iff (f : A ⟶ V) :
    schemeTheoreticImageSubfunctor B S hS (yoneda.map f) = ⊤ ↔
      IsSchemeTheoreticallyDominant ((BigFppfOver.toScheme B S hS).map f) := by
  obtain ⟨R, j, _, hker, h⟩ :=
    exists_isClosedImmersion_schemeTheoreticImageSubfunctor_eq_range B S hS f
  have hid : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (𝟙 V)) := by
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have htop : (⊤ : Subfunctor (yoneda.obj V)) = Subfunctor.range (yoneda.map (𝟙 V)) := by
    rw [CategoryTheory.Functor.map_id, Subfunctor.range_id]
  rw [h, htop, range_yoneda_map_eq_iff_ker_eq, hker,
    CategoryTheory.Functor.map_id, Scheme.Hom.ker_eq_bot_of_isIso (𝟙 _)]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.ker_eq_bot⟩

end AlgebraicGeometry.Space

end
