/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IndependenceBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Projective resolutions and the vanishing of left derived functors

If the left derived functors of a right exact functor `F` vanish at `X` in positive degrees, then
`F` sends a projective resolution of `X` to a resolution of `F X`.

## Main results

* `RingTheory.TorIndependence.quasiIso_map_projectiveResolution_of_isZero_leftDerived`: the
  statement for a right exact functor.
* `RingTheory.TorIndependence.quasiIso_tensor_map_projectiveResolution_of_isZero_Tor`: the statement
  for a tensor product.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace RingTheory.TorIndependence

/-- If the `n`-th left derived functor of `F` vanishes at `X`, then `F` of a projective resolution
of `X` is exact in degree `n`. -/
private theorem exactAt_map_projectiveResolution_of_isZero_leftDerived
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasProjectiveResolutions C] (F : C ⥤ D) [F.Additive]
    {X : C} (P : ProjectiveResolution X) (n : ℕ)
    (h : IsZero ((F.leftDerived n).obj X)) :
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact h.of_iso (P.isoLeftDerivedObj F n).symm

/-- If the left derived functors of a right exact functor `F` vanish at `X` in positive degrees,
then `F` sends a projective resolution of `X` to a quasi-isomorphism. -/
theorem quasiIso_map_projectiveResolution_of_isZero_leftDerived
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasProjectiveResolutions C] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] {X : C} (P : ProjectiveResolution X)
    (h : ∀ n : ℕ, 0 < n → IsZero ((F.leftDerived n).obj X)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) := by
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff]
    apply (ShortComplex.quasiIso_iff_of_zeros' _ (by simp) (F.map_zero _ _)
      (F.map_zero _ _)).2
    constructor
    · exact P.exact₀.map_of_epi_of_preservesCokernel F inferInstance inferInstance
    · change Epi (F.map (P.π.f 0))
      infer_instance
  | succ n =>
    apply (quasiIsoAt_iff_exactAt' _ _ ?_).2
    · exact exactAt_map_projectiveResolution_of_isZero_leftDerived F P (n + 1)
        (h (n + 1) (Nat.succ_pos n))
    · rw [HomologicalComplex.exactAt_iff]
      exact ShortComplex.exact_of_isZero_X₂ _
        (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)))

/-- If `Torₙ(X, Y) = 0` for `n > 0`, then the tensor product with `X` sends a projective resolution
of `Y` to a quasi-isomorphism. -/
theorem quasiIso_tensor_map_projectiveResolution_of_isZero_Tor
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasProjectiveResolutions C] (X Y : C)
    [PreservesFiniteColimits ((MonoidalCategory.tensoringLeft C).obj X)]
    (P : ProjectiveResolution Y)
    (h : ∀ n : ℕ, 0 < n → IsZero (((Tor C n).obj X).obj Y)) :
    QuasiIso ((((MonoidalCategory.tensoringLeft C).obj X).mapHomologicalComplex
      (ComplexShape.down ℕ)).map P.π) :=
  quasiIso_map_projectiveResolution_of_isZero_leftDerived _ P h

end RingTheory.TorIndependence
