/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/NoetherianCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RangeOfMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfFiniteTypeOverIntegers
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.DenseAffine
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.EtaleSquareCompactification
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.NoetherianInduction
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Permanence

/-!
# Compactifications over a base of finite type over `Spec ℤ`

## Main results

* `AlgebraicGeometry.Space.hasCompactification_of_isFiniteType_viewOverIntegers`: a separated
  morphism of finite type to a quasi-compact and quasi-separated algebraic space of finite type over
  `Spec ℤ` has a compactification

## References

* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
* [Stacks Project, Tag 0F4C](https://stacks.math.columbia.edu/tag/0F4C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- If `u : D ⟶ X` is a monomorphism and `D ⟶ X ⟶ Y` has a compactification, so has the morphism
from the image of `u` to `Y`. -/
private theorem HasCompactification.range_ι_comp {D X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {u : D ⟶ X} [Mono u] {f : X ⟶ Y} (h : HasCompactification B S hS (u ≫ f)) :
    HasCompactification B S hS ((Subfunctor.range u).ι ≫ f) := by
  have e : (asIso (Subfunctor.toRange u)).inv ≫ u = (Subfunctor.range u).ι :=
    (Iso.inv_comp_eq _).2 (Subfunctor.toRange_ι _).symm
  rw [← e, Category.assoc]
  exact HasCompactification.isIso_comp _ h

/-- Let `Y` be a quasi-compact and quasi-separated algebraic space of finite type over `Spec ℤ`, `X`
Noetherian and `f : X ⟶ Y` separated and of finite type.  Let `U` be an open subspace of `X`, not
all of `X`, with a compactification over `Y`.  Then a larger open subspace has one. -/
private theorem exists_lt_isOpenSubspace_hasCompactification
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hXN : IsNoetherian B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hYft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS Y)))
    {f : X ⟶ Y} (hsep : IsSeparated B S hS f) (hft : IsFiniteType B S hS f) {U : Subfunctor X}
    (hU : IsOpenSubspace B S hS U) (htop : U ≠ ⊤) (hUc : HasCompactification B S hS (U.ι ≫ f)) :
    ∃ W : Subfunctor X, IsOpenSubspace B S hS W ∧ U < W ∧ HasCompactification B S hS (W.ι ≫ f) := by
  obtain ⟨V, W, hW, hUW, f', hV, hét, -, hsq, -⟩ :=
    exists_affine_etale_isElementaryDistinguishedSquare B S hS X hX hXN U hU htop
  have hk : Subfunctor.homOfLe hUW.le ≫ W.ι = U.ι := Subfunctor.homOfLe_ι _
  have : Mono (Subfunctor.homOfLe hUW.le) := mono_of_mono_fac hk
  have hWi := isImmersion_of_isOpenImmersion B S hS hW.2
  have hpft : IsFiniteType B S hS (W.ι ≫ f) :=
    isFiniteType_comp' B S hS W.ι f hX hY ⟨isLocallyOfFiniteType_of_isImmersion B S hS W.ι hWi,
      isQuasiCompact_ι_of_isNoetherian B S hS hX hXN hW⟩ hft
  refine ⟨W, hW, hUW, hasCompactification_of_isElementaryDistinguishedSquare hW.1 hY hYqc hYqs
    hYft (isSeparated_comp B S hS _ _ (isSeparated_of_isImmersion B S hS hWi) hsep) hpft hsq ?_ ?_⟩
  · have hlft : IsLocallyOfFiniteType B S hS ((f' ≫ W.ι) ≫ f) :=
      isLocallyOfFiniteType_comp' B S hS _ f hX hY
        (isLocallyOfFiniteType_of_isEtale' B S hS _ hét) hft.1
    rw [Category.assoc] at hlft
    exact hasCompactification_yoneda_of_isLocallyOfFiniteType hY hYqc hYqs hYft V hV _ hlft
  · exact HasCompactification.range_ι_comp (by rwa [reassoc_of% hk])

/-- Let `Y` be a quasi-compact and quasi-separated algebraic space of finite type over `Spec ℤ`, and
`f : X ⟶ Y` a separated morphism of finite type.  Then `f` has a compactification. -/
theorem hasCompactification_of_isFiniteType_viewOverIntegers
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hYft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS Y)))
    (f : X ⟶ Y) (hsep : IsSeparated B S hS f) (hft : IsFiniteType B S hS f) :
    HasCompactification B S hS f := by
  have hXN : IsNoetherian B S hS X :=
    isNoetherian_of_isFiniteType_of_isQuasiSeparated hX hY f hft
      (isQuasiSeparated_of_isSeparated B S hS hsep)
      (isNoetherian_of_isFiniteType_viewOverIntegers B S hS _ hY hYqs hYft)
  obtain ⟨D, u, -, hu, -, hDc⟩ := exists_dense_affine_openImmersion_hasCompactification
    hX hXN hY hYqc hYqs hYft f hft.1
  have : Mono u := mono_of_isOpenImmersion B S hS u hu
  obtain ⟨U, hU, -, hUc, hmax⟩ :=
    exists_maximal_isOpenSubspace_hasCompactification hX hXN f (Subfunctor.range u)
      (isOpenSubspace_subfunctorRange B S hS
        (isAlgebraicSpace_yoneda B S hS D) hu) hDc.range_ι_comp
  by_cases htop : U = ⊤
  · subst htop
    have h := HasCompactification.isIso_comp (inv (⊤ : Subfunctor X).ι) hUc
    rwa [IsIso.inv_hom_id_assoc] at h
  obtain ⟨W, hW, hUW, hWc⟩ := exists_lt_isOpenSubspace_hasCompactification hX hXN hY hYqc hYqs
    hYft hsep hft hU htop hUc
  exact (hmax W hW hUW hWc).elim

end AlgebraicGeometry.Space
