/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.FlatBaseChange
import FourierMukai.Duality.Rho

/-!
# GL26 Lemma 2.23, first part: flat base change for `f^!`, over algebraic spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.23** (`lem:neeman188`), first part: for a cartesian
square `Y' = Y ×_X X'` with `v : X' ⟶ X` and `u : Y' ⟶ Y` flat, the base change morphism
`Lu^* f^! ⟶ f'^! Lv^*` is an isomorphism on `D^+_qc(X)` (case (2)) or when `f'` has finite
tor-dimension (case (1)).

For a compactification `c : f = p ∘ j` (`j : Y ⟶ P`), its base change
`c' : f' = p' ∘ j'` with `P' = P ×_X X'` (`compactificationBaseChange`) computes `f'^!`, and
the base change morphism (`shriekBaseChange`) is

`Lu^*Lj^*p^× ≅ L(j ∘ u)^*p^× = L(ū ∘ j')^*p^× ≅ Lj'^*Lū^*p^× ⟶ Lj'^*p'^×Lv^*`,

`Lj'^*` of the base change map of the cartesian square `(ū, p', p, v)` (Stacks 0E5D).

* `isIso_shriekBaseChange_app_of_isEtale`: **case (2) for `v` étale and quasi-affine** (the case
  GL26 uses,
  `lem:upper_shriek_coherent_cohomology`), from `isIso_upperTimesBaseChange_app_of_isEtale`;
* `isIso_shriekBaseChange_app_of_isOpenImmersion`: case (2) for `v` a quasi-compact open immersion.

  Case (2) for any flat `v` is `isIso_shriekBaseChange_app_of_isFlat`
(`FourierMukai/Duality/FlatBoundedBaseChange.lean`); case (1) is
`isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`
(`FourierMukai/Duality/TorLocus/ShriekFiniteTorDimension.lean`).

## Main results

* `compactificationBaseChangeJ`: The open immersion `j' : Y' ⟶ P ×_X X'` induced by `j ∘ u` and
  `f'`.
* `isPullback_compactificationBaseChangeJ`: The square `(j', u, ū, j)` is cartesian:
  `Y' = Y ×_P (P ×_X X')`.
* `compactificationBaseChange`: The base change of a compactification.
* `shriekBaseChange`: The base change morphism `Lu^* f^! ⟶ f'^! Lv^*` (GL26 `lem:neeman188`, first
  part).
* `isIso_shriekBaseChange_app`: `Lu^* f^! ⟶ f'^! Lv^*` is invertible at `E` once the base change map
  of `(ū, p', p, v)` is.
* `isIso_shriekBaseChange_app_of_isEtale`: GL26 Lemma 2.23, first part, case (2), along an étale
  quasi-affine morphism (`lem:neeman188`).
* `isIso_shriekBaseChange_app_of_isOpenImmersion`: GL26 Lemma 2.23, first part, case (2), along an
  open immersion (`lem:neeman188`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {Y X X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {v : X' ⟶ X} {u : Y' ⟶ Y}
  {f' : Y' ⟶ X'} (sq : IsPullback u f' f v) (c : Compactification f)

/-- The square `(j', u, ū, j)` is cartesian: `Y' = Y ×_P (P ×_X X')`. -/
theorem isPullback_compactificationBaseChangeJ :
    IsPullback (compactificationBaseChangeJ sq c) u (pullback.fst c.p v) c.j :=
  IsPullback.of_right (h₁₂ := pullback.snd c.p v) (h₂₂ := c.p) (v₁₃ := v)
    (by rw [pullback.lift_snd, c.fac]; exact sq.flip) (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback c.p v).flip

variable (hXN : IsNoetherian B S hS hZ X.1) (hX'N : IsNoetherian B S hS hZ X'.1)
  (hvf : IsFlat B S hS v.hom)

include hXN hX'N in
/-- `Lu^* f^! ⟶ f'^! Lv^*` is invertible at `E` once the base change map of `(ū, p', p, v)` is. -/
theorem isIso_shriekBaseChange_app (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (h : IsIso ((upperTimesBaseChange (IsPullback.of_hasPullback c.p v)
      (pQcqs hZ c hXN.1 hXN.2.1) hX'N.1 hX'N.2.1 hvf).app E)) :
    IsIso ((shriekBaseChange sq c hXN hX'N hvf).app E) := by
  simp only [shriekBaseChange]
  refine IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E) ?_
  exact @Functor.map_isIso _ _ _ _ _ _ (pullQc (compactificationBaseChangeJ sq c)) _ h

/-- **GL26 Lemma 2.23, first part, case (2), along an étale quasi-affine morphism**
(`lem:neeman188`): for `f : Y ⟶ X` with a compactification `c`, `v : X' ⟶ X` étale and
quasi-affine and `X`, `X'` Noetherian, `Lu^* f^! E ≅ f'^! Lv^* E` (`shriekBaseChange`) for every
`E ∈ D^+_qc(X)`. -/
@[paper GL26 "lem:neeman188" "first part (2), v étale quasi-affine"]
theorem isIso_shriekBaseChange_app_of_isEtale (hv : IsEtale B S hS v.hom)
    (hvqa : AlgebraicSpace.IsQuasiAffineHom v) (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hE : DplusQc X E.obj) : IsIso ((shriekBaseChange sq c hXN hX'N hvf).app E) :=
  isIso_shriekBaseChange_app sq c hXN hX'N hvf E
    (isIso_upperTimesBaseChange_app_of_isEtale hZ (IsPullback.of_hasPullback c.p v) _ c.isProper_p
      (isNoetherian_of_isProper' hZ c.p hXN c.isProper_p) hXN hX'N hv hvqa hvf E hE)

/-- **GL26 Lemma 2.23, first part, case (2), along an open immersion** (`lem:neeman188`):
for `v : X' ⟶ X` a quasi-compact open immersion, `Lu^* f^! E ≅ f'^! Lv^* E` for
`E ∈ D^+_qc(X)`. -/
@[paper GL26 "lem:neeman188" "first part (2), v a quasi-compact open immersion"]
theorem isIso_shriekBaseChange_app_of_isOpenImmersion (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hE : DplusQc X E.obj) : IsIso ((shriekBaseChange sq c hXN hX'N hvf).app E) :=
  isIso_shriekBaseChange_app sq c hXN hX'N hvf E
    (isIso_upperTimesBaseChange_app_of_isOpenImmersion hZ (IsPullback.of_hasPullback c.p v) _
      c.isProper_p (isNoetherian_of_isProper' hZ c.p hXN c.isProper_p) hXN hv hvqc hX'N.1
      hX'N.2.1 hvf E hE)

end FourierMukai.Duality

#print axioms FourierMukai.Duality.shriekBaseChange
#print axioms FourierMukai.Duality.isIso_shriekBaseChange_app_of_isEtale
#print axioms FourierMukai.Duality.isIso_shriekBaseChange_app_of_isOpenImmersion
