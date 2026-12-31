/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InductionPrinciple/EnlargementInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement

/-!
# Induction by enlarging a quasi-compact open subspace

## Main results

* `AlgebraicGeometry.Space.qcqs_induction_on_enlargement`

## References

* [Stacks Project, Tag 09IT](https://stacks.math.columbia.edu/tag/09IT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

attribute [-instance] CategoryTheory.Limits.Types.instHasPushoutsType in
/-- Let `W ⊆ X` be an open subspace, `P` a property of the open subspaces of `X` that holds for the
quasi-compact `W₂` in each elementary distinguished square `(W ⊆ W₂, V ⟶ W₂)` with `V` affine, and
let `g : Y ⟶ X` be an open immersion from an affine algebraic space.  If the open subspace on the
union of `|W|` and the image of `g` is quasi-compact, then `P` holds for it. -/
private theorem of_range_eq_union_of_isAffineSpace {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : AlgebraicSpaces B S hS} {W : Subfunctor X.1}
    (hWopen : IsOpenSubspace B S hS W) {P : Subfunctor X.1 → Prop}
    (hstep : ∀ (W₂ : Subfunctor X.1) (hW₂ : IsOpenSubspace B S hS W₂),
      IsQuasiCompactSpace B S hS W₂.toFunctor → ∀ (hle : W ≤ W₂)
      {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : V ⟶ W₂.toFunctor), IsAffineSpace B S hS V →
        IsElementaryDistinguishedSquare B S hS hW₂.1 (Subfunctor.range (Subfunctor.homOfLe hle)) f →
        P W₂)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hYalg : IsAlgebraicSpace B S hS Y)
    (hY : IsAffineSpace B S hS Y) (g : Y ⟶ X.1) [Mono g] (hg : IsOpenImmersion B S hS g)
    (D : Subfunctor X.1) (hD : IsOpenSubspace B S hS D)
    (hDqc : IsQuasiCompactSpace B S hS D.toFunctor)
    (hrange : Set.range (pointsMap B S hS D.toFunctor D.ι) =
      Set.range (pointsMap B S hS W.toFunctor W.ι) ∪ Set.range (pointsMap B S hS Y g)) : P D := by
  obtain ⟨W', hW'open, hWW', f, hW'range, -, hsq⟩ :=
    open_union_square B S hS X.2 W (Subfunctor.range g) hWopen
      (isOpenSubspace_range_of_open B S hS g hYalg hg)
  have hW'D : W' = D := openSubspace_eq_of_pointsMap_range_eq B S hS X.2 W' D hW'open hD
    (by rw [hW'range, hrange, range_pointsMap_ι_subfunctorRange B S hS g])
  subst hW'D
  exact hstep W' hW'open hDqc hWW' f (IsAffineSpace.of_iso hY (asIso (Subfunctor.toRange g))) hsq

/-- Let `X` be a quasi-compact and quasi-separated algebraic space, `W ⊆ X` a quasi-compact open
subspace, and `P` a property of the quasi-compact open subspaces of `X`.  Suppose that `P` holds for
`W`, and passes from `W₁` to `W₂` for each elementary distinguished square `(W₁ ⊆ W₂, V ⟶ W₂)` with
`W₁`, `W₂` quasi-compact open subspaces containing `W` and `V` affine.  Then `P` holds for `X`. -/
@[stacks 09IT]
public theorem qcqs_induction_on_enlargement
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (W : Subfunctor X.1) (hWopen : IsOpenSubspace B S hS W)
    (hWqc : IsQuasiCompactSpace B S hS W.toFunctor)
    (P : Subfunctor X.1 → Prop) (hPW : P W)
    (hstep : ∀ (W₁ W₂ : Subfunctor X.1), IsOpenSubspace B S hS W₁ →
      ∀ (hW₂ : IsOpenSubspace B S hS W₂),
      IsQuasiCompactSpace B S hS W₁.toFunctor →
      IsQuasiCompactSpace B S hS W₂.toFunctor →
      ∀ hle : W₁ ≤ W₂, W ≤ W₁ →
      ∀ {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : V ⟶ W₂.toFunctor),
        IsAffineSpace B S hS V →
        IsElementaryDistinguishedSquare B S hS hW₂.1
          (Subfunctor.range (Subfunctor.homOfLe hle)) f →
        P W₁ → P W₂) :
    P (⊤ : Subfunctor X.1) := by
  refine qcqs_induction_on_self B S hS X hXqc hXqs
    (fun Y g ↦ IsOpenImmersion B S hS g → Mono g →
      ∀ D : Subfunctor X.1, IsOpenSubspace B S hS D →
        IsQuasiCompactSpace B S hS D.toFunctor → W ≤ D →
        Set.range (pointsMap B S hS D.toFunctor D.ι) =
          Set.range (pointsMap B S hS W.toFunctor W.ι) ∪
            Set.range (pointsMap B S hS Y g) → P D) ?_ ?_
    (isOpenImmersion_of_isIso B S hS (𝟙 X.1)) inferInstance ⊤
    (AlgebraicGeometry.Space.isOpenSubspace_top X.2)
    (IsQuasiCompactSpace.of_iso B S hS hXqc (asIso (⊤ : Subfunctor X.1).ι).symm)
    le_top ?_
  · rintro Vobj hVaff hgopen hgmono D hDopen hDqc - hDrange
    have := hgmono
    exact of_range_eq_union_of_isAffineSpace hWopen
      (fun W₂ hW₂ hW₂qc hle _ f hV hsq ↦ hstep W W₂ hWopen hW₂ hWqc hW₂qc hle le_rfl f hV hsq hPW)
      Vobj.1.left.property hVaff Vobj.1.hom.hom hgopen D hDopen hDqc hDrange
  · rintro Wobj Vobj U f - hsqf - - hUqc hVaff hQU - - hgopen hgmono D hDopen hDqc - hDrange
    have := hgmono
    have hYopen :=
      isOpenSubspace_range_of_open B S hS Wobj.1.hom.hom Wobj.1.left.property hgopen
    obtain ⟨A, V₄, f₄, hsq₄, hV₄aff, hApts⟩ :=
      exists_transported_square B S hS Wobj.1.left.property W hWopen _ hYopen _
        (asIso (Subfunctor.toRange Wobj.1.hom.hom)) (Subfunctor.toRange_ι _) U f hsqf hVaff
    exact enlargement_step B S hS X.2 W hWopen hWqc P hstep _ hYopen Wobj.1.hom.hom
      (range_pointsMap_ι_subfunctorRange B S hS _) U hsqf.isOpenSubspace hUqc
      (hQU (isOpenImmersion_comp B S hS U.ι _ hsqf.isOpenSubspace.2 hgopen) inferInstance)
      A f₄ hsq₄ hV₄aff hApts D hDopen hDqc hDrange
  · rw [pointsMap_id, Set.range_id, Set.union_univ]
    exact Set.range_eq_univ.mpr (pointsMap_surjective_of_iso B S hS
      (asIso (⊤ : Subfunctor X.1).ι))

end AlgebraicGeometry.Space
