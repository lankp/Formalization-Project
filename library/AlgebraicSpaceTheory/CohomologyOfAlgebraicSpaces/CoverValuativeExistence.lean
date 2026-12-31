/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverValuativeExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartFibreComplete
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartValuativeExtension
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChowProjProper
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverSeparated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverSiteLift
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementDistinct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ProperRefinedValuative
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication

/-!
# The valuative criterion for the covering scheme in Chow's lemma

## Main definitions

* `AlgebraicGeometry.Space.chowDenseIncl`: the inclusion of the complement `V` of the diagonals in
  the covering scheme `X'`.

## Main results

* `AlgebraicGeometry.Space.exists_dominatingExtension_lift_chowCover`: a valuative square for `X' ⟶
  X` whose generic point lies in `V` has a lift after an extension of the valuation ring.

## References

* [Stacks Project, Tag 089F](https://stacks.math.columbia.edu/tag/089F)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Valuation rings in the site -/

/-- The morphism `siteObjectSpecMap` is determined by its morphism of schemes. -/
private theorem eq_siteObjectSpecMap_of_map_toScheme_eq
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (hR : B.Contains (Spec (.of R))) (hK : B.Contains (Spec (.of K)))
    (base : Spec (.of R) ⟶ S)
    (σ : siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base) ⟶
      siteObject B S hS hR base)
    (hσ : (BigFppfOver.toScheme B S hS).map σ =
      Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    σ = siteObjectSpecMap (algebraMap R K) rfl :=
  BigFppfOver.map_toScheme_injective B S hS (hσ.trans rfl)

/-- Let `X` be separated over `S` and `R` a valuation ring with field of fractions `K`. Two
morphisms `Spec R ⟶ X` that agree on `Spec K` are equal. -/
theorem eq_of_comp_eq_of_isSeparated (X : AlgebraicSpaces B S hS)
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (hR : B.Contains (Spec (.of R))) (hK : B.Contains (Spec (.of K)))
    (base : Spec (.of R) ⟶ S)
    (σ : siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base) ⟶
      siteObject B S hS hR base)
    (hσ : (BigFppfOver.toScheme B S hS).map σ =
      Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (a b : yoneda.obj (siteObject B S hS hR base) ⟶ X.obj)
    (h : yoneda.map σ ≫ a = yoneda.map σ ≫ b) : a = b := by
  obtain rfl := eq_siteObjectSpecMap_of_map_toScheme_eq B S hS hR hK base σ hσ
  exact congrArg ValuativeSquare.Lift.map
    ((valuativeCriterion_uniqueness_of_isSeparated
        ((isTerminalYonedaTerminalObj B S hS).from X.obj) hXsep
      { R := R, K := K, ring_mem := hR, field_mem := hK, base := base
        generic := yoneda.map (siteObjectSpecMap (hA' := hK) (algebraMap R K) rfl) ≫ a
        special := (isTerminalYonedaTerminalObj B S hS).from _
        comm := (isTerminalYonedaTerminalObj B S hS).hom_ext _ _ }).allEq
      { map := a, generic_comm := rfl
        special_comm := (isTerminalYonedaTerminalObj B S hS).hom_ext _ _ }
      { map := b, generic_comm := h.symm
        special_comm := (isTerminalYonedaTerminalObj B S hS).hom_ext _ _ })

variable (X : AlgebraicSpaces B S hS) (Wch : BigFppfOver B S hS)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)

/-! ### The complement of the diagonals in the covering scheme -/

/-- The morphism `V ⟶ Z` to the scheme-theoretic image. -/
def denseToImage : V ⟶ chowImageObj B S hS X Wch c hc hsep Yo j n V e :=
  toSchemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)

/-- The morphism `V ⟶ Z` followed by `gᵢ` is the projection `V ⟶ W` followed by `j`. -/
theorem denseToImage_comp_chowProj (i : Fin (n + 1)) :
    (BigFppfOver.toScheme B S hS).map (denseToImage B S hS X Wch c hc hsep Yo j n V e) ≫
        chowProj B S hS X Wch c hc hsep Yo j n V e i =
      (BigFppfOver.toScheme B S hS).map
          (SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i) ≫
        (BigFppfOver.toScheme B S hS).map j :=
  toSchemeImageObj_comp_chowProj B S hS X Wch c hc hsep Yo j n V e i

variable (hj : _root_.AlgebraicGeometry.IsOpenImmersion
  ((BigFppfOver.toScheme B S hS).map j))

/-- The inclusion of `X'` in `Z`. -/
def chowCoverObjι :
    chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj ⟶
      chowImageObj B S hS X Wch c hc hsep Yo j n V e :=
  unionPreimageObjι B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
    (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj)

/-- The morphism of schemes underlying `chowCoverObjι` is the inclusion of the open subscheme. -/
theorem chowCoverObjι_toScheme :
    (BigFppfOver.toScheme B S hS).map (chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj) =
      (unionPreimageOpens B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
        (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj)).ι :=
  unionPreimageObjι_toScheme B S hS _ _ _

/-- The inclusion of `X'` in `Z` is a monomorphism. -/
theorem mono_chowCoverObjι :
    Mono (chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj) :=
  mono_openSubHom B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e) _

/-- The inclusion of `gᵢ⁻¹(W)` in `X'`. -/
def chowCoverIncl (i : Fin (n + 1)) :
    preimageObj B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
        (chowProj B S hS X Wch c hc hsep Yo j n V e)
        (chartOpensRange B S hS j hj) i ⟶
      chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj :=
  unionPreimageIncl B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
    (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) i

/-- The inclusion of `V` in `X'`, through `gᵢ⁻¹(W)`. -/
def chowDenseIncl (i : Fin (n + 1)) :
    V ⟶ chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj :=
  chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫
    chowCoverIncl B S hS X Wch c hc hsep Yo j n V e hj i

/-- The inclusion of `V` in `X'` is that of `V` in `gᵢ⁻¹(W)` followed by that of `gᵢ⁻¹(W)` in `X'`.
-/
theorem yoneda_map_chowDenseIncl (i : Fin (n + 1)) :
    yoneda.map (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i) =
      yoneda.map (chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i) ≫
        yoneda.map (chowCoverIncl B S hS X Wch c hc hsep Yo j n V e hj i) :=
  yoneda.map_comp _ _

/-- The inclusions of `V` in `X'` and of `X'` in `Z` compose to `V ⟶ Z`. -/
theorem chowDenseIncl_comp_chowCoverObjι (i : Fin (n + 1)) :
    chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i ≫
        chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj =
      denseToImage B S hS X Wch c hc hsep Yo j n V e := by
  change (chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫
      unionPreimageIncl B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
        (chowProj B S hS X Wch c hc hsep Yo j n V e)
        (chartOpensRange B S hS j hj) i) ≫
      unionPreimageObjι B S hS (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
        (chowProj B S hS X Wch c hc hsep Yo j n V e) (chartOpensRange B S hS j hj) =
    toSchemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)
  rw [Category.assoc, unionPreimageIncl_comp_unionPreimageObjι]
  exact chowDenseLift_comp_preimageObjι B S hS X Wch c hc hsep Yo j n V e hj i

/-! ### Extending points of the covering scheme -/

/-- Let `Y` be proper over `S` and let `Spec K' ⟶ V` have a projection to the factor `k` of `W` that
extends to `Spec R' ⟶ W`. Then `Spec K' ⟶ V ⟶ Z` extends to `Spec R' ⟶ Z`, over `Spec R' ⟶ W ⟶ Y`.
-/
private theorem exists_lift_comp_chowProj_eq
    (hYo : _root_.AlgebraicGeometry.IsProper (B.inclusion.map Yo.hom))
    (R' K' : Type u) [CommRing R'] [IsDomain R'] [ValuationRing R'] [Field K'] [Algebra R' K']
    [IsFractionRing R' K'] (hR : B.Contains (Spec (.of R')))
    (hK : B.Contains (Spec (.of K'))) (base : Spec (.of R') ⟶ S)
    (gg : siteObject B S hS hK
      (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ base) ⟶ V)
    (ll : siteObject B S hS hR base ⟶ Wch) (k : Fin (n + 1))
    (hk : siteObjectSpecMap (hA' := hK) (algebraMap R' K') rfl ≫ ll =
      gg ≫ SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e k) :
    ∃ z : Spec (.of R') ⟶ (BigFppfOver.toScheme B S hS).obj
        (chowImageObj B S hS X Wch c hc hsep Yo j n V e),
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ z =
          (BigFppfOver.toScheme B S hS).map gg ≫ (BigFppfOver.toScheme B S hS).map
            (denseToImage B S hS X Wch c hc hsep Yo j n V e) ∧
        z ≫ chowProj B S hS X Wch c hc hsep Yo j n V e k =
          (BigFppfOver.toScheme B S hS).map ll ≫ (BigFppfOver.toScheme B S hS).map j := by
  have hproper := isProper_chowProj B S hS X Wch c hc hsep Yo j n V e k hYo
  refine exists_valuativeLift_of_isProper
    (chowProj B S hS X Wch c hc hsep Yo j n V e k) R' K' _ _ ?_
  rw [Category.assoc, denseToImage_comp_chowProj, ← Category.assoc, ← Functor.map_comp, ← hk,
    Functor.map_comp, Category.assoc]
  rfl

/-- Let `Y` be proper over `S` and `R'` a valuation ring with field of fractions `K'`. Let `Spec K'
⟶ V` be a morphism whose projection to the factor `k` of `W` extends to `Spec R' ⟶ W`. Then `Spec K'
⟶ V ⟶ X'` extends to `Spec R' ⟶ X'`. -/
theorem exists_hom_chowCoverObj_of_valuativeLift
    (hYo : _root_.AlgebraicGeometry.IsProper (B.inclusion.map Yo.hom))
    (vV : V ⟶ chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj)
    (hvV : vV ≫ chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj =
      denseToImage B S hS X Wch c hc hsep Yo j n V e)
    (R' K' : Type u) [CommRing R'] [IsDomain R'] [ValuationRing R'] [Field K'] [Algebra R' K']
    [IsFractionRing R' K'] (hR : B.Contains (Spec (.of R')))
    (hK : B.Contains (Spec (.of K'))) (base : Spec (.of R') ⟶ S)
    (σ : siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ base) ⟶
      siteObject B S hS hR base)
    (hσ : (BigFppfOver.toScheme B S hS).map σ =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')))
    (gg : siteObject B S hS hK
      (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ base) ⟶ V)
    (ll : siteObject B S hS hR base ⟶ Wch) (k : Fin (n + 1))
    (hk : σ ≫ ll =
      gg ≫ SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e k) :
    ∃ ws : siteObject B S hS hR base ⟶
        chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj,
      σ ≫ ws = gg ≫ vV := by
  obtain rfl := eq_siteObjectSpecMap_of_map_toScheme_eq B S hS hR hK base σ hσ
  obtain ⟨z, hz1, hz2⟩ := exists_lift_comp_chowProj_eq B S hS X Wch c hc hsep Yo j n V e hYo R' K'
    hR hK base gg ll k hk
  have hz : z ≫ B.inclusion.map (chowImageObj B S hS X Wch c hc hsep Yo j n V e).hom =
      B.inclusion.map (siteObject B S hS hR base).hom := by
    rw [← chowProj_comp_hom B S hS X Wch c hc hsep Yo j n V e k, ← Category.assoc, hz2,
      Category.assoc, toScheme_map_comp_hom, toScheme_map_comp_hom]
  obtain ⟨ws, hws⟩ := exists_hom_chowCoverObj_of_comp_chowProj_eq B S hS X Wch c hc hsep Yo j n
    V e hj (siteObject B S hS hR base) z hz k ((BigFppfOver.toScheme B S hS).map ll) hz2
  have := mono_chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj
  have hws' : (BigFppfOver.toScheme B S hS).map
      (ws ≫ chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj) = z :=
    ((BigFppfOver.toScheme B S hS).map_comp ws _).trans
      ((congrArg (fun t ↦ (BigFppfOver.toScheme B S hS).map ws ≫ t)
        (chowCoverObjι_toScheme B S hS X Wch c hc hsep Yo j n V e hj)).trans hws)
  refine ⟨ws, (cancel_mono (chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj)).1 ?_⟩
  rw [Category.assoc, Category.assoc, hvV]
  refine BigFppfOver.map_toScheme_injective B S hS ?_
  calc (BigFppfOver.toScheme B S hS).map (siteObjectSpecMap (hA' := hK) (algebraMap R' K') rfl ≫
          ws ≫ chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj)
      = Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ z :=
        ((BigFppfOver.toScheme B S hS).map_comp _ _).trans
          (congrArg ((BigFppfOver.toScheme B S hS).map _ ≫ ·) hws')
    _ = (BigFppfOver.toScheme B S hS).map
          (gg ≫ denseToImage B S hS X Wch c hc hsep Yo j n V e) :=
        hz1.trans ((BigFppfOver.toScheme B S hS).map_comp _ _).symm

/-! ### The valuative criterion -/

/-- Let `X` be separated over `S`. An extension `Spec R ⟶ X'` of the generic point of a valuative
square for `X' ⟶ X` is a lift of the square. -/
private theorem nonempty_lift_of_generic_eq (X : AlgebraicSpaces B S hS)
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    {X' : BigFppfOver B S hS} {ψ : yoneda.obj X' ⟶ X.obj} (q : ValuativeSquare ψ)
    (ws : siteObject B S hS q.ring_mem q.base ⟶ X')
    (h : yoneda.map (q.fracHom) ≫ yoneda.map ws =
      q.generic) :
    Nonempty q.Lift := by
  refine ⟨{ map := yoneda.map ws, generic_comm := h, special_comm := ?_ }⟩
  refine eq_of_comp_eq_of_isSeparated B S hS X hXsep q.R q.K q.ring_mem q.field_mem q.base
    (q.fracHom) rfl _ _ ?_
  rw [← Category.assoc, h, q.comm']

/-- Let `X` be separated over `S`, `c : W ⟶ X` a flat surjective chart, `ψ : X' ⟶ X`, and `V ⟶ X'` a
morphism with `n + 1` projections `pr k : V ⟶ W` over `X`, distinct on points, that exhaust the
lifts of the field-valued points of `X`. If a morphism `Spec K' ⟶ V ⟶ X'` extends to `Spec R'` as
soon as one of its projections to `W` does, then every valuative square for `ψ` whose generic point
lies in `V` has a lift after an extension. -/
private theorem exists_dominatingExtension_lift_of_lift_generic (X : AlgebraicSpaces B S hS)
    (Wch : BigFppfOver B S hS) (c : yoneda.obj Wch ⟶ X.obj)
    (hcf : IsFlat B S hS c) (hcs : IsSurjective B S hS c)
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    (V X' : BigFppfOver B S hS) (vV : V ⟶ X') (ψ : yoneda.obj X' ⟶ X.obj)
    (n : ℕ) (pr : Fin (n + 1) → (V ⟶ Wch)) (i₀ : Fin (n + 1))
    (hψ : yoneda.map vV ≫ ψ = yoneda.map (pr i₀) ≫ c)
    (hpr : ∀ k k', yoneda.map (pr k) ≫ c = yoneda.map (pr k') ≫ c)
    (hprne : ∀ (T : BigFppfOver B S hS) (gf : T ⟶ V) (_ : points B S hS (yoneda.obj T))
      (a b : Fin (n + 1)), a ≠ b → gf ≫ pr a ≠ gf ≫ pr b)
    (hmatch : ∀ (K' : Type u) (_ : Field K') (T' : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (CommRingCat.of K'))
      (ξ : yoneda.obj T' ⟶ X.obj) (w : Fin (n + 1) → (T' ⟶ Wch)),
      (∀ k, yoneda.map (w k) ≫ c = ξ) → Function.Injective w →
        ∀ v : T' ⟶ Wch, yoneda.map v ≫ c = ξ → ∃ k, v = w k)
    (hlift : ∀ (R' K' : Type u) [CommRing R'] [IsDomain R'] [ValuationRing R'] [Field K']
      [Algebra R' K'] [IsFractionRing R' K'] (hR : B.Contains (Spec (.of R')))
      (hK : B.Contains (Spec (.of K'))) (base : Spec (.of R') ⟶ S)
      (σ : siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ base) ⟶
        siteObject B S hS hR base),
      (BigFppfOver.toScheme B S hS).map σ =
          Spec.map (CommRingCat.ofHom (algebraMap R' K')) →
      ∀ (gg : siteObject B S hS hK
          (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ base) ⟶ V)
        (ll : siteObject B S hS hR base ⟶ Wch) (k : Fin (n + 1)),
        σ ≫ ll = gg ≫ pr k →
          ∃ ws : siteObject B S hS hR base ⟶ X', σ ≫ ws = gg ≫ vV)
    (q : ValuativeSquare ψ)
    (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ yoneda.obj V)
    (hg : g ≫ yoneda.map vV = q.generic) :
    ∃ dx : q.DominatingExtension, Nonempty dx.square.Lift := by
  obtain ⟨dx, l, hl⟩ := exists_dominatingExtension_lift_of_isFlat_of_isSurjective B S hS X.2 q
    Wch c hcf hcs
  obtain ⟨gg, hgg⟩ : ∃ gg : siteObject B S hS dx.square.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap dx.square.R dx.square.K)) ≫
        dx.square.base) ⟶ V, yoneda.map gg = yoneda.map dx.genericOver ≫ g :=
    ⟨yoneda.preimage _, yoneda.map_preimage _⟩
  obtain ⟨ll, rfl⟩ : ∃ ll : siteObject B S hS dx.square.ring_mem dx.square.base ⟶ Wch,
      yoneda.map ll = l := ⟨yoneda.preimage _, yoneda.map_preimage _⟩
  have hgen : yoneda.map gg ≫ yoneda.map vV = dx.square.generic := by
    rw [hgg, Category.assoc, hg, dx.generic_comm]
  have hv : yoneda.map (dx.square.fracHom ≫ ll) ≫ c = yoneda.map (gg ≫ pr i₀) ≫ c := by
    rw [Functor.map_comp, Category.assoc, hl, ← dx.square.comm', ← hgen,
      Category.assoc, hψ, Functor.map_comp, Category.assoc]
  obtain ⟨k, hk⟩ := hmatch dx.square.K inferInstance _ (Iso.refl _) _ (fun k ↦ gg ≫ pr k)
    (fun k ↦ by rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hpr k i₀])
    (fun a b hab ↦ by_contra fun hne ↦
      hprne _ gg (fieldSpecPoint B S hS dx.square.field_mem _) a b hne hab) _ hv
  obtain ⟨ws, hws⟩ := hlift dx.square.R dx.square.K dx.square.ring_mem dx.square.field_mem
    dx.square.base _ rfl gg ll k hk
  exact ⟨dx, nonempty_lift_of_generic_eq B S hS X hXsep dx.square ws
    (by rw [← Functor.map_comp, hws, Functor.map_comp, hgen])⟩

/-- The morphism `X' ⟶ X` restricts on `V` to the projection `V ⟶ W` followed by the chart. -/
theorem yoneda_map_chowDenseIncl_comp (X : AlgebraicSpaces B S hS)
    (Wch : BigFppfOver B S hS) (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ)
    (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)
    (hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j))
    (ρ : ∀ i : Fin (n + 1), preimageObj B S hS
      (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e)
      (chartOpensRange B S hS j hj) i ⟶ Wch)
    (hρ : ∀ i, chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫ ρ i =
      SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i)
    (ψ : yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj) ⟶ X.obj)
    (hψ : ∀ i, yoneda.map (chowCoverIncl B S hS X Wch c hc hsep Yo j n V e hj i) ≫ ψ =
      yoneda.map (ρ i) ≫ c)
    (i : Fin (n + 1)) :
    yoneda.map (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i) ≫ ψ =
      yoneda.map (SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i)
        ≫ c := by
  rw [yoneda_map_chowDenseIncl, Category.assoc, hψ i, ← Category.assoc,
    ← Functor.map_comp, hρ i]

/-- Let `X` be separated over `S`, `W ⟶ X` surjective, `Y` proper over `S`, and let `n + 1` distinct
lifts of a field-valued point of `X` to `W` be all its lifts. Every valuative square for `X' ⟶ X`
whose generic point lies in `V` has a lift after an extension of the valuation ring. -/
theorem exists_dominatingExtension_lift_chowCover (X : AlgebraicSpaces B S hS)
    (Wch : BigFppfOver B S hS) (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (hcs : IsSurjective B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)
    (hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j))
    (hYo : _root_.AlgebraicGeometry.IsProper (B.inclusion.map Yo.hom))
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    (hmatch : ∀ (K' : Type u) (_ : Field K') (T' : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (CommRingCat.of K'))
      (ξ : yoneda.obj T' ⟶ X.obj) (w : Fin (n + 1) → (T' ⟶ Wch)),
      (∀ k, yoneda.map (w k) ≫ c = ξ) → Function.Injective w →
        ∀ v : T' ⟶ Wch, yoneda.map v ≫ c = ξ → ∃ k, v = w k)
    (ρ : ∀ i : Fin (n + 1), preimageObj B S hS
      (chowImageObj B S hS X Wch c hc hsep Yo j n V e)
      (chowProj B S hS X Wch c hc hsep Yo j n V e)
      (chartOpensRange B S hS j hj) i ⟶ Wch)
    (hρ : ∀ i, chowDenseLift B S hS X Wch c hc hsep Yo j n V e hj i ≫ ρ i =
      SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e i)
    (ψ : yoneda.obj (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj) ⟶ X.obj)
    (hψ : ∀ i, yoneda.map (chowCoverIncl B S hS X Wch c hc hsep Yo j n V e hj i) ≫ ψ =
      yoneda.map (ρ i) ≫ c)
    (i₀ : Fin (n + 1))
    (q : ValuativeSquare ψ)
    (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ yoneda.obj V)
    (hg : g ≫ yoneda.map (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i₀) =
      q.generic) :
    ∃ dx : q.DominatingExtension, Nonempty dx.square.Lift := by
  have hdense := yoneda_map_chowDenseIncl_comp B S hS X Wch c hc hsep Yo j n V e hj ρ hρ ψ hψ
  refine exists_dominatingExtension_lift_of_lift_generic B S hS X Wch c
    (isFlat_of_isEtale B S hS hc) hcs hXsep V
    (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj)
    (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i₀) ψ n
    (SpacesEtale.diagonalComplementProj B S hS X Wch c hc hsep (n + 1) V e) i₀
    (hdense i₀)
    (fun k k' ↦ SpacesEtale.yoneda_map_diagonalComplementProj_comp_chart_eq B S hS X Wch c hc
      hsep (n + 1) V e k k')
    (fun T gf t a b hab heq ↦ ?_) hmatch (fun R' K' _ _ _ _ _ _ hR hK base σ hσ gg ll k hk ↦ ?_)
    q g hg
  · exact SpacesEtale.comp_yoneda_map_diagonalComplementProj_ne B S hS X Wch c hc hsep (n + 1)
      V e (yoneda.map gf) t hab
      (by rw [← Functor.map_comp, ← Functor.map_comp, heq])
  · refine exists_hom_chowCoverObj_of_valuativeLift B S hS X Wch c hc hsep Yo j n V e hj hYo
      (chowDenseIncl B S hS X Wch c hc hsep Yo j n V e hj i₀) ?_ R' K' hR hK base σ hσ gg ll
      k hk
    exact chowDenseIncl_comp_chowCoverObjι B S hS X Wch c hc hsep Yo j n V e hj i₀

end AlgebraicGeometry.Space

end
