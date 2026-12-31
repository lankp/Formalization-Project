/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeSquareComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeComparisonFactorization

/-!
# The base change map of derived adjunctions

Let `pf ⊣ qf` and `pf' ⊣ qf'` be adjunctions between categories `H_X, H_Y, H_{X'}, H_{Y'}`, and let
`Lf ⊣ Rf` and `Lf' ⊣ Rf'` be adjunctions between categories `D_X, D_Y, D_{X'}, D_{Y'}`, with
functors `Q : H ⥤ D` and comparisons `c : Q ⋙ L ⟶ p ⋙ Q` and `u : q ⋙ Q ⟶ Q ⋙ R`. The example is
that of homotopy categories and derived categories. If the counits and the composites around the
square of the categories `D` are induced by those of the categories `H`, then the derived base
change map at `Q K` is an isomorphism as soon as the underived one at `K` is.

## Main results

* `DCAG.CategoryTheory.BaseChange.isIso_map_of_isIso_twoSquare_eq`: this statement, for a square
  whose composites are the members of a family of functors at two equal indices

## References

* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

variable {DY : Type u₁} {DX : Type u₂} {DY' : Type u₃} {DX' : Type u₄}
  [Category.{v₁} DY] [Category.{v₂} DX] [Category.{v₃} DY'] [Category.{v₄} DX']
  {HY : Type u₅} {HX : Type u₆} {HY' : Type u₇} {HX' : Type u₈}
  [Category.{v₅} HY] [Category.{v₆} HX] [Category.{v₇} HY'] [Category.{v₈} HX']
  {QY : HY ⥤ DY} {QX : HX ⥤ DX} {QY' : HY' ⥤ DY'} {QX' : HX' ⥤ DX'}
  {pf : HY ⥤ HX} {qf : HX ⥤ HY} {pf' : HY' ⥤ HX'} {qf' : HX' ⥤ HY'}
  {pg : HY ⥤ HY'} {pg' : HX ⥤ HX'}
  (a : pf ⊣ qf) (a' : pf' ⊣ qf')
  {Lf : DY ⥤ DX} {Rf : DX ⥤ DY} {Lf' : DY' ⥤ DX'} {Rf' : DX' ⥤ DY'}
  {Lg : DY ⥤ DY'} {Lg' : DX ⥤ DX'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
  (cf : QY ⋙ Lf ⟶ pf ⋙ QX) (cf' : QY' ⋙ Lf' ⟶ pf' ⋙ QX')
  (cg : QY ⋙ Lg ⟶ pg ⋙ QY') (cg' : QX ⋙ Lg' ⟶ pg' ⋙ QX')
  (uf : qf ⋙ QY ⟶ QX ⋙ Rf) (uf' : qf' ⋙ QY' ⟶ QX' ⋙ Rf')

/-- Let the two composites around the squares be members of families of functors `Λ t` and `π t`,
with comparisons `cmp t`, at two equal indices. If the derived counits and composites are induced by
the underived ones, then the derived base change map is an isomorphism at `Q K` if the underived one
at `K` and the components of the units and comparisons are. -/
theorem isIso_map_of_isIso_twoSquare_eq {T : Sort*} (Λ : T → (DY ⥤ DX')) (π : T → (HY ⥤ HX'))
    (cmp : ∀ t, QY ⋙ Λ t ⟶ π t ⋙ QX') {t₁ t₂ : T} (h : t₁ = t₂)
    (eg₂ : Lg ⋙ Lf' ≅ Λ t₂) (ef₁ : Lf ⋙ Lg' ≅ Λ t₁)
    (eg₀ : pg ⋙ pf' ≅ π t₂) (ef₁₀ : pf ⋙ pg' ≅ π t₁)
    (hf : ∀ K : HX, Lf.map (uf.app K) ≫ adjf.counit.app (QX.obj K) =
      cf.app (qf.obj K) ≫ QX.map (a.counit.app K))
    (hf' : ∀ K : HX', Lf'.map (uf'.app K) ≫ adjf'.counit.app (QX'.obj K) =
      cf'.app (qf'.obj K) ≫ QX'.map (a'.counit.app K))
    (hg : ∀ M : HY, eg₂.hom.app (QY.obj M) ≫ (cmp t₂).app M =
      Lf'.map (cg.app M) ≫ cf'.app (pg.obj M) ≫ QX'.map (eg₀.hom.app M))
    (hg₁ : ∀ M : HY, ef₁.hom.app (QY.obj M) ≫ (cmp t₁).app M =
      Lg'.map (cf.app M) ≫ cg'.app (pf.obj M) ≫ QX'.map (ef₁₀.hom.app M))
    (K : HX) (h₁ : IsIso (uf.app K)) (h₂ : IsIso (cg'.app K)) (h₃ : IsIso (cg.app (qf.obj K)))
    (h₄ : IsIso (map a a' eg₀ (ef₁₀ ≪≫ eqToIso (congrArg π h)) K))
    (h₅ : IsIso (uf'.app (pg'.obj K))) :
    IsIso (map adjf adjf' eg₂ (ef₁ ≪≫ eqToIso (congrArg Λ h)) (QX.obj K)) := by
  subst h
  exact isIso_map_of_factorization_of_comparison a a' adjf adjf' eg₀
    (ef₁₀ ≪≫ eqToIso rfl) eg₂ (ef₁ ≪≫ eqToIso rfl) cg cg' cf cf' uf uf' K hf hf' (cmp t₁) hg
    fun M ↦ by simpa using hg₁ M

end DCAG.CategoryTheory.BaseChange
