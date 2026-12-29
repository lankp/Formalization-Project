/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Norm/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import Preliminaries.CommutativeAlgebra.Norm.Projective
public import SchemeTheory.Divisors.Meromorphic.AffineSections
import SchemeTheory.Varieties.ComponentDegrees.Rank
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Preliminaries.SheavesOfModules.LocallyFree
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankSections

/-!
# The norm of a finite locally free morphism

A *norm* for a morphism `f : X ⟶ Y` of schemes is a map `f_* 𝒪_X ⟶ 𝒪_Y` which is
multiplicative on sections, compatible with restriction, and sends a section vanishing at a
point of `X` to one vanishing at its image. It has *degree `d`* when the norm of a function
pulled back from `Y` is its `d`-th power.

A finite locally free morphism has a canonical such norm: on an affine open `U ⊆ Y` the algebra
`Γ(X, f⁻¹U)` is finite projective over `Γ(Y, U)`, and the norm is the determinant of
multiplication, `Algebra.projectiveNorm`. This needs no constant or positive rank; at constant
rank `d` it is a norm of degree `d`, which is Tag 0BD2.

## Main definitions

* `DCAG.Norm.MorphismNormMap` is a multiplicative sheaf map preserving pointwise
  vanishing.
* `DCAG.Norm.MorphismNorm` is a norm of a specified degree for a morphism of schemes.
* `DCAG.Norm.HasNormOfDegree` asserts the existence of such a norm.
* `DCAG.Norm.IsDeterminantNorm` characterizes a norm by the local determinant formula.
* `DCAG.Divisors.DeterminantNorm` bundles the determinant formula and the constant-rank power
  law.
* `DCAG.Divisors.finiteLocallyFreeNorm` is the canonical norm of a finite locally free
  morphism.

## Main results

* `DCAG.Divisors.finiteLocallyFreeNorm_app_affine_eq_projectiveNorm` identifies the canonical
  norm with `Algebra.projectiveNorm` on an affine open of the target.

## Implementation notes

The determinant construction works without a constant positive rank, as is also needed for
Tag 0BW8; its positive constant-rank specialization has the norm properties of Tag 0BD2.

On an affine open `U ⊆ Y` with `f⁻¹U` affine, `Γ(X, f⁻¹U)` is finite projective — not in
general free — over `Γ(Y, U)`, so the norm is `Algebra.projectiveNorm`, the scalar determinant
on the exterior determinant line, rather than `Algebra.norm`. The affine-open values are glued
to a map of sheaves of commutative monoids by `TopCat.Sheaf.restrictHomEquivHom` over the basis
of affine opens, which is why naturality is first proved between affine opens only.

Base-change compatibility is stated on sections pulled back around an arbitrary cartesian
square; the comparison uses `AlgebraicGeometry.Scheme.Hom.appLE` because the two inverse-image
opens are propositionally, rather than definitionally, equal. On affine opens the comparison is
Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen`, which identifies
`Γ(X', f'⁻¹V)` with `Γ(Y', V) ⊗_{Γ(Y, U)} Γ(X, f⁻¹U)`.

The two base-change statements here assume that the base-changed morphism is itself finite
locally free. That hypothesis is the base-change stability of
`DCAG.Morphisms.IsFiniteLocallyFree`, which is the instance
`DCAG.Morphisms.isFiniteLocallyFree_isStableUnderBaseChange` in
`SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange`; the full base-change
clause of Tag 0BD2 is `DCAG.Divisors.finiteLocallyFreeNorm_baseChange` in
`StacksFrontier.AlgebraicGeometry.NormBaseChange.Basic`.

## References

* [Stacks Project, Tag 0BD1](https://stacks.math.columbia.edu/tag/0BD1)
* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct TopologicalSpace
open scoped TensorProduct

universe u

namespace DCAG.Divisors

open DCAG.Norm

private alias opens_map_final := DCAG.Topology.final_opensMap

/-- Over an open `U` of the target, the pullback of sheaves of modules along `f` is computed by
a colimit-preserving functor on the over-sites that matches the global pullback, and that sends
the unit module to the unit module.

This is the local ingredient of `local_generators_pullback`: it is what lets a set of local
generators of `M` over `U` be carried to one of the pullback of `M` over `f⁻¹U`. -/
private lemma exists_overPullbackFunctor {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (M : SheafOfModules.{u} S) (U : Opens Y) :
    ∃ (G : SheafOfModules.{u} (S.over U) ⥤
        SheafOfModules.{u} (R.over ((Opens.map f).obj U)))
      (_ : PreservesColimitsOfSize.{u, u} G),
      Nonempty (SheafOfModules.unit (R.over ((Opens.map f).obj U)) ≅
        G.obj (SheafOfModules.unit (S.over U))) ∧
      Nonempty (G.obj (M.over U) ≅
        ((SheafOfModules.pullback φ).obj M).over ((Opens.map f).obj U)) := by
  let F := Opens.map f
  let ψ : S.obj ⟶ (Opens.map f).op ⋙ R.obj := φ.hom
  let : F.Final := opens_map_final f
  let : PreservesFiniteLimits F := preservesFiniteLimits_of_flat F
  let : F.PreservesOneHypercovers.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_opens_map f)
  let φU : S.over U ⟶
      ((Over.post F).sheafPushforwardContinuous RingCat
        ((Opens.grothendieckTopology Y).over U)
        ((Opens.grothendieckTopology X).over (F.obj U))).obj (R.over (F.obj U)) :=
    ((Over.forget U).sheafPushforwardContinuous RingCat _ _).map φ
  let : (Over.post F : Over U ⥤ Over (F.obj U)).Final :=
    DCAG.AlgebraicGeometry.ComponentDegrees.opensOverPost_final f U
  have hprod : ∀ V : Opens ↑Y, IsIso (prodComparison F U V) := fun V ↦ inferInstance
  let e : Over.star U ⋙ Over.post F ≅ F ⋙ Over.star (F.obj U) :=
    NatIso.ofComponents (fun V ↦ Over.isoMk (@asIso _ _ _ _ _ (hprod V)))
  let : (Over.star U ⋙ Over.post F).IsContinuous (Opens.grothendieckTopology Y)
      ((Opens.grothendieckTopology X).over (F.obj U)) :=
    Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology Y).over U) _
  let : (F ⋙ Over.star (F.obj U)).IsContinuous (Opens.grothendieckTopology Y)
      ((Opens.grothendieckTopology X).over (F.obj U)) :=
    Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology X) _
  let eR :
      SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) (F.obj U)) ⋙
        SheafOfModules.pushforward φ ≅
      SheafOfModules.pushforward φU ⋙
        SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := S) U) :=
    SheafOfModules.pushforwardComp _ _ ≪≫
      SheafOfModules.pushforwardCongr₂ _ e (by
        ext : 2
        funext V
        change ψ.app V ≫ R.obj.map prod.snd.op ≫
            R.obj.map (prodComparison F U V.unop).op =
              S.obj.map prod.snd.op ≫ ψ.app _
        rw [← R.obj.map_comp, ← op_comp, prodComparison_snd]
        exact (ψ.naturality prod.snd.op).symm) ≪≫
      (SheafOfModules.pushforwardComp _ _).symm
  let eL := ((conjugateIsoEquiv
    ((SheafOfModules.pullbackPushforwardAdjunction φ).comp
      (SheafOfModules.overPushforwardOverAdj (R := R) (F.obj U)))
    ((SheafOfModules.overPushforwardOverAdj (R := S) U).comp
      (SheafOfModules.pullbackPushforwardAdjunction φU))).symm eR)
  refine ⟨SheafOfModules.pullback φU, inferInstance, ⟨?_, ⟨eL.app M⟩⟩⟩
  exact ⟨(asIso (SheafOfModules.pullbackObjUnitToUnit φU)).symm⟩

/-- Transporting generating sections along a colimit-preserving functor and then along an
isomorphism keeps the presentation an isomorphism. -/
private lemma isIso_map_ofEpi_π
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
    {M : SheafOfModules.{u} R} (σ : M.GeneratingSections) [IsIso σ.π]
    (G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [PreservesColimitsOfSize.{u, u} G]
    (η : SheafOfModules.unit S ≅ G.obj (SheafOfModules.unit R))
    {N : SheafOfModules.{u} S} (ε : G.obj M ≅ N) :
    IsIso ((σ.map G η).ofEpi ε.hom).π := by
  have hx : IsIso (σ.map G η).π := inferInstance
  have hy : IsIso ((σ.map G η).π ≫ ε.hom) := @IsIso.comp_isIso _ _ _ _ _ _ _ hx inferInstance
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact hy

/-- Local generators of `M` pull back to local generators of the pullback of `M`, with the same
index type and the same local index types, over the preimages of the same opens. -/
theorem local_generators_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (M : SheafOfModules.{u} S) (q : SheafOfModules.LocalGeneratorsData.{u} M)
    (hq : q.IsLocallyFreeData) :
    ∃ q' : SheafOfModules.LocalGeneratorsData.{u, u, u, u}
        ((SheafOfModules.pullback φ).obj M),
      q'.IsLocallyFreeData.{u, u, u, u} ∧ ∃ e : q'.I ≃ q.I,
        (∀ i, q'.X i = (Opens.map f).obj (q.X (e i))) ∧
        (∀ i, (q'.generators i).I = (q.generators (e i)).I) := by
  choose G hG eUnit eM using fun i ↦ exists_overPullbackFunctor f φ M (q.X i)
  let q' : ((SheafOfModules.pullback φ).obj M).LocalGeneratorsData := {
    I := q.I
    X i := (Opens.map f).obj (q.X i)
    coversTop := (Opens.coversTop_iff _ _).2
      (((Opens.coversTop_iff _ _).1 q.coversTop).comap f.hom)
    generators i := ((q.generators i).map (G i) (eUnit i).some).ofEpi (eM i).some.hom }
  refine ⟨q', ?_, ⟨Equiv.refl _, ?_, ?_⟩⟩
  · constructor
    intro i
    have h0 : IsIso (q.generators i).π := hq.isIso i
    have h1 : PreservesColimitsOfSize.{u, u} (G i) := hG i
    exact isIso_map_ofEpi_π (q.generators i) (G i) (eUnit i).some (eM i).some
  · intro i
    rfl
  · intro i
    rfl

attribute [-instance] CategoryTheory.catToReflQuiver in
/-- A determinant norm, with the power law whenever the morphism has constant rank.
The underlying map does not require a constant or positive rank. -/
structure DeterminantNorm {X Y : Scheme.{u}} (f : X ⟶ Y)
    extends MorphismNormMap f where
  /-- On affine opens where the algebra is finite free, the norm is its determinant norm. -/
  isDeterminantNorm : IsDeterminantNorm toMorphismNormMap
  /-- At constant rank `d`, the norm of a pulled-back function is its `d`-th power. -/
  app_pullback (d : ℕ) [Morphisms.IsFiniteLocallyFreeOfRank f d]
    (U : Y.Opens) (g : Γ(Y, U)) : app U (f.app U g) = g ^ d

/-- The canonical determinant norm of Tag 0BD2 exists, and on an affine open of the target it
is `Algebra.projectiveNorm`, the determinant of multiplication. -/
private lemma exists_determinantNorm
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Morphisms.IsFiniteLocallyFree f] :
    ∃ N : DeterminantNorm f, ∀ (U : Y.affineOpens),
      letI := (f.app U.1).hom.toAlgebra
      ∀ (_ : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
        (_ : Module.Projective Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
        (s : Γ(X, f ⁻¹ᵁ U.1)),
        N.app U.1 s = Algebra.projectiveNorm Γ(Y, U.1) s := by
  refine ⟨{
    app := normApp f
    naturality := normApp_naturality f
    app_eq_zero_at_image := normApp_eq_zero_at_image f
    isDeterminantNorm := ?_
    app_pullback := normApp_pullback f }, ?_⟩
  · intro U hU _ _ _ s
    rw [normApp_affine f ⟨U, hU⟩]
    exact affineLocalNorm_eq_norm_of_free f ⟨U, hU⟩ inferInstance inferInstance s
  · intro U _ _ s
    exact normApp_affine f U s

attribute [-instance] CategoryTheory.catToReflQuiver in
/-- **Stacks Project, Tag 0BD2.** The canonical determinant norm constructed in the proof,
for an arbitrary finite locally free morphism, including varying and zero rank.

Its defining property is `finiteLocallyFreeNorm_app_affine_eq_projectiveNorm`: on an affine
open of the target it is the determinant of multiplication. Taken with the two fields of
`DeterminantNorm` — the determinant formula on affine opens where the algebra is free, and the
power law at constant rank — this pins the norm down. -/
@[stacks 0BD2 "the canonical norm", ega "II 6.5.1" "special case", sga "3 V 4.1.1" "more general"]
noncomputable def finiteLocallyFreeNorm {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Morphisms.IsFiniteLocallyFree f] : DeterminantNorm f :=
  Classical.choose (show ∃ N : DeterminantNorm f, ∀ (U : Y.affineOpens),
    let := (f.app U.1).hom.toAlgebra
    ∀ (_ : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
      (_ : Module.Projective Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
      (s : Γ(X, f ⁻¹ᵁ U.1)),
      N.app U.1 s = Algebra.projectiveNorm Γ(Y, U.1) s from by
        exact exists_determinantNorm f)

end DCAG.Divisors

end
