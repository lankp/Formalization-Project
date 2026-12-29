/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowFiniteType/ModuleSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.OneAffineOpenStep
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.MorphismsOfSchemes.Support.Pullback
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction

/-!
# Descending properness, and properness of the support of a module, to a finite stage

Let `S = lim S_i` be the limit of a cofiltered inverse system of schemes with affine transition
morphisms, let `f₀ : X₀ ⟶ Y₀` be a morphism of quasi-compact quasi-separated schemes over a
quasi-compact quasi-separated stage `S₀`, and write `f_i : X_i ⟶ Y_i` and `f : X ⟶ Y` for the
base changes of `f₀` to `S_i` and to `S`. This is Situation 081D.

**Stacks 081F** says that if `f₀` is locally of finite type and `f` is proper, then `f_i` is
proper for some `i`. **Stacks 081G** is its module version: if moreover `F₀` is a quasi-coherent
`O_{X₀}`-module of finite type, with pullbacks `F_i` and `F` to `X_i` and to `X`, and the
scheme-theoretic support of `F` is proper over `Y`, then the scheme-theoretic support of `F_i`
is proper over `Y_i` for some `i`.

## Main results

* `AlgebraicGeometry.exists_isProper_baseChange_of_isLimit`: Stacks 081F.

## Implementation notes

Stacks 081F already exists in this repository in two conditional forms —
`AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_hasChowModification`, on the
hypothesis of Chow's lemma for `f₀`, and
`AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_isOneAffineOpenStep`, which
discharges that hypothesis from
`AlgebraicGeometry.Scheme.FiniteTypeApproximation.isOneAffineOpenStep` but asks in exchange that
`f₀` be separated, because Chow's lemma does. The tag was withheld there for that reason. Here
the separatedness hypothesis is removed the way the Stacks proof removes it: Stacks 01ZQ,
`AlgebraicGeometry.exists_isSeparated_baseChange_of_isLimit`, makes the base change of `f₀`
separated at some stage `i₁`, the whole situation is re-indexed at `i₁`, and the conclusion is
carried back along the composite transition `i ⟶ i₁ ⟶ i₀`. Both moves are
`AlgebraicGeometry.overPullback_map_comp_iff` together with `CategoryTheory.Limits.Cone.w` and
`CategoryTheory.Functor.map_comp`, exactly as in the proof of
`AlgebraicGeometry.exists_isClosedImmersion_baseChange_of_isLimit`; the re-indexed stage is
quasi-compact and quasi-separated because the transition morphisms, and hence their base
changes, are affine.

For Stacks 081G the Stacks proof replaces `X₀` by the scheme-theoretic support of `F₀`. That
replacement is carried out here by applying Stacks 081F to the morphism `Z₀ ⟶ Y₀` out of the
closed subscheme `Z₀` cut out by
`AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport F₀`, regarded as a scheme over `S₀`.
Properness of the support is moved across the replacement in both directions by
`AlgebraicGeometry.exists_isProper_iff_forall_isProper`: the base change of `Z₀` to a stage is
the closed subscheme of `X_i` cut out by the inverse image ideal sheaf, which is a *different*
closed subscheme structure from the scheme-theoretic support of `F_i` — the annihilator of a
finite module does not commute with non-flat base change — but it cuts out the *same* closed
subset, since the support of a pullback is the inverse image of the support
(`SheafOfModules.supp_pullback`, Stacks 056J) and the support of an inverse image ideal sheaf is
the inverse image of its support (`AlgebraicGeometry.Scheme.IdealSheafData.support_comap`), and
properness over the base depends only on the closed subset. This is the content of the Stacks
proof's appeal to the universal homeomorphism `Z → X`.

The identification of the base change of `Z₀` with that closed subscheme of `X_i` is the
composite of `AlgebraicGeometry.Scheme.IdealSheafData.comapIso` with the symmetry and pasting
isomorphisms for fibre products; `comapPullbackIso_hom_comp` records that it is compatible with
the two morphisms to the base change of `Y₀`.

No smallness condition is part of Situation 081D, but `CategoryTheory.EssentiallySmall.{u} I`
is a genuine hypothesis of this family of lemmas and is inherited from Stacks 01ZP and 01ZQ; see
the implementation notes of `AlgebraicGeometry.MorphismDescentSituation`. The inverse system is
a cofiltered category rather than a directed partially ordered set, and "some `i ≥ 0`" is an
object `i` together with a morphism `i ⟶ i₀`, as in the rest of this family.

## References

* [Stacks Project, Tag 081D](https://stacks.math.columbia.edu/tag/081D)
* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
* [Stacks Project, Tag 081G](https://stacks.math.columbia.edu/tag/081G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v u

namespace AlgebraicGeometry

section Descent

variable {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
  (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
  (c : Cone D) (i₀ : I)

/-- **Stacks 081F.** Assumptions and notation as in Situation 081D: `D` is a cofiltered inverse
system of schemes with affine transition morphisms and limit cone `c`, and `f₀ : X₀ ⟶ Y₀` is a
morphism of quasi-compact quasi-separated schemes over the quasi-compact quasi-separated stage
`D.obj i₀`. If `f₀` is locally of finite type and its base change to the limit is proper, then
its base change to some later stage is proper.

Chow's lemma over the quasi-compact quasi-separated `Y₀` needs `f₀` to be separated, which is
not assumed; following the Stacks proof, Stacks 01ZQ supplies separatedness at some stage `i₁`
and the situation is re-indexed there before
`AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_isOneAffineOpenStep` is applied. -/
@[stacks 081F]
theorem exists_isProper_baseChange_of_isLimit
    (hc : IsLimit c) (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    [IsProper ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (hi : i ⟶ i₀), IsProper ((Over.pullback (D.map hi)).map f₀).left := by
  obtain ⟨i₁, h₁, hsep₁⟩ := exists_isSeparated_baseChange_of_isLimit D c i₀ X₀ Y₀ f₀ hc
  let X₁ := (Over.pullback (D.map h₁)).obj X₀
  let Y₁ := (Over.pullback (D.map h₁)).obj Y₀
  let f₁ : X₁ ⟶ Y₁ := (Over.pullback (D.map h₁)).map f₀
  have : IsSeparated f₁.left := hsep₁
  have : CompactSpace (D.obj i₁) :=
    QuasiCompact.compactSpace_of_compactSpace (D.map h₁)
  have : QuasiSeparatedSpace (D.obj i₁) :=
    quasiSeparatedSpace_of_quasiSeparated (D.map h₁)
  have : CompactSpace X₁.left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst X₀.hom (D.map h₁))
  have : QuasiSeparatedSpace X₁.left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst X₀.hom (D.map h₁))
  have : CompactSpace Y₁.left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst Y₀.hom (D.map h₁))
  have : QuasiSeparatedSpace Y₁.left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst Y₀.hom (D.map h₁))
  have : LocallyOfFiniteType f₁.left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFiniteType) (D.map h₁) f₀ inferInstance
  have : IsProper ((Over.pullback (c.π.app i₁)).map f₁).left := by
    apply (overPullback_map_comp_iff (@IsProper) (D.map h₁) (c.π.app i₁) f₀).mp
    rw [c.w h₁]
    infer_instance
  obtain ⟨i, h, hp⟩ := exists_isProper_baseChange_of_isLimit_of_isOneAffineOpenStep
    Scheme.FiniteTypeApproximation.isOneAffineOpenStep D c hc i₁ X₁ Y₁ f₁
  refine ⟨i, h ≫ h₁, ?_⟩
  rw [D.map_comp]
  exact (overPullback_map_comp_iff (@IsProper) (D.map h₁) (D.map h) f₀).mpr hp

end Descent

end AlgebraicGeometry

end
