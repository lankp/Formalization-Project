/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The direct-image algebra of a morphism of algebraic spaces and its relative spectrum

Let `f : Y ⟶ X` be a quasi-compact, quasi-separated morphism of algebraic spaces over a
scheme `S`.  Then `f_* 𝒪_Y` is a quasi-coherent `𝒪_X`-algebra, and `f` factors canonically as

`Y ⟶ \underline{Spec}_X(f_* 𝒪_Y) ⟶ X`.

Quasi-coherence of `f_* 𝒪_Y` comes from quasi-coherence of the direct image of a quasi-coherent
module along a quasi-compact quasi-separated morphism, Stacks 03M9, which is a hypothesis of
`AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_modulePushforward`: the content
proved here is that
the module underlying the algebra `f_* 𝒪_Y` is the direct image of `𝒪_Y`.  The factorization is
read off the anti-equivalence of Stacks 081V and its base-change compatibility, which are the
parameters `E` and `C`.  Stacks 081X itself is proved, with neither `E`, `C` nor Stacks 03M9
assumed, by `AlgebraicGeometry.Space.directImageSpec_factorization` of
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSpecFactorization`.

## Main definitions

* `AlgebraicGeometry.Space.pushforwardAlgebraIdIso` identifies `(𝟙_Y)_* 𝒪_Y` with `𝒪_Y` as
  `𝒪_Y`-algebras.
* `AlgebraicGeometry.Space.directImageFactorizationMap` is the canonical morphism
  `Y ⟶ \underline{Spec}_X(f_* 𝒪_Y)` over `X`, and
  `AlgebraicGeometry.Space.qcqsDirectImageFactorizationMap` is the same morphism for a
  quasi-compact, quasi-separated `f`, whose direct-image algebra is quasi-coherent.

## Main results

* `AlgebraicGeometry.Space.underlyingModule_pushforwardAlgebra`: the `𝒪_X`-module underlying
  the algebra `f_* 𝒪_Y` is the direct image of `𝒪_Y`.
* `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_modulePushforward`: for a
  quasi-compact,
  quasi-separated `f` the algebra `f_* 𝒪_Y` is quasi-coherent.

## Implementation notes

The identification `(𝟙_Y)_* 𝒪_Y ≅ 𝒪_Y` is obtained from the anti-equivalence rather than from
the identity clause of Stacks 03G8: `Y` over itself is the terminal algebraic space affine over
`Y` and `𝒪_Y` is the initial quasi-coherent `𝒪_Y`-algebra, so the anti-equivalence matches them,
and it matches the first with `(𝟙_Y)_* 𝒪_Y`.

## References

* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Quasi-coherence of the direct-image algebra -/

variable {X Y : AlgebraicSpaces B S hS}

/-- The `𝒪_X`-module underlying the algebra `f_* 𝒪_Y` is the direct image of `𝒪_Y`. -/
theorem underlyingModule_pushforwardAlgebra (f : Y ⟶ X) :
    (pushforwardAlgebra B S hS (Over.mk f)).underlyingModule =
      (modulePushforward B S hS f).obj (SheafOfModules.unit (structureRingSheaf B S hS Y)) :=
  congrArg
    (fun G : Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 =>
      G.obj (SheafOfModules.unit (structureRingSheaf B S hS Y)))
    (pushforwardModules_eq_modulePushforward B S hS f)

/-- **The direct image of the structure sheaf along a quasi-compact, quasi-separated morphism of
algebraic spaces is a quasi-coherent algebra.**  The hypothesis `h03M9` is Stacks 03M9, that such
a direct image preserves quasi-coherence of modules; the form with Stacks 03M9 supplied is
`AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_qcqs`. -/
theorem isQuasicoherent_pushforwardAlgebra_of_modulePushforward (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (h03M9 : IsQuasiCompact B S hS f.hom → IsQuasiSeparated B S hS f.hom →
      ∀ F : Modules.{u, u} B S hS Y.1 Y.2, F.IsQuasicoherentOnSite →
        ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite) :
    (pushforwardAlgebra B S hS (Over.mk f)).IsQuasicoherent := by
  have h := h03M9 hfqc hfqs _
    (SheafOfModules.isQuasicoherentOnSite_unit (structureRingSheaf B S hS Y))
  rwa [← underlyingModule_pushforwardAlgebra] at h

end AlgebraicGeometry.Space

end
