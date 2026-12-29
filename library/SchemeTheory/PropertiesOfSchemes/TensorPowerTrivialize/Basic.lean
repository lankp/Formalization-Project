/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowerTrivialize/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Trivialize
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Trivializing a tensor power on a local open, with a named generator

The gluing argument of Stacks Tag 01PW — Properties of Schemes, Lemma 28.18.2 — opens by
choosing a finite affine open cover `X = U_1 ∪ … ∪ U_r` on which the relevant tensor powers of
an invertible `𝒪_X`-module `L` are free of rank one, and on each member it needs a **named**
generator: a section `q_j` of `L ^⊗ d` over `U_j` such that the global section `s` of `L ^⊗ d`
being inverted reads `s|_{U_j} = f_j · q_j`, and such that the generators in the successive
degrees `d, 2d, 3d, …` are the successive powers of that one `q_j`.

Two things are proved here, and the second is the one with content.

**Trivializing a tensor power is free.** `DCAG.Ample.isInvertibleModule_tensorPowModule` says a
tensor power of an invertible module is invertible, and clause 2 of Stacks Tag 0B8M
(`DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible`) trivializes an invertible
module on an open cover. Composing the two trivializes `L ^⊗ n` on an open cover with nothing to
prove, and refining along `DCAG.SheafDescent.Trivialization.comp` puts the trivializing open
inside an affine one. So there is no separate "trivialization of a tensor power" to build: the
statements in the first section below are the two existing theorems applied, and they are
recorded only so that a consumer need not rediscover that they compose.

**A generator that is the restriction of a global section.** What the trivializations produced
that way do *not* carry is a name for the generator: the basis section of
`DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible` is whatever the construction
chose, independently in each degree, so nothing relates the generator in degree `n` to the
generator in degree `2n`. The trivializations built here do carry such a name. Given a global
section `u` of an invertible module `M` and any open `V` inside the nonvanishing open `X_u`, the
map `a ↦ a · u|_W` is bijective for every `W ≤ V` — this is the trivialization clause of Stacks
Tag 01CY, available as `DCAG.NonvanishingSpelling.bijective_smul` — and assembling those
bijections into a `DCAG.SheafDescent.Trivialization` gives a trivialization of `M` over `V`
whose basis section is `u|_V` **on the nose**.

That is what makes the multiplicative family of
`library/SchemeTheory/PropertiesOfSchemes/TensorPowerTrivialize/Power.lean` possible: the powers of
a
*global* section are again global sections, multiplication by one of them is a morphism of
sheaves of modules (`DCAG.GradedSections.mulMap`), and so the relation between the generator in
degree `n` and the generator in degree `2n` is an identity between global objects rather than a
fact about two unrelated local choices.

## Main definitions

* `DCAG.TensorPowerTrivialize.resTop`: the restriction of a global section of an `𝒪_X`-module
  to an open subset. A spelling device; it is the shape that
  `DCAG.NonvanishingSpelling.bijective_smul` and `DCAG.NonvanishingOpen.trivTop` both use.
* `DCAG.TensorPowerTrivialize.smulSpan`: multiplication by `u|_W`, as a `Γ(X, W)`-linear map
  `Γ(X, W) →ₗ Γ(M, W)`.
* `DCAG.TensorPowerTrivialize.trivEquiv`: the same map as a linear equivalence, over an open
  inside `X_u`. This is the trivialization clause of Stacks Tag 01CY packaged as a `≃ₗ`.

## Implementation notes

**The scalar spellings do not match syntactically, and `rw` is therefore unusable in the
naturality proof.** A `DCAG.SheafDescent.Trivialization` carries its isomorphisms as
`LinearEquiv`s whose scalar ring is
  `(DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf X.presheaf).obj (op W)`
and whose restriction maps are that functor's, while everything proved about `Γ(M, W)` in this
repository and in Mathlib is spelled with `X.presheaf` and `Γ(X, W)`. The two agree
definitionally — the first is the second composed with `forget₂ CommRingCat RingCat` — and not
as terms, so `rw [Scheme.Modules.map_smul]` on a goal produced by the structure fails with "did
not find an occurrence of the pattern". The naturality proof therefore moves to the `X.presheaf`
spelling with a single `change`, does its two rewrites there, and finishes with `congrArg`: the
last step cannot be a `rw` either, because the scalar action inside it is at the other instance
and the rewrite is reported as not type-correct under implicit transparency. This is the gotcha
already recorded in `library/SchemeTheory/PropertiesOfSchemes/NonvanishingOpen/Basic.lean`, met from
the
construction side rather than the consumption side.

**`trivEquiv` is `LinearEquiv.ofBijective` of a named linear map, not an ad hoc `Equiv`.** The
`Trivialization` structure asks for `≃ₗ`, and the inverse of `a ↦ a · u|_W` has no formula; going
through `DCAG.NonvanishingSpelling.bijective_smul` and `LinearEquiv.ofBijective` means the
linearity of the inverse is inherited rather than proved.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)

## What is not done

No Stacks attribute is attached to anything in this file. Tag 01CY's trivialization clause is
already carried by `DCAG.NonvanishingTrivialize.isIso_over_nonvanishingOpen`, and what is
proved here is a repackaging of it together with Tag 0B8M; neither tag's statement is the
statement of any declaration below. Tag 01PW itself is *not* proved here, and the remaining
input it needs is identified in the sibling file.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorSheafification

universe u

namespace DCAG.TensorPowerTrivialize

variable {X : Scheme.{u}} (M : X.Modules)

/-! ### Restriction of a global section -/

/-- The restriction of a global section of an `𝒪_X`-module to an open subset. This is the shape
in which `DCAG.NonvanishingSpelling.bijective_smul` and `DCAG.NonvanishingOpen.trivTop`
speak of a global section, written once. -/
noncomputable abbrev resTop (u : Γ(M, ⊤)) (W : X.Opens) : Γ(M, W) :=
  M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op u

/-- Restricting the restriction of a global section is restricting it. -/
theorem res_resTop (u : Γ(M, ⊤)) {W W' : X.Opens} (h : W' ⟶ W) :
    M.presheaf.map h.op (resTop M u W) = resTop M u W' := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Restriction is semilinear over restriction of scalars, specialized to a multiple of the
restriction of a global section. The form the naturality of `trivializationOfSection` needs. -/
theorem map_smul_resTop (u : Γ(M, ⊤)) {W W' : X.Opens} (h : W' ⟶ W) (a : Γ(X, W)) :
    M.presheaf.map h.op (a • resTop M u W) = X.presheaf.map h.op a • resTop M u W' := by
  rw [Scheme.Modules.map_smul, res_resTop]

/-! ### Multiplication by a global section -/

/-- **Multiplication by the restriction of a global section**, as a `Γ(X, W)`-linear map. -/
noncomputable def smulSpan (u : Γ(M, ⊤)) (W : X.Opens) : Γ(X, W) →ₗ[Γ(X, W)] Γ(M, W) :=
  LinearMap.toSpanSingleton _ _ (resTop M u W)

/-- `smulSpan M u W` sends `a` to `a` times the restriction of `u` to `W`. -/
@[simp] theorem smulSpan_apply (u : Γ(M, ⊤)) (W : X.Opens) (a : Γ(X, W)) :
    smulSpan M u W a = a • resTop M u W := rfl

variable [DCAG.Ample.IsInvertibleModule X M]

/-- **The trivialization clause of Stacks Tag 01CY as a linear equivalence.** Over an open inside
the nonvanishing open of a global section `u` of an invertible `𝒪_X`-module, multiplication by
`u` is an isomorphism `Γ(X, W) ≃ₗ Γ(M, W)`. -/
noncomputable def trivEquiv (u : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M u) :
    Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective (smulSpan M u W)
    (DCAG.NonvanishingSpelling.bijective_smul X M u hW)

/-- `trivEquiv M u hW` sends `a` to `a` times the restriction of `u` to `W`. -/
@[simp] theorem trivEquiv_apply (u : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M u) (a : Γ(X, W)) :
    trivEquiv M u hW a = a • resTop M u W := rfl

/-- The ratio `m/u` of a section by the generator, multiplied back by the generator, is the
section. -/
theorem trivEquiv_symm_smul (u : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M u) (m : Γ(M, W)) :
    (trivEquiv M u hW).symm m • resTop M u W = m :=
  (trivEquiv M u hW).apply_symm_apply m

end DCAG.TensorPowerTrivialize

end
