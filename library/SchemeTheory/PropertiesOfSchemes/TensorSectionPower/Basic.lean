/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSectionPower/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.TensorSectionProduct.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic

/-!
# Tensor powers of a section built with `tensorSection`, and the power law for a *local* generator

The gluing argument of [Stacks, Tag 01PW] runs on a cover by opens trivializing the invertible
module `M`, and on each member it needs the identity

> `s ^ (k+1)|_W = f ^ (k+1) · b ^ (k+1)`,  where `s|_W = f · b` and `b` generates `M` over `W`,

relating the restriction of a power of a *global* section `s` to the corresponding power of the
*local* generator `b`. `DCAG.TensorPowerTrivialize.resTop_sectionPow` is that identity when `b`
is itself the restriction of a global section, and that hypothesis is exactly
`DCAG.SectionExtensionNoAmple.HasPointwiseNonvanishing` — strictly stronger than anything Tag
01PW assumes. For a local generator nothing stated it.

## Why the power is taken with `tensorSection` and not with `DCAG.GradedSections.mul`

`DCAG.GradedSections.mul` multiplies two **global** sections, as a composite of morphisms of
modules; `DCAG.TensorPowerTrivialize.sectionPow` iterates it, and
`DCAG.TensorPowerTrivialize.resTop_sectionPow` is its power law. A local generator is not a
morphism out of the monoidal unit, so that product cannot be formed on it, and relating the global
product to the only product that *is* available on local sections —
`DCAG.SectionTensorFormula.tensorSection` — is an identification that neither tree has: there is
no lemma anywhere mentioning both `DCAG.GradedSections.mulMap` (or
`DCAG.TensorSectionNonvanishing.unitMul`) and `tensorSection`, and
`library/SchemeTheory/PropertiesOfSchemes/TensorSectionProduct/Basic.lean` records the
identification as
open. Proving it means computing the associator of the localized monoidal structure of
`DCAG.SheafInternalHom.monoidalCategory` on sections, which is a project of its own.

The way round it is to take **both** powers with `tensorSection`: the powers of the global section
`s` below are honest global sections, formed by the same operation as the powers of the local
generator, and then the two are related by `DCAG.SectionTensorFormula.map_tensorSection` — the
restriction compatibility of `tensorSection`, which is one application of
`PresheafOfModules.naturality_apply`. So the power law becomes
`DCAG.TensorSectionPower.map_secPow` followed by `DCAG.TensorSectionPower.secPow_smul`, and no
comparison of the two products is needed anywhere.

What is bought with this is Tag 01PW's hypotheses: the generator may be the basis section of an
arbitrary trivialization, which every invertible module has around every point by clause 2 of
[Stacks, Tag 0B8M], with no global section in sight.

## Main definitions

* `DCAG.TensorSectionPower.powObj`: the object `M ^⊗ (k+1)`, by the recursion
  `powObj M 0 = M`, `powObj M (k+1) = powObj M k ⊗ M`. Characterized by
  `DCAG.TensorSectionPower.powObj_zero` and `DCAG.TensorSectionPower.powObj_succ`, both `rfl`.
  Indexing from the first power rather than the zeroth is what keeps the recursion transport-free:
  a zeroth entry would be the monoidal unit, the first power would be `𝟙_X.Modules ⊗ M` rather
  than `M`, and every statement below would carry a unitor. (The same choice, for the same reason,
  as `DCAG.TensorPowerTrivialize.sectionPow`.)
* `DCAG.TensorSectionPower.secPow`: the `(k+1)`-st power `u ^ (k+1) : Γ(M ^⊗ (k+1), U)` of a
  section `u : Γ(M, U)` over **any** open `U`, formed with `tensorSection`. For `U = ⊤` this is a
  global section; for `U` a trivializing open and `u` a basis section it is the local generator the
  gluing needs, and the two cases are the same definition, which is the point.

## What is not done, and no Stacks attribute is attached

**No `@[stacks]` attribute is attached here.** Nothing below is an assertion of a Stacks tag: Tag
01CU's tensor powers are `DCAG.Ample.tensorPowModule` and Tag 01CY's clauses are proved
elsewhere; `powObj` is a bracketing of iterated tensor products chosen to make a recursion
transport-free, not a new mathematical object.

**`powObj M k` is not identified with `CategoryTheory.MonoidalCategory.tensorPow M (k+1)` or with
`DCAG.Ample.tensorPowModule X M (k+1)`.** They are isomorphic — `natTensorPow` differs by the
unit factor in its zeroth entry and `tensorPowModule` by the general addition law
`DCAG.TensorPowerAssoc.powAdd` — but they are different terms, and transporting a statement
whose conclusion contains `tensorSection` along such an isomorphism needs the naturality of
`tensorSection` in its module arguments, i.e. a formula for `(F ◁ φ).app U` on a product of
sections. That formula is absent (see the discussion above) and is the one thing standing between
the gluing of the sibling file and the `DCAG.Ample.tensorPowModule` vocabulary the consumers of
the ample cluster are stated over.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample
open DCAG.SectionTensorFormula (tensorSection tensorSection_smul_left tensorSection_smul_right
  map_tensorSection)

universe u

namespace DCAG.TensorSectionPower

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X : Scheme.{u}}

/-! ### The powers of an object -/

/-- **The `(k+1)`-st tensor power of an `𝒪_X`-module**, left-bracketed, indexed from the first
power so that no monoidal unit and no unitor occurs: `powObj M 0` is `M` on the nose. -/
def powObj (M : X.Modules) : ℕ → X.Modules
  | 0 => M
  | k + 1 => powObj M k ⊗ M

/-- The `(k+2)`-nd power is the `(k+1)`-st power tensored on the right with `M`. -/
theorem powObj_succ (M : X.Modules) (k : ℕ) : powObj M (k + 1) = powObj M k ⊗ M := rfl

/-- Every power of an invertible module is invertible. -/
instance isInvertibleModule_powObj (M : X.Modules) [IsInvertibleModule X M] (k : ℕ) :
    IsInvertibleModule X (powObj M k) := by
  induction k with
  | zero => exact ‹IsInvertibleModule X M›
  | succ k ih =>
      rw [powObj_succ]
      have : IsInvertibleModule X (powObj M k) := ih
      infer_instance

/-! ### The powers of a section -/

/-- **The `(k+1)`-st power of a section over an arbitrary open**, formed with
`DCAG.SectionTensorFormula.tensorSection`. For `U = ⊤` this is a power of a global section and
for `U` a trivializing open it is a power of a local generator. -/
def secPow (M : X.Modules) {U : X.Opens} (u : Γ(M, U)) : (k : ℕ) → Γ(powObj M k, U)
  | 0 => u
  | k + 1 => tensorSection (powObj M k) M (secPow M u k) u

/-- The zeroth power `secPow M u 0` of a section is `u`. -/
@[simp] theorem secPow_zero (M : X.Modules) {U : X.Opens} (u : Γ(M, U)) : secPow M u 0 = u := rfl

end DCAG.TensorSectionPower

end
