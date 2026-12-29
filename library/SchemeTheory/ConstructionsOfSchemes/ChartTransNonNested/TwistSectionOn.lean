/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/TwistSectionOn.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Basic

/-!
# Sections pulled back over an arbitrary open, and Tag 01MY's `theta` on them

`library/SchemeTheory/ConstructionsOfSchemes/ProjInclusionDegreeSection/Unit.lean` names the image
of a
**global** section under the unit of the pullback--pushforward adjunction
(`DCAG.AlgebraicGeometry.PullbackUnit.pullbackSection`) and says how the four structural
isomorphisms of the inverse image act on it; and
`DCAG.AlgebraicGeometry.ProjTwistTheta.twistMap_degreeSection` computes Tag 01MY's comparison
map on the pulled-back global section attached to a homogeneous element. Both are restricted to
the open `⊤`, for the single reason that `f ⁻¹ᵁ ⊤` and `⊤` are definitionally equal and so no
transport appears.

This file removes that restriction. A section of `M` over an arbitrary open `T` of `Y` has a
canonical image in `f^*M` over `f ⁻¹ᵁ T`, and every statement of the companion file generalises
to it unchanged, as does Tag 01MY's identity.

## Main definitions

* `DCAG.AlgebraicGeometry.PullbackUnit.pullbackSectionOn`: the image of a section over an
  arbitrary open under the unit of the pullback--pushforward adjunction.

## Main results

* `DCAG.AlgebraicGeometry.PullbackUnit.pullbackId_hom_pullbackSectionOn`,
  `pullbackComp_inv_pullbackSectionOn` and `pullbackComp_hom_pullbackSectionOn`: the identity and
  the two directions of the pseudofunctoriality isomorphism for a composite.
* `DCAG.AlgebraicGeometry.PullbackUnit.unit_comp_map_pullbackCongr_hom`,
  `unit_comp_map_pullbackCongr_inv`, `unit_comp_map_pullbackComp_inv` and
  `unit_comp_map_pullbackId_hom`: the same four structural isomorphisms against the unit, as
  equalities of **morphisms**, before any open or section is chosen, with the change of spelling
  in the congruence case carried by
  `AlgebraicGeometry.Scheme.Modules.pushforwardCongr`. These are the statements that survive at a
  general open where the section-level ones do not; see "What is not done".

## The route

Nothing here is new mathematics. `twistMap_degreeSection` is proved from three ingredients, two
of which — `DCAG.AlgebraicGeometry.ProjTwistTheta.unit_comp_map_twistMap` and
`restrictUnit_comp_map_restrictFunctorIsoPullback` — are equalities of *morphisms* and therefore
say nothing about any particular open or section, while the third is the pointwise computation on
`degreeSection`. Dropping the third and evaluating the first at an arbitrary open and an
arbitrary section is exactly `twistMap_pullbackSectionOn`, whose right-hand side is consequently
written with `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` left standing rather
than traded for the unit of the pullback adjunction: trading it requires an open `T₁` with
`ι ⁻¹ᵁ T₁ = mapHom ⁻¹ᵁ T`, and over `⊤` that is free while in general it is a transport.

The four structural lemmas are the companion file's proofs verbatim, with `op ⊤` replaced by
`op T`: all four rest on `CategoryTheory.unit_conjugateEquiv` and on the matching pushforward
isomorphisms being the identity on sections, and none of those four facts mentions the open.

## Implementation notes

The measurements below are what shaped the file.

* **`(f ≫ g) ⁻¹ᵁ T` and `f ⁻¹ᵁ (g ⁻¹ᵁ T)` are definitionally equal**, as are `(𝟙 X) ⁻¹ᵁ T` and
  `T`. That is why `pullbackComp_inv_pullbackSectionOn` and `pullbackId_hom_pullbackSectionOn`
  need no transport and are the companion file's proofs unchanged.
* **The congruence lemmas of the companion file do not generalise, and not for want of a proof:
  their statements are ill-typed at a general open.** With `hf : f = g`, the section pulled back
  along `f` lives over `f ⁻¹ᵁ T` and the one along `g` over `g ⁻¹ᵁ T`, and those two opens are
  equal only propositionally; over `⊤` they are both `⊤` and the question does not arise. Two
  replacements are provided. `pullbackCongr_refl_inv_app` covers the case where the two morphisms
  are *the same* morphism, which is enough whenever the equality being transported along is one
  of definitionally equal morphisms; and `unit_comp_map_pullbackCongr_hom` covers the general
  case at the level of morphisms, where the mismatch is absorbed by
  `AlgebraicGeometry.Scheme.Modules.pushforwardCongr`.
* **`pullbackCongr_refl_inv_app` is proved at the level of variables, and has to be.** Asking for
  the same statement by `rfl` at a concrete instance — for the leading factor of Tag 01NO's
  comparison, whose congruence is between
  `DCAG.AlgebraicGeometry.RelativeProj.projInclusionMap` and the composite it is equal to
  by `CategoryTheory.Category.assoc` — makes the kernel reduce
  `AlgebraicGeometry.Scheme.Modules.pullback`, a left adjoint produced by a choice principle, and
  it exceeds the kernel's deterministic timeout. The timeout survives
  `attribute [local implicit_reducible]` on the sheaf spellings, and it is reached while checking
  the **statement**, not the proof — leaving the proof open does not avoid it. Over
  `⊤` the same identification is cheap, because both preimages are syntactically `⊤` after one
  reduction. Proof irrelevance reduces the hypothesis to `rfl` and the whole question disappears
  when `pullback` is applied to a variable.
* Every equality of morphisms is transported onto a section by `congrArg` of a function that
  evaluates a morphism, never by `rw`, because `AlgebraicGeometry.Scheme.Modules` is a `def`.

## What is not done

The six-factor composite of Tag 01NO is **not** computed here on a general section. The route
through the factors one at a time is the one `ProjInclusionDegreeSection` takes over `⊤`, and at a
general open it is blocked at the first factor by the kernel timeout recorded above: the
chain's own second factor is stated with the composite spelling of the morphism while the section
being fed in is pulled back along `projInclusionMap`, so the two spellings must meet in one
statement, and that statement cannot be checked.

The four morphism-level statements are provided because the route that avoids the obstruction is
to compute the **adjoint transpose** of the composite as a morphism and only then evaluate it: no
open and no section appears in such a chain, the change of spelling is carried by a named
isomorphism of pushforwards, and two morphisms out of a pullback are equal as soon as their
transposes are, since `CategoryTheory.Adjunction.homEquiv` is a bijection. That route is
**affordable**: `unit_comp_map_pullbackCongr_inv` instantiated at the leading factor of
Tag 01NO — the instance whose section-level form exceeds the kernel's deterministic timeout —
elaborates and kernel-checks in about two seconds, with both spellings of the morphism present in
the one statement. What is not done is the remaining chain: the transposes of the four middle
factors assembled into the composite, the trade of
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` for the unit on the target side,
and the pointwise reading of the result, after which the cocycle itself is
`DCAG.AlgebraicGeometry.TwistBaseChange.fibreMap_comp` — which is already proved — plus the
matching of the three points involved.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistSections DCAG.AlgebraicGeometry.ProjTwistCompare

namespace DCAG.AlgebraicGeometry.PullbackUnit

universe u

variable {X Y Z : Scheme.{u}}

/-- **A section pulled back, over an arbitrary open.** The image of a section of `M` over an open
`T` of `Y` in the sections of `f^*M` over `f ⁻¹ᵁ T`, under the unit of the
pullback--pushforward adjunction. The two sides typecheck against each other because the sections
of a pushforward over `T` are by definition the sections of the module over `f ⁻¹ᵁ T`.

For `T = ⊤` this is `DCAG.AlgebraicGeometry.PullbackUnit.pullbackSection`. -/
public def pullbackSectionOn (f : X ⟶ Y) (M : Y.Modules) (T : Y.Opens)
    (s : M.val.obj (op T)) :
    ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ T)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op T) s

/-- Equal morphisms of modules agree on every section over every open. -/
private theorem val_app_eq_of_eq {W : Scheme.{u}} {M N : W.Modules} {ρ₁ ρ₂ : M ⟶ N}
    (h : ρ₁ = ρ₂) (T : W.Opens) (s : M.val.obj (op T)) :
    ρ₁.val.app (op T) s = ρ₂.val.app (op T) s := by
  subst h
  rfl

/-- **Composition, backwards.** The section pulled back along a composite, carried across the
pseudofunctoriality isomorphism, is the section pulled back along the second factor and then
along the first. The two opens `(f ≫ g) ⁻¹ᵁ T` and `f ⁻¹ᵁ (g ⁻¹ᵁ T)` are definitionally
equal. -/
public theorem pullbackComp_inv_pullbackSectionOn (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (T : Z.Opens) (s : M.val.obj (op T)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).val.app (op ((f ≫ g) ⁻¹ᵁ T))
        (pullbackSectionOn (f ≫ g) M T s) =
      pullbackSectionOn f ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ T)
        (pullbackSectionOn g M T s) := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  exact (val_app_eq_of_eq h T s).symm

/-! ### The congruence isomorphism

The two statements of the companion file have no analogue here: with `hf : f = g` the two
pulled-back sections live over the two opens `f ⁻¹ᵁ T` and `g ⁻¹ᵁ T`, which are equal only
propositionally, so the equation cannot be written down. What replaces them is the pair below for
a congruence between a morphism and itself, and the pair of morphism-level statements after
it. -/

/-- **The congruence isomorphism against the unit, as an equality of morphisms.** For two equal
morphisms, the unit of the adjunction of the first followed by the pushforward of the congruence
isomorphism is the unit of the adjunction of the second followed by the identification of the two
pushforwards.

No open and no section appears, which is the point: this is the statement that survives at a
general open, and the mismatch of the two preimages that makes the section-level statement
ill-typed is carried here by `AlgebraicGeometry.Scheme.Modules.pushforwardCongr`. -/
public theorem unit_comp_map_pullbackCongr_hom {f g : X ⟶ Y} (hf : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullbackCongr hf).hom.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforwardCongr hf).inv.app ((Scheme.Modules.pullback g).obj M) := by
  subst hf
  aesop_cat

/-- The same in the `inv` direction: the congruence isomorphism is read from the pullback along
the second morphism back to the pullback along the first. -/
public theorem unit_comp_map_pullbackCongr_inv {f g : X ⟶ Y} (hf : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map ((Scheme.Modules.pullbackCongr hf).inv.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforwardCongr hf).hom.app ((Scheme.Modules.pullback f).obj M) := by
  subst hf
  aesop_cat

/-- **The pseudofunctoriality isomorphism for a composite against the unit, as an equality of
morphisms.** The unit of the adjunction of a composite, followed by the pushforward of the
isomorphism identifying the pullback along the composite with the two pullbacks in turn, is the
unit of the composite of the two adjunctions.

This is `CategoryTheory.unit_conjugateEquiv` at
`AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv`, stated before any open or
section is chosen; `pullbackComp_inv_pullbackSectionOn` is this evaluated at an open and a
section, and is the form that is unusable when two spellings of the morphism have to meet. -/
public theorem unit_comp_map_pullbackComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((Scheme.Modules.pullbackComp f g).inv.app M) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f)).unit.app M := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  exact h.symm

/-- **The identity against the unit, as an equality of morphisms.** The companion of
`pullbackId_hom_pullbackSectionOn` before an open and a section are chosen, and
`CategoryTheory.unit_conjugateEquiv` at
`AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackId_hom`. -/
public theorem unit_comp_map_pullbackId_hom (W : Scheme.{u}) (M : W.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W)).unit.app M ≫
        (Scheme.Modules.pushforward (𝟙 W)).map
          ((Scheme.Modules.pullbackId W).hom.app M) =
      (Adjunction.id (C := W.Modules)).unit.app M := by
  have h := unit_conjugateEquiv (Adjunction.id)
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W))
    (Scheme.Modules.pullbackId W).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact h.symm

end DCAG.AlgebraicGeometry.PullbackUnit

end
