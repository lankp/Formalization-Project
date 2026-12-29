/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistPullbackRatio/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import SchemeTheory.ConstructionsOfSchemes.ProjDegreeOneTriv.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Consumers

/-!
# The transition ratio of the pulled-back hyperplane sheaf, on sections

The twist half of [Stacks, Tag 01NE] — `DCAG.AmpleImmersionReduction.TwistPullback`, the first
of the four named inputs of [Stacks, Tag 01VS] — asks for an isomorphism `M ≅ g ^* 𝒪(1)` for a
morphism `g : X ⟶ ℙⁿ_ℤ` pinned on each chart `X_{sᵢ}` by a generating family `s` of global
sections of an invertible `M`. Two of its three halves are proved in
`StacksDraft/AlgebraicGeometry/F3/TwistPullbackChart/`, and what those files record as the one
remaining proposition is the comparison of the two chart trivializations of `g ^* 𝒪(1)` on an
overlap. This file proves the **arithmetic content** of that comparison: the identity between the
pulled-back coordinate sections out of which the comparison is computed.

## The identity

`Tᵢ` is homogeneous of degree one in the homogeneous coordinate ring, so [Stacks, Tag 01MP]
attaches to it a global section `degreeSection 𝒮 1 Tᵢ` of `𝒪(1)` on `Proj 𝒮`, and [Stacks, Tag
01MS] makes that section a free generator of `𝒪(1)` over `D₊(Tᵢ)`
(`DCAG.AlgebraicGeometry.ProjDegreeOneTriv.bijective_smul_degreeOneSection`). On `D₊(Tᵢ)` the
degree-zero fraction `Tⱼ/Tᵢ` is a section of the structure sheaf, through Mathlib's
`AlgebraicGeometry.Proj.awayToSection`, and the identity

> `Tⱼ|_{D₊(Tᵢ)} = (Tⱼ/Tᵢ) · Tᵢ|_{D₊(Tᵢ)}`

is `DCAG.TwistPullbackRatio.degreeSection_res_eq`. It is proved pointwise: the value of
`degreeSection 𝒮 1 a` at a point is the fraction `a / 1`
(`DCAG.AlgebraicGeometry.ProjTwistSections.degreeSection_apply`), the value of
`awayToSection` is the fraction itself (`AlgebraicGeometry.ProjectiveSpectrum.Proj.awayToSection`
is defined by `HomogeneousLocalization.mapId`, so the value is `rfl`), and the product of the two
is `p / 1` in the local ring.

The identity is then pushed along an arbitrary morphism `c : W ⟶ Proj 𝒮` by semilinearity of the
unit of the pullback--pushforward adjunction on sections, which is
`DCAG.TwistPullbackRatio.pbSec_smul`, giving
`DCAG.TwistPullbackRatio.pbSec_coordSectionOn`. For a *pinned* chart morphism the scalar is
computed: the pullback of `Tⱼ/Tᵢ` along `toProjectiveSpaceAtUniverse t ht` with `tᵢ = 1` is `tⱼ`
(`DCAG.TwistPullbackRatio.appLE_coordFraction`), which is the value that
`library/SchemeTheory/ConstructionsOfSchemes/TwistPullbackChart/Chart.lean` names as the one the
residual
proposition has to be computed from.

## Main definitions

* `DCAG.TwistPullbackRatio.O1`: `𝒪(1)` on `Proj 𝒮`, at the `Scheme.Modules` spelling.
* `DCAG.TwistPullbackRatio.pbSec`: a section pulled back along a morphism of schemes, in the
  `Γ(·, ·)` spelling. This is
  `DCAG.AlgebraicGeometry.PullbackUnit.pullbackSectionOn` with the sections written at the
  spelling on which the scalar action is found; the two are equal by `rfl`
  (`DCAG.TwistPullbackRatio.pbSec_eq`), so every structural lemma of that file applies.

## Main results

* `DCAG.TwistPullbackRatio.degreeSection_res_eq`: **on `D₊(q)`, the degree-one section of `p`
  is the fraction `p/q` times the degree-one section of `q`**, for any two elements `p`, `q` of
  degree one of any graded ring.
* `DCAG.TwistPullbackRatio.pbSec_smul`: **the unit of the pullback--pushforward adjunction is
  semilinear on sections**: a pulled-back scalar multiple is the pullback of the scalar times the
  pulled-back section.

## Implementation notes

**The `Γ` spelling is not optional.** `pullbackSectionOn` is stated with `M.val.obj (op T)`, and
at that spelling the scalar action of `Γ(X, f ⁻¹ᵁ T)` is not found by instance search — the type
arrives wrapped in `ModuleCat.restrictScalars`, and the reported error names a missing `HSMul`
rather than the spelling mismatch it is. `pbSec` is the same map with its source and target
written as `Γ(M, T)` and `Γ(f ^* M, f ⁻¹ᵁ T)`, where Mathlib registers the module structures, and
`AlgebraicGeometry.Scheme.Modules.Hom.app_smul` then applies verbatim: the module structure of a
pushforward is restriction of scalars along `AlgebraicGeometry.Scheme.Hom.app`, so the two
statements are definitionally the same and `pbSec_smul` is that lemma under `exact`.

**The two spellings of the integral model, again.** `appLE_awayToSection` combines
`DCAG.SectionsToProjectiveSpace.resLE_toProjectiveSpaceAtUniverse`,
`DCAG.ProjGlobalSectionsAppTop.topIso_inv_resLE_appTop` and
`DCAG.ProjGlobalSectionsAppTop.toBasicOpenOfGlobalSections_appTop`. The last two cannot be
chained by `rw`: the composite differs only in which proof term fills the degree hypothesis, and
`rw` matches syntactically. They are chained with `congrArg` and `Eq.trans` instead, and the
trailing isomorphism is cancelled with `CategoryTheory.cancel_mono` — the same term-mode
discipline the sibling file records.

**The proposition is stated over `c ⁻¹ᵁ D₊(Tᵢ)`, not over `⊤`.** Writing it over `⊤` needs the
hypothesis that `c` factors through the chart, hence a transport along
`c ⁻¹ᵁ D₊(Tᵢ) = ⊤`; over the preimage the statement holds for *every* morphism `c` with no
hypothesis at all, and the consumer that knows the preimage is everything transports once.

## What is not done

**`DCAG.AmpleImmersionReduction.TwistPullback` is not proved, and this file does not close it.**
What it supplies is the arithmetic identity the comparison of the two chart trivializations is
computed from. Two things are still owed, and neither is here:

* **that the pulled-back coordinate section is a free generator** — equivalently, that the
  trivialization `DCAG.TwistPullbackChart.pullbackTwistRestrictIsoUnitChart` carries
  `pbSec g 𝒪(1) D₊(Tᵢ) (coordSectionOn i i)` to `1`. On `D₊(Tᵢ)` the section `Tᵢ` *is* a free
  generator of `𝒪(1)`, by
  `DCAG.AlgebraicGeometry.ProjDegreeOneTriv.bijective_smul_degreeOneSection`; what is missing is
  the transport of that statement along the pullback, which is a chase through
  `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`,
  `AlgebraicGeometry.Scheme.Modules.pullbackComp` and
  `DCAG.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso`. The section-level lemmas for the
  first two are proved
  (`DCAG.AlgebraicGeometry.PullbackUnit.pullbackComp_hom_pullbackSectionOn`,
  `DCAG.AlgebraicGeometry.ProjMapCard.pullbackUnit_eq_restrictFunctorIsoPullback`); the one for
  `pullbackObjUnitIso` is not.
* **the assembly**: the local morphisms `M|_{X_{sᵢ}} ⟶ (g ^* 𝒪(1))|_{X_{sᵢ}}` sending `sᵢ` to the
  pulled-back `Tᵢ`, their compatibility on overlaps, and the glueing by
  `DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover`.

**No Stacks tag attribute is attached, and none is owed.** Tag 01VS is not proved and nothing
below is one of its assertions; Tag 01NE is a representability statement; Tag 01MP's degree-one
section and Tag 01MS's trivialization already carry their attributes at
`DCAG.AlgebraicGeometry.ProjTwistSections` and
`DCAG.AlgebraicGeometry.ProjTrivialization.twistingSheafOverBasicOpenIsoUnit`, and nothing below
restates either.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open HomogeneousLocalization

namespace DCAG.TwistPullbackRatio

universe u w

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- `O(1)` on `Proj S`, as a module on the scheme. -/
noncomputable abbrev O1 : (AlgebraicGeometry.Proj 𝒮).Modules := twistingSheaf 𝒮 (1 : ℤ)

/-- **On `D₊(q)` the degree-one section of `p` is the fraction `p/q` times the degree-one section
of `q`**, for any two degree-one elements of a graded ring.

Both sides are compared pointwise. The value of `degreeSection 𝒮 1 a` at a point is the fraction
`a / 1`; the value of `AlgebraicGeometry.Proj.awayToSection` at a point is the fraction itself,
because that map is `HomogeneousLocalization.mapId` and `HomogeneousLocalization.map_mk` is `rfl`;
and the scalar action on the sections of the twisting sheaf is multiplication of the values. What
is left is `p / 1 = (p / q) · (q / 1)` in the local ring. -/
theorem degreeSection_res_eq {p q : S} (hp : p ∈ 𝒮 1) (hq : q ∈ 𝒮 1) :
    (O1 𝒮).presheaf.map
        (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
        (degreeSection 𝒮 1 ⟨p, hp⟩) =
      (AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
          (Away.mk 𝒮 hq 1 p (by simpa using hp)) •
        (O1 𝒮).presheaf.map
          (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
          (degreeSection 𝒮 1 ⟨q, hq⟩) := by
  refine Subtype.ext (funext fun x => ?_)
  have key : ∀ (a : S) (ha : a ∈ 𝒮 1), ((O1 𝒮).presheaf.map
        (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
        (degreeSection 𝒮 1 ⟨a, ha⟩)).1 x =
      Localization.mk a (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) :=
    fun a ha => degreeSection_apply 𝒮 1 ⟨a, ha⟩ _
  have hR : ((AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
          (Away.mk 𝒮 hq 1 p (by simpa using hp)) •
        (O1 𝒮).presheaf.map
          (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
          (degreeSection 𝒮 1 ⟨q, hq⟩)).1 x =
      HomogeneousLocalization.val
          (((AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
            (Away.mk 𝒮 hq 1 p (by simpa using hp))).1 x) *
        ((O1 𝒮).presheaf.map
          (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
          (degreeSection 𝒮 1 ⟨q, hq⟩)).1 x := rfl
  have hval : HomogeneousLocalization.val
      (((AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
        (Away.mk 𝒮 hq 1 p (by simpa using hp))).1 x) =
      Localization.mk p ⟨q ^ 1, _⟩ := rfl
  rw [key p hp, hR, hval, key q hq, Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp; ring))

section Semilinear

open DCAG.AlgebraicGeometry.PullbackUnit

variable {X Y : Scheme.{u}}

/-- A section pulled back, in the `Γ` spelling. -/
noncomputable def pbSec (f : X ⟶ Y) (M : Y.Modules) (T : Y.Opens) (s : Γ(M, T)) :
    Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ T) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app T s

/-- **The unit of the pullback--pushforward adjunction is semilinear on sections.** The module
structure of a pushforward is restriction of scalars along
`AlgebraicGeometry.Scheme.Hom.app`, so this is
`AlgebraicGeometry.Scheme.Modules.Hom.app_smul` at the unit. -/
theorem pbSec_smul (f : X ⟶ Y) (M : Y.Modules) (T : Y.Opens) (r : Γ(Y, T)) (s : Γ(M, T)) :
    pbSec f M T (r • s) = f.app T r • pbSec f M T s :=
  Scheme.Modules.Hom.app_smul _ r s

end Semilinear

end DCAG.TwistPullbackRatio

end
