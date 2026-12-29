/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.Divisors.FiniteTrivialize.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The norm of an invertible module along a finite morphism

Let `f : X ⟶ Y` be a finite morphism of schemes carrying a norm `N` on functions
(`DCAG.Norm.MorphismNormMap`, Tag 0BD1), and let `L` be an invertible `𝒪_X`-module. Cover `Y`
by opens `V` over which `L` becomes trivial on `f⁻¹V`, choose a generating section `s_V` of `L`
on each `f⁻¹V`, and write `s_V = u_{VW} s_W` on an overlap. The units `N(u_{VW})` satisfy the
cocycle condition because a norm is multiplicative, so they glue an invertible `𝒪_Y`-module:
this is `DCAG.Divisors.normInvertible`, the norm of `L`, and this file constructs it together
with the action of the norm on local generators, which is what pins it down.

## Main definitions

* `DCAG.Divisors.HasTrivializingTargetCover`: `Y` is covered by opens `V` over which `L` is
  trivial on `f⁻¹V`.
* `DCAG.Divisors.NormChart`: a target open over which `L` is trivialized upstairs.

## Implementation notes

The construction takes a `DCAG.Norm.MorphismNormMap` — a multiplicative map on sections,
compatible with restriction and preserving pointwise vanishing — rather than a
`DCAG.Norm.MorphismNorm` of a specified degree `d`; the degree law `N(f^# g) = g ^ d` is not
used. Nor is `L` assumed invertible: the existence of the trivializing cover of the target, which
for an invertible `L` and finite `f` is `DCAG.Divisors.hasTrivializingTargetCover_of_isFinite`,
is taken as the hypothesis `DCAG.Divisors.HasTrivializingTargetCover`.

The index set of the cover is `NormChart f L`, the *subtype* of target opens admitting a
trivialization upstairs, rather than an abstractly chosen family: the chart data then carry
their own trivialization, the covering property is exactly `HasTrivializingTargetCover`, and no
choice of indexing has to be threaded through the construction. The trivialization of a chart
is turned into a generating section of `L` on the inverse image by `generatorOfIso`, and then
read back across the open immersion `(f ⁻¹ᵁ U).ι` with
`AlgebraicGeometry.Scheme.Modules.restrictAppIso`; this is `normChartSourceGenerator`, the only
place where the open-subscheme presentation of the sections is used.

The gluing is `DCAG.SheafOfModules.UnitTransitionCocycle`, which supplies both the sheaf
condition and the invertibility of the glued module.

A caution on orientation: `normTransitionCocycle`'s transition from chart `i` to chart `j` is
the norm of the ratio of the `j`-th generator to the `i`-th, which is the opposite order to the
one the cocycle field reads, and the cocycle law therefore closes with a `mul_comm`. The section
rings are commutative, so this costs nothing, but the order matters when matching the
coordinates of `normGenerator` against `sectionsSubmodule`'s compatibility condition.

## References

* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
* [Stacks Project, Tag 0BUT](https://stacks.math.columbia.edu/tag/0BUT)
* [Stacks Project, Tag 0BD1](https://stacks.math.columbia.edu/tag/0BD1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.Divisors

open DCAG.Norm (MorphismNormMap IsDeterminantNorm)

variable {X Y : Scheme.{u}}

/-! ### Charts -/

/-- A target open over which `L` becomes trivial on the inverse image, together with the
trivialization. -/
def NormChart (f : X ⟶ Y) (L : X.Modules) :=
  {U : Y.Opens //
    Nonempty (L.restrict (f ⁻¹ᵁ U).ι ≅ _root_.SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)}

/-- **The conclusion of Stacks Tag 0BUT**, as a hypothesis: every point of the target has an
open neighbourhood over which `L` becomes trivial on the inverse image. For a finite morphism
and an invertible `L` this holds, and that is Tag 0BUT. -/
def HasTrivializingTargetCover (f : X ⟶ Y) (L : X.Modules) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    Nonempty (L.restrict (f ⁻¹ᵁ U).ι ≅ _root_.SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)

/-- The chart trivialization, read as a generating section of the restricted module on the top
open of the inverse-image subscheme. -/
noncomputable def normChartGenerator (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    GeneratorSections (f ⁻¹ᵁ i.val).toScheme.toRingedSpace (L.restrict (f ⁻¹ᵁ i.val).ι) ⊤ :=
  generatorOfIso _ (Classical.choice i.property)

/-- The chart basis, read as a section of `L` over the image of the top open. -/
noncomputable def normChartSection (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    Γ(L, (f ⁻¹ᵁ i.val).ι ''ᵁ (⊤ : ((f ⁻¹ᵁ i.val).toScheme).Opens)) :=
  (L.restrictAppIso (f ⁻¹ᵁ i.val).ι ⊤).hom (normChartGenerator f L i).val

/-- The image of the top open of the inverse-image subscheme is the inverse-image open itself,
so the chart basis is a section over `f ⁻¹ᵁ U`. -/
noncomputable def normChartSectionOnPreimage (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    Γ(L, f ⁻¹ᵁ i.val) :=
  L.val.map (eqToHom (f ⁻¹ᵁ i.val).ι_image_top.symm).op (normChartSection f L i)

/-- The chart basis, read as a section of `L` on `f ⁻¹ᵁ U`, is a generator there. -/
noncomputable def normChartSourceGenerator (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    GeneratorSections X.toRingedSpace L (f ⁻¹ᵁ i.val) := by
  classical
  let B := f ⁻¹ᵁ i.val
  let g := normChartGenerator f L i
  refine ⟨normChartSectionOnPreimage f L i, ?_⟩
  intro V hV
  let e := opensRestrict B
  let W : B.toScheme.Opens := e.symm ⟨V, hV⟩
  have hImage : B.ι ''ᵁ W = V := congrArg Subtype.val (e.apply_symm_apply ⟨V, hV⟩)
  clear_value W
  revert hV
  subst V
  intro hV
  let eR := (B.ι.appIso W).commRingCatIsoToRingEquiv
  let eM := L.restrictAppIso B.ι W
  let xW := (L.restrict B.ι).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g.val
  have hsection : eM.hom xW =
      L.val.restrictₛₗ (homOfLE (B.ι.image_mono
        (leOfHom ((homOfLE (le_top : W ≤ ⊤)).op).unop))).op
        (normChartSection f L i) :=
    congrArg (fun q => q g.val)
      (Scheme.Modules.map_restrictAppIso_hom B.ι L ((homOfLE (le_top : W ≤ ⊤)).op))
  have hbij := g.property W le_top
  let sV : Γ(L, B.ι ''ᵁ W) := L.val.restrictₛₗ
    (homOfLE (B.ι.image_mono (leOfHom ((homOfLE (le_top : W ≤ ⊤)).op).unop))).op
    (normChartSection f L i)
  have hcomp (r : Γ(X, B.ι ''ᵁ W)) :
      eM.hom ((eR r) • xW) = (L.smul r).asHom (eM.hom xW) := by
    have hs := Scheme.Modules.smul_restrictAppIso_hom_apply B.ι L W (eR r) xW
    rwa [show (B.ι.appIso W).inv (eR r) = r from eR.symm_apply_apply r] at hs
  have hsection' : eM.hom xW = sV := by
    simpa [sV, normChartSectionOnPreimage] using hsection
  have hsV : L.val.restrictₛₗ (homOfLE hV).op (normChartSectionOnPreimage f L i) = sV :=
    (PresheafOfModules.map_comp_apply L.val (eqToHom B.ι_image_top.symm).op
        (homOfLE hV).op (normChartSection f L i)).symm.trans
      (PresheafOfModules.congr_map_apply L.val (Subsingleton.elim _ _) _)
  have hfun : (fun r : Γ(X, B.ι ''ᵁ W) => r • sV) =
      fun r => eM.hom ((eR r) • xW) := by
    funext r
    rw [← hsection']
    exact (hcomp r).symm
  have hb := (ConcreteCategory.bijective_of_isIso eM.hom).comp
    (hbij.comp eR.bijective)
  rw [hsV]
  exact hfun.symm ▸ hb

end DCAG.Divisors
