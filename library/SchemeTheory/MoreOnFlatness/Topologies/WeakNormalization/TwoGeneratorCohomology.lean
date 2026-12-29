/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/WeakNormalization/TwoGeneratorCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Classes
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import SchemeTheory.Divisors.ProjRegrading
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.NoetherianModel
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.Construction
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import SchemeTheory.CohomologyOfSchemes.ProjectiveSpectrum.NoetherianModelClauses
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.TargetCover
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.LinearAlgebra.Basis.Basic
public import Preliminaries.CohomologyOfSheaves.Locality.DegreeZeroSections

/-!
# Functions and cohomology on the two-generator almost blowup square

Let `f₁, f₂` be elements of a commutative ring `A`. The two-generator almost blowup square of
[Stacks, Tag 0EVH] has base `X = Spec A` and modification
`b : X' = Proj (A[T₀,T₁]/(f₂T₀-f₁T₁)) ⟶ X`. This file proves the first two assertions of
[Stacks, Tag 0EVJ] for it:

* the higher cohomology of `𝒪_{X'}` vanishes;
* `Γ(X, 𝒪_X) ⟶ Γ(X', 𝒪_{X'})` is surjective.

The third, that the kernel of that map is an ideal of square zero, is
`DCAG.AlmostBlowUp.modificationToBase_ker_sq_eq_bot` in
`StacksFrontier/AlgebraicGeometry/Topologies/WeakNormalization/TwoGeneratorKernel.lean`. Together
the three carry Tag 0EVJ.

## Main results

* `DCAG.AlmostBlowUp.isZero_hgroup_unit_of_two_affine_cover`: **Mayer--Vietoris vanishing** for
  a scheme covered by two affine opens with affine intersection whose Čech `H¹` vanishes.

## Implementation notes

**The route is the two-chart Čech computation, not base change from `Z[f₁,f₂]`.** The source
proves the universal case over the polynomial ring `Z[f₁,f₂]`, where `X'` is an effective Cartier
divisor in `P¹_X` cut out by `f₂T₀ - f₁T₁`, and then transports the conclusion to an arbitrary
base by cohomology and base change ([Stacks, Tags 0E7F, 0E7G, 0E7I]). That detour exists because
the resolution `0 → 𝒪(-1) → 𝒪 → 𝒪_{X'} → 0` on `P¹_X` is exact on the left only when
`f₂T₀ - f₁T₁` is a nonzerodivisor, which fails for a general `A` — for `f₁ = f₂ = 0` the map
`𝒪(-1) → 𝒪` is zero.

Over an arbitrary base both assertions are instead immediate from the two standard charts, and
that is what is done here. On `D₊(T₀)` the coordinate is `T₁/T₀` and on `D₊(T₁)` it is `T₀/T₁`,
and the overlap `D₊(T₀T₁)` is generated additively by the two charts because a binary form of
degree `2n` is divisible monomialwise by `T₁ⁿ` or by `T₀ⁿ`. The kernel computation is the glueing
lemma `DCAG.AlmostBlowUp.exists_const_of_relationForm_mem`. Nothing here needs cohomology and
base change, properness, finite presentation, or the universal case; the inputs are Serre
vanishing on an affine open ([Stacks, Tag 01XB]), the Mayer--Vietoris sequence ([Stacks, Tag
01EB]) and polynomial algebra.

**The chart value, not the restriction.** `DCAG.AlmostBlowUp.chartEval` reads a global function
through `AlgebraicGeometry.Proj.awayι`, the chart inclusion as a morphism out of a spectrum,
rather than through the restriction map to `D₊(Tᵢ)`. That is the spelling for which
`DCAG.AlmostBlowUp.awayι_comp_modificationToBase` and
`AlgebraicGeometry.Proj.SpecMap_awayMap_awayι` apply with no transport, and it is what makes the
comparison with the chart structure map `DCAG.AlmostBlowUp.chartAwayMap` a one-line
consequence of `AlgebraicGeometry.Scheme.ΓSpecIso_naturality`.

**Mayer--Vietoris is run on an abstract scheme.** The elaborated terms of `Proj` of the
modification grading are large enough that the diagram chase does not fit in the default
heartbeat budget when written out at that scheme; it is therefore stated and proved for an
arbitrary `X`, `U`, `V` as `isZero_hgroup_unit_of_two_affine_cover` and applied once.

## References

* [Stacks Project, Tag 0EVJ](https://stacks.math.columbia.edu/tag/0EVJ)
* [Stacks Project, Tag 0EVH](https://stacks.math.columbia.edu/tag/0EVH)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open TopologicalSpace Opposite
open DCAG.Cohomology DCAG.Cohomology.AmbientMayerVietoris

namespace DCAG.AlmostBlowUp

universe u

variable (A : Type u) [CommRing A] (f₁ f₂ : A)

/-! ### Higher cohomology of the structure sheaf -/

/-- **Mayer--Vietoris vanishing for a cover by two affine opens with affine intersection.** If a
scheme `X` is the union of two affine opens `U` and `V` whose intersection is affine, and if every
function on `U ⊓ V` is a sum of one restricted from `U` and one restricted from `V`, then the
higher cohomology of `𝒪_X` vanishes.

The glueing hypothesis is the vanishing of the Čech `H¹` of the cover `{U, V}`; everything else is
Serre vanishing on the three affines. In degree at least two the class on `U ⊓ V` produced by
Mayer--Vietoris already vanishes, so the hypothesis is used only in degree one. -/
theorem isZero_hgroup_unit_of_two_affine_cover (X : Scheme.{u}) (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤)
    (hglue : ∀ s : Γ(X, U ⊓ V), ∃ (s₀ : Γ(X, U)) (s₁ : Γ(X, V)),
      (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom s₀
        - (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom s₁ = s)
    (p : ℕ) (hp : 0 < p) :
    IsZero (Hgroup X.ringCatSheaf ⊤ p (SheafOfModules.unit X.ringCatSheaf)) := by
  have hbr : ∀ {W W' : X.Opens} (h : W ≤ W') (z : Γ(X, W')),
      ((secRestrict X.ringCatSheaf h).app (SheafOfModules.unit X.ringCatSheaf)).hom z
        = (X.presheaf.map (homOfLE h).op).hom z := fun _ _ => rfl
  have hvan : ∀ {W : X.Opens}, IsAffineOpen W → ∀ (n : ℕ)
      (x : Hgroup X.ringCatSheaf W (n + 1) (SheafOfModules.unit X.ringCatSheaf)), x = 0 :=
    fun {W} hW n x => @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero
      (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X _ W hW (n + 1) n.succ_pos)) _ _
  have hzero : ∀ x : (Hgroup X.ringCatSheaf ⊤ p (SheafOfModules.unit X.ringCatSheaf) : Type u),
      x = 0 := by
    intro x
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hxU := hvan hU q (Hrestrict X.ringCatSheaf (le_top (a := U)) (q + 1)
      (SheafOfModules.unit X.ringCatSheaf) x)
    have hxV := hvan hV q (Hrestrict X.ringCatSheaf (le_top (a := V)) (q + 1)
      (SheafOfModules.unit X.ringCatSheaf) x)
    obtain ⟨θ, hθ⟩ := exists_ambientDelta_eq X.ringCatSheaf U V
      (SheafOfModules.unit X.ringCatSheaf) ⊤ le_top le_top hcover q x hxU hxV
    rcases q with _ | q'
    · obtain ⟨s₀, s₁, hs⟩ := hglue ((HzeroIso X.ringCatSheaf (U ⊓ V)).hom.app
        (SheafOfModules.unit X.ringCatSheaf) θ)
      obtain ⟨a, ha⟩ :=
        (bijective_Hzero X.ringCatSheaf U (SheafOfModules.unit X.ringCatSheaf)).2 s₀
      obtain ⟨b, hb⟩ :=
        (bijective_Hzero X.ringCatSheaf V (SheafOfModules.unit X.ringCatSheaf)).2 s₁
      have key : θ = Hrestrict X.ringCatSheaf inf_le_left 0
            (SheafOfModules.unit X.ringCatSheaf) a
          - Hrestrict X.ringCatSheaf inf_le_right 0
            (SheafOfModules.unit X.ringCatSheaf) b := by
        refine (bijective_Hzero X.ringCatSheaf (U ⊓ V)
          (SheafOfModules.unit X.ringCatSheaf)).1 ?_
        rw [map_sub, Hzero_Hrestrict, Hzero_Hrestrict, ha, hb, hbr, hbr]
        exact hs.symm
      rw [← hθ, key, ambientDelta_restrict_sub]
    · rw [← hθ, hvan hUV q' θ, map_zero]
  have : Subsingleton (Hgroup X.ringCatSheaf ⊤ p (SheafOfModules.unit X.ringCatSheaf)) :=
    ⟨fun a b => by rw [hzero a, hzero b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

end DCAG.AlmostBlowUp

end
