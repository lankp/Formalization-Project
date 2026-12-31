/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/InvertibleSheafPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.ZeroSchemeIdealSheaf
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The pullback of the invertible sheaf of a divisor

Let `f : X ⟶ Y` be a morphism of schemes and `D` an effective Cartier divisor on `Y` whose inverse
image is an effective Cartier divisor on `X`. Then `f^* 𝒪_Y(D) ≅ 𝒪_X(f⁻¹D)`, and the pullback of the
canonical section is the canonical section.

## Main definitions

* `DCAG.Divisors.invertibleSheafPullbackIso`: the isomorphism `f^* 𝒪_Y(D) ≅ 𝒪_X(f⁻¹D)`.

## Main results

* `DCAG.Divisors.zeroScheme_pullbackCanonicalSection`
* `DCAG.Divisors.isRegularSection_pullbackCanonicalSection`
* `DCAG.Divisors.exists_invertibleSheafPullbackIso`

## References

* [Stacks Project, Tag 0C4U](https://stacks.math.columbia.edu/tag/0C4U)
* [Stacks Project, Tag 01WV](https://stacks.math.columbia.edu/tag/01WV)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
* [Stacks Project, Tag 0B6Y](https://stacks.math.columbia.edu/tag/0B6Y)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-- The section of a module given by its value on the whole scheme. -/
def sectionsOfTop (M : X.Modules) (x : Γ(M, (⊤ : X.Opens))) : M.sections :=
  M.val.sectionsMk (fun U ↦ M.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op x)
    fun {U V} g ↦
      (M.val.map_comp_apply (homOfLE (le_top : U.unop ≤ ⊤)).op g x).symm.trans
        (congrArg (fun h : op (⊤ : X.Opens) ⟶ V ↦ (M.val.map h) x) (Subsingleton.elim _ _))

/-- The value of `sectionsOfTop M x` on an open is the restriction of `x`. -/
theorem sectionsOfTop_eval (M : X.Modules) (x : Γ(M, (⊤ : X.Opens))) (U : X.Opens) :
    (sectionsOfTop M x).eval (op U) = M.presheaf.map (homOfLE le_top).op x := rfl

/-- The value of `sectionsOfTop M x` on the whole scheme is `x`. -/
theorem sectionsOfTop_eval_top (M : X.Modules) (x : Γ(M, (⊤ : X.Opens))) :
    (sectionsOfTop M x).eval (op ⊤) = x :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (op ⊤)) x

variable {Y : Scheme.{u}} (f : X ⟶ Y) (D : Y.IdealSheafData) [IsEffectiveCartierDivisor D]

/-- The pullback of the canonical section of `𝒪_Y(D)`. -/
def pullbackCanonicalSection :
    Γ((Scheme.Modules.pullback f).obj (invertibleSheaf' D), (⊤ : X.Opens)) :=
  pullbackGlobalSections f (invertibleSheaf' D) ((canonicalSection' D).eval (op ⊤))

/-- The pullback of `𝒪_Y(D)` is invertible. -/
instance isInvertible_pullback_invertibleSheaf :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj (invertibleSheaf' D)) :=
  haveI := isTensorInvertible_invertibleSheaf D
  (DCAG.Modules.isInvertible_pullback f (invertibleSheaf' D))

/-- The zero scheme of the pullback of the canonical section is `f⁻¹D`. -/
theorem zeroScheme_pullbackCanonicalSection :
    zeroScheme X ((Scheme.Modules.pullback f).obj (invertibleSheaf' D))
        (pullbackCanonicalSection f D) = D.comap f :=
  (zeroScheme_pullback f (invertibleSheaf' D) ((canonicalSection' D).eval (op ⊤))).trans
    (congrArg (fun I : Y.IdealSheafData ↦ I.comap f) (zeroScheme_canonicalSection D))

variable [IsPullbackDefined f D]

omit [IsPullbackDefined f D] in
/-- The statement of `zeroScheme_pullbackCanonicalSection` for the section given by `sectionsOfTop`.
-/
theorem zeroScheme_sectionsOfTop_pullbackCanonicalSection :
    zeroScheme X ((Scheme.Modules.pullback f).obj (invertibleSheaf' D))
        ((sectionsOfTop ((Scheme.Modules.pullback f).obj (invertibleSheaf' D))
          (pullbackCanonicalSection f D)).eval (op ⊤)) = D.comap f := by
  rw [sectionsOfTop_eval_top]
  exact zeroScheme_pullbackCanonicalSection f D

/-- If `f⁻¹D` is an effective Cartier divisor, then the pullback of the canonical section is
regular. -/
theorem isRegularSection_pullbackCanonicalSection :
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property
      (sectionsOfTop ((Scheme.Modules.pullback f).obj (invertibleSheaf' D))
        (pullbackCanonicalSection f D)) :=
  (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X
      ((Scheme.Modules.pullback f).obj (invertibleSheaf' D)) _).1
    (Eq.mpr (congrArg IsEffectiveCartierDivisor
      (zeroScheme_sectionsOfTop_pullbackCanonicalSection f D)) inferInstance)

/-- An isomorphism with the invertible sheaf of a divisor that preserves the sections gives one for
an equal divisor. -/
private theorem exists_invertibleSheafIso_of_eq {M : X.Modules} {E E' : X.IdealSheafData}
    (h : E = E') (x : Γ(M, (⊤ : X.Opens)))
    (p : ∃ e : M ≅ invertibleSheaf' E,
      Scheme.Modules.Hom.app e.hom ⊤ x = (canonicalSection' E).val (op ⊤)) :
    ∃ e : M ≅ invertibleSheaf' E',
      Scheme.Modules.Hom.app e.hom ⊤ x = (canonicalSection' E').val (op ⊤) := by
  cases h
  exact p

/-- There is an isomorphism `f^* 𝒪_Y(D) ≅ 𝒪_X(f⁻¹D)` that maps the pullback of the canonical section
to the canonical section. -/
theorem exists_invertibleSheafPullbackIso :
    ∃ e : (Scheme.Modules.pullback f).obj (invertibleSheaf' D) ≅ invertibleSheaf' (D.comap f),
      Scheme.Modules.Hom.app e.hom ⊤ (pullbackCanonicalSection f D) =
        (canonicalSection' (D.comap f)).val (op ⊤) := by
  have hreg := isRegularSection_pullbackCanonicalSection f D
  refine exists_invertibleSheafIso_of_eq
    (zeroScheme_sectionsOfTop_pullbackCanonicalSection f D)
    (pullbackCanonicalSection f D) ?_
  exact ⟨invertibleSheafIsoZeroSchemeOfIsRegularSection _ _ hreg, by
    simpa only [sectionsOfTop_eval_top] using
      invertibleSheafIsoZeroSchemeOfIsRegularSection_section _ _ hreg⟩

/-- The isomorphism `f^* 𝒪_Y(D) ≅ 𝒪_X(f⁻¹D)`. -/
@[stacks 0C4U "associated sheaf"]
def invertibleSheafPullbackIso :
    (Scheme.Modules.pullback f).obj (invertibleSheaf' D) ≅ invertibleSheaf' (D.comap f) :=
  Classical.choose (exists_invertibleSheafPullbackIso f D)

end DCAG.Divisors

end
