/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/JacobianParametrization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVarietyEquivalentDefinitions
public import SchemeTheory.GroupoidSchemes.OverField.Separated
public import SchemeTheory.GroupoidSchemes.Subgroups.Separation
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FamilyOfRationalPoints
public import SchemeTheory.Varieties.PicardScheme.Jacobian.RepresentedPicardZero
public import Preliminaries.CohomologyOfSheaves.PicardScheme.Jacobian.RiemannRochEffective
public import SchemeTheory.PicardSchemesOfCurves.HilbertAbelMapDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChart

/-!
# The Abel morphism from a fibre power of a curve

Let `f : X ⟶ S` be a proper smooth relative curve with a section `σ`. On `X ×_S X^n` the
divisor `Γ_{pr₁} + ⋯ + Γ_{prₙ} - n σ` has degree zero on every fibre; rigidified along `σ` its
class lies in `Pic⁰_{X/S,σ}(X^n)`, so a group scheme `A` representing `Pic⁰_{X/S,σ}` receives
the Abel morphism `X^n ⟶ A`. Over an algebraically closed field and for `n` the genus this
morphism hits every rational point of `A`.

## Main definitions

* `DCAG.RigidifiedPicard.abelPowerClass`: the rigidified class of the divisor above.
* `DCAG.RigidifiedPicard.abelPowerHom`: the Abel morphism `X^n ⟶ A`.

## Main results

* `DCAG.RigidifiedPicard.isProper_fibrePower_hom`: fibre powers of proper schemes are proper.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.RigidifiedPicard

/-- Pullback of Picard classes along `g` preserves subtraction. -/
theorem schemePullbackClass_sub' {Y Z : Scheme.{u}} (g : Y ⟶ Z) (a b : DCAG.Picard.ofScheme Z) :
    DCAG.Picard.schemePullbackClass g (a - b) =
      DCAG.Picard.schemePullbackClass g a - DCAG.Picard.schemePullbackClass g b :=
  map_sub (DCAG.Picard.schemePullbackClassHom g) a b

/-- Pullback of Picard classes along `g` preserves zero. -/
private theorem schemePullbackClass_zero_aux {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    DCAG.Picard.schemePullbackClass g (0 : DCAG.Picard.ofScheme Z) = 0 :=
  map_zero (DCAG.Picard.schemePullbackClassHom g)

/-- A Picard class pulled back from the base `T` has degree zero on every fibre of `π`. -/
theorem relativeInvertibleDegreeHomAt_schemePullbackClass_self {Y T : Scheme.{u}} (π : Y ⟶ T)
    [IsProper π] (hdim : ∀ t : T, topologicalKrullDim ↥(π.fiber t) ≤ 1) (t : T)
    (c : DCAG.Picard.ofScheme T) :
    relativeInvertibleDegreeHomAt π hdim t (DCAG.Picard.schemePullbackClass π c) = 0 := by
  rw [relativeInvertibleDegreeHomAt_apply, DCAG.Picard.schemePullbackClass_comp]
  have hc : π.fiberι t ≫ π = π.fiberToSpecResidueField t ≫ T.fromSpecResidueField t :=
    pullback.condition
  rw [hc, ← DCAG.Picard.schemePullbackClass_comp,
    eq_zero_of_subsingleton (DCAG.Picard.schemePullbackClass (T.fromSpecResidueField t) c),
    schemePullbackClass_zero_aux]
  exact map_zero _

section Classes

variable {X S : Scheme.{u}} (f : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The section `σ`, as a relative point `T ⟶ X` of an `S`-scheme `T`. -/
abbrev sectionPoint (T : Over S) : T ⟶ Over.mk f :=
  Over.homMk (T.hom ≫ σ) (by simp [hσ])

variable [IsProper f] [LocallyOfFiniteType f]
  (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1)

/-- Normalizing a class along the section `σ` does not change its degree on any fibre. -/
theorem relativeInvertibleDegreeHomAt_normalize (T : Over S) (c : DCAG.Picard.ofScheme (bc f T))
    (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
        (normalize f σ hσ T c) =
      relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
        c := by
  rw [normalize, map_sub, relativeInvertibleDegreeHomAt_schemePullbackClass_self, sub_zero]

end Classes

/-! ### The Abel morphism from a fibre power -/

section Abel

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The structure morphism of `Over.mk f` is smooth of relative dimension `1`. -/
instance smoothOfRelativeDimension_overMk : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 f)

/-- The structure morphism of `Over.mk f` is separated. -/
instance isSeparated_overMk : IsSeparated (Over.mk f).hom :=
  inferInstanceAs (IsSeparated f)

/-- The fibre power `X^n = X ×_S ⋯ ×_S X`. -/
abbrev fibrePower (n : ℕ) : Over S := ∏ᶜ fun _ : Fin n => Over.mk f

/-- **The Abel class of the fibre power**: the rigidified class of
`𝒪(Γ_{pr₁} + ⋯ + Γ_{prₙ}) ⊗ 𝒪(n · σ)⁻¹` on `X ×_S X^n`. -/
def abelPowerClass (n : ℕ) : DCAG.Picard.ofScheme (bc f (fibrePower f n)) :=
  normalize f σ hσ (fibrePower f n)
    (DCAG.Hilbert.abelClass (DCAG.Hilbert.familyOfPoints (Over.mk f) (fibrePower f n)
        fun i => Pi.π (fun _ : Fin n => Over.mk f) i) -
      DCAG.Hilbert.abelClass (DCAG.Hilbert.familyOfPoints (Over.mk f) (fibrePower f n)
        fun _ : Fin n => sectionPoint f σ hσ (fibrePower f n)))

include hdim in
/-- The Abel class `𝒪(Γ_{x₁} + ⋯ + Γ_{xₙ})` of `n` relative points has degree `n` on every
fibre. -/
theorem relativeInvertibleDegreeHomAt_abelClass_familyOfPoints (T : Over S) {n : ℕ}
    (x : Fin n → (T ⟶ Over.mk f)) (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
      (DCAG.Hilbert.abelClass (DCAG.Hilbert.familyOfPoints (Over.mk f) T x)) = n := by
  have : IsProper ((Over.pullback T.hom).obj (Over.mk f)).hom := isProper_bcProj f T
  exact @DCAG.Hilbert.relativeInvertibleDegreeHomAt_abelClass S (Over.mk f)
    (smoothOfRelativeDimension_overMk f) n T (DCAG.Hilbert.familyOfPoints (Over.mk f) T x) this
    (topologicalKrullDim_fiber_bcProj_le f hdim T) t

/-- The Abel class of the fibre power is rigidified along `σ`. -/
theorem abelPowerClass_mem_group (n : ℕ) :
    (smallEquiv (bc f (fibrePower f n))).symm (abelPowerClass f σ hσ n) ∈
      group f σ hσ (fibrePower f n) := by
  rw [mem_group_iff, AddEquiv.apply_symm_apply, abelPowerClass, normalize,
    schemePullbackClass_sub', schemePullbackClass_bcSection_bcProj, sub_self]

/-- The Abel class of the fibre power has degree zero on every fibre. -/
theorem abelPowerClass_mem_groupZero (n : ℕ) :
    (⟨_, abelPowerClass_mem_group f σ hσ n⟩ : group f σ hσ (fibrePower f n)) ∈
      groupZero f hdim σ hσ (fibrePower f n) := by
  rw [mem_groupZero_iff]
  intro t
  rw [degree_apply]
  change relativeInvertibleDegreeHomAt _ _ t
    ((smallEquiv (bc f (fibrePower f n)))
      ((smallEquiv (bc f (fibrePower f n))).symm (abelPowerClass f σ hσ n))) = 0
  rw [AddEquiv.apply_symm_apply, abelPowerClass,
    relativeInvertibleDegreeHomAt_normalize f σ hσ hdim, map_sub,
    relativeInvertibleDegreeHomAt_abelClass_familyOfPoints f hdim,
    relativeInvertibleDegreeHomAt_abelClass_familyOfPoints f hdim, sub_self]

omit [IsProper f] [SmoothOfRelativeDimension 1 f] in
/-- The section point is compatible with morphisms of `S`-schemes: `y ≫ σ_T = σ_{T'}`. -/
theorem comp_sectionPoint {T' T : Over S} (y : T' ⟶ T) :
    y ≫ sectionPoint f σ hσ T = sectionPoint f σ hσ T' := by
  ext
  simp [Over.w_assoc y]

/-- Base change of the Abel class of `n` relative points along `g` is the Abel class of the
composed points. -/
private theorem schemePullbackClass_abelClass_familyOfPoints {T' T : Over S} (g : T' ⟶ T) {n : ℕ}
    (x : Fin n → (T ⟶ Over.mk f)) :
    DCAG.Picard.schemePullbackClass (bcMap f g)
        (DCAG.Hilbert.abelClass (DCAG.Hilbert.familyOfPoints (Over.mk f) T x)) =
      DCAG.Hilbert.abelClass (DCAG.Hilbert.familyOfPoints (Over.mk f) T' fun i => g ≫ x i) := by
  have := DCAG.Hilbert.abelClass_baseChange g (DCAG.Hilbert.familyOfPoints (Over.mk f) T x)
  rwa [DCAG.Hilbert.baseChange_familyOfPoints] at this

/-- **The Abel class at a point with trivial Picard group.** If the Picard group of `T` is
trivial, the pullback of the Abel class along `y = (x₁, …, xₙ) : T ⟶ X^n` is
`[𝒪(Γ_{x₁} + ⋯ + Γ_{xₙ})] - [𝒪(n · σ_T)]`. -/
theorem schemePullbackClass_bcMap_abelPowerClass {T : Over S} [Subsingleton T.left]
    [Nonempty T.left] (n : ℕ) (y : T ⟶ fibrePower f n) :
    DCAG.Picard.schemePullbackClass (bcMap f y) (abelPowerClass f σ hσ n) =
      DCAG.Hilbert.abelClass (DCAG.Hilbert.familyOfPoints (Over.mk f) T
          fun i => y ≫ Pi.π (fun _ : Fin n => Over.mk f) i) -
        DCAG.Hilbert.abelClass (DCAG.Hilbert.familyOfPoints (Over.mk f) T
          fun _ : Fin n => sectionPoint f σ hσ T) := by
  rw [abelPowerClass, normalize, schemePullbackClass_sub', schemePullbackClass_sub',
    schemePullbackClass_bcProj_natural,
    eq_zero_of_subsingleton (DCAG.Picard.schemePullbackClass y.left _),
    schemePullbackClass_zero_aux, sub_zero]
  have h1 := schemePullbackClass_abelClass_familyOfPoints f y
    fun i => Pi.π (fun _ : Fin n => Over.mk f) i
  have h2 := schemePullbackClass_abelClass_familyOfPoints f y
    fun _ : Fin n => sectionPoint f σ hσ (fibrePower f n)
  simp only [comp_sectionPoint] at h2
  exact congrArg₂ (· - ·) h1 h2

end Abel

/-! ### The fibre power -/

/-- The fibre power of a proper `S`-scheme is proper over `S`. -/
theorem isProper_fibrePower_hom {S : Scheme.{u}} (Y : Over S) [IsProper Y.hom] (n : ℕ) :
    IsProper (∏ᶜ fun _ : Fin n => Y).hom := by
  induction n with
  | zero =>
    have := DCAG.Scheme.isIso_fibrePower_zero_hom Y
    infer_instance
  | succ n ih =>
    have h : (∏ᶜ fun _ : Fin (n + 1) => Y).hom = (DCAG.Scheme.fibrePowerSuccIso Y n).hom.left ≫
        ((∏ᶜ fun _ : Fin n => Y) ⨯ Y).hom := (Over.w _).symm
    have : IsIso (DCAG.Scheme.fibrePowerSuccIso Y n).hom.left := (Over.forget S).map_isIso _
    rw [h, DCAG.Scheme.prod_hom_eq]
    infer_instance

/-! ### Over an algebraically closed field -/

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
  [IsProper f] [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s : Spec (.of K), topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
  {A : Grp (Over (Spec (.of K)))} (e : CategoryTheory.yonedaGrp.obj A ≅ functorZero f hdim σ hσ)

/-- **The Abel morphism `X^n ⟶ A`**: the morphism classifying the Abel class of the fibre
power. On a rational point `(x₁, …, xₙ)` it is the class of `𝒪(x₁ + ⋯ + xₙ - n σ)`. -/
def abelPowerHom (n : ℕ) : fibrePower f n ⟶ A.X :=
  classifyingHom f hdim σ hσ e _ (abelPowerClass_mem_groupZero f hdim σ hσ n)

end AlgClosed

end DCAG.RigidifiedPicard
