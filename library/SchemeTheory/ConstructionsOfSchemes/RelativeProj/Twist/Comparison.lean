/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# The map of twists of a graded ring map

Let `φ : 𝒜 → ℬ` be a graded ring map with `ℬ₊ ≤ 𝒜₊.map φ` and `r : Proj ℬ ⟶ Proj 𝒜` the
induced morphism.  For every integer `n` it induces `θ : r^*𝒪(n) ⟶ 𝒪(n)`, whose adjoint
`𝒪(n) ⟶ r_*𝒪(n)` sends `m / s` to `φ m / φ s`.

## Main definitions

* `DCAG.ProjTwistComparison.fibreMap`: the map of local rings at a point.
* `DCAG.ProjTwistComparison.sectionsMap`: the map of sections.
* `DCAG.ProjTwistComparison.pushforwardTwistMap`: the morphism `𝒪(n) ⟶ r_*𝒪(n)`.
* `DCAG.ProjTwistComparison.twistMap`: the morphism `θ`.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.ProjTwistComparison

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ)

/-- The map of local rings from the image of `y` to `y`, on the localizations of the regular
modules. -/
def fibreMap (y : ProjectiveSpectrum ℬ)
    (z : ModuleFiber (M := A) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y)) :
    ModuleFiber (M := B) ℬ y :=
  Localization.localRingHom
    (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal
    y.asHomogeneousIdeal.toIdeal φ.toRingHom rfl z

/-- The map `fibreMap φ hφ y` sends `m / s` to `φ m / φ s`. -/
@[simp] theorem fibreMap_mk (y : ProjectiveSpectrum ℬ) (m : A)
    (s : (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal.primeCompl) :
    fibreMap φ hφ y (LocalizedModule.mk m s) =
      LocalizedModule.mk (φ m) ⟨φ s, s.2⟩ :=
  Localization.localRingHom_mk ..

omit [GradedRing 𝒜] [GradedRing ℬ] in
/-- A graded ring map preserves the grading extended to `ℤ` by zero. -/
theorem map_mem_integerGrading {i : ℤ} {m : A} (hm : m ∈ integerGrading (S := A) 𝒜 i) :
    φ m ∈ integerGrading (S := B) ℬ i := by
  rcases le_or_gt 0 i with hi | hi
  · simp only [integerGrading, hi, reduceIte, mem_homogeneousSubmodule] at hm ⊢
    exact φ.map_mem hm
  · rw [integerGrading_neg _ _ hi, Submodule.mem_bot] at hm ⊢
    rw [hm, map_zero]

variable (n : ℤ)

/-- The map induced by `φ` on families of elements of the local rings, from an open of `Proj 𝒜` to
an open of `Proj ℬ` that maps into it. -/
def sectionFun (U : Opens (ProjectiveSpectrum.top 𝒜)) (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap φ hφ ⁻¹' U.1)
    (a : ∀ x : U, ModuleFiber (M := A) 𝒜 x.1) (y : V) : ModuleFiber (M := B) ℬ y.1 :=
  fibreMap φ hφ y.1 (a ⟨ProjectiveSpectrum.comapFun φ hφ y.1, hUV y.2⟩)

/-- The map `sectionFun` preserves the families that are locally fractions of degree `n`. -/
theorem locallyModuleFraction_sectionFun (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap φ hφ ⁻¹' U.1)
    (a : ∀ x : U, ModuleFiber (M := A) 𝒜 x.1)
    (ha : (locallyModuleFraction 𝒜 (twistGrading (S := A) 𝒜 n)).pred a) :
    (locallyModuleFraction ℬ (twistGrading (S := B) ℬ n)).pred
      (sectionFun φ hφ U V hUV a) := by
  rintro ⟨p, hpV⟩
  obtain ⟨W, hmemW, iWU, k, m, s, hm, hs, hns, hfrac⟩ :=
    ha ⟨ProjectiveSpectrum.comapFun φ hφ p, hUV hpV⟩
  exact ⟨W.comap (ProjectiveSpectrum.comap φ hφ) ⊓ V, ⟨hmemW, hpV⟩, Opens.infLERight _ _,
    k, φ m, φ s, map_mem_integerGrading φ hm, φ.map_mem hs,
    fun y hmem ↦ hns ⟨_, y.2.1⟩ hmem,
    fun y ↦ (congrArg (fibreMap φ hφ y.1) (hfrac ⟨_, y.2.1⟩)).trans
      (fibreMap_mk φ hφ y.1 m ⟨s, hns ⟨_, y.2.1⟩⟩)⟩

/-- The map from the sections of `𝒪(n)` over `U` to those over the inverse image of `U`. -/
def sectionsMap (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    moduleSections 𝒜 (twistGrading (S := A) 𝒜 n) U →
      moduleSections ℬ (twistGrading (S := B) ℬ n)
        (U.comap (ProjectiveSpectrum.comap φ hφ)) :=
  fun a ↦ ⟨sectionFun φ hφ U _ Set.Subset.rfl a.1,
    locallyModuleFraction_sectionFun φ hφ n U _ Set.Subset.rfl a.1 a.2⟩

/-- The value of `sectionsMap φ hφ n U a` at `y` is the image of the value of `a` at the image of
`y`. -/
@[simp] theorem sectionsMap_apply (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a : moduleSections 𝒜 (twistGrading (S := A) 𝒜 n) U)
    (y : U.comap (ProjectiveSpectrum.comap φ hφ)) :
    (sectionsMap φ hφ n U a).1 y = fibreMap φ hφ y.1 (a.1 ⟨_, y.2⟩) := rfl

/-- The map `fibreMap φ hφ y` is semilinear over the map of local rings. -/
theorem fibreMap_smul (y : ProjectiveSpectrum ℬ)
    (u : Localization
      (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal.primeCompl)
    (z : ModuleFiber (M := A) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y)) :
    fibreMap φ hφ y (u • z) =
      Localization.localRingHom
        (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal
        y.asHomogeneousIdeal.toIdeal φ.toRingHom rfl u • fibreMap φ hφ y z :=
  map_mul (Localization.localRingHom _ _ φ.toRingHom rfl) u z

/-- The map `fibreMap φ hφ y` is semilinear over the map of structure sheaves, for the action of
sections `c` of `𝒪` over `U`. -/
theorem fibreMap_val_smul (U : Opens (ProjectiveSpectrum.top 𝒜))
    (c : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U))
    (y : U.comap (ProjectiveSpectrum.comap φ hφ))
    (z : ModuleFiber (M := A) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y.1)) :
    fibreMap φ hφ y.1 (HomogeneousLocalization.val
        (c.1 (⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩ : U)) • z) =
      HomogeneousLocalization.val
        (HomogeneousLocalization.localRingHom φ
          (ProjectiveSpectrum.comapFun φ hφ y.1).asHomogeneousIdeal.toIdeal
          y.1.asHomogeneousIdeal.toIdeal rfl
          (c.1 (⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩ : U))) • fibreMap φ hφ y.1 z := by
  rw [fibreMap_smul]
  exact congrArg (· • fibreMap φ hφ y.1 z) (HomogeneousLocalization.val_localRingHom
    (c.1 (⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩ : U))).symm

/-- The morphism `𝒪(n) ⟶ r_*𝒪(n)`, for `r = AlgebraicGeometry.Proj.map φ`. -/
def pushforwardTwistMap :
    twistingSheaf 𝒜 n ⟶
      (AlgebraicGeometry.Scheme.Modules.pushforward
        (AlgebraicGeometry.Proj.map φ hφ)).obj (twistingSheaf ℬ n) := by
  letI : ∀ U, Module
      (((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj U)
      ((modulePresheaf 𝒜 (twistGrading (S := A) 𝒜 n)).obj U) :=
    fun U ↦ modulePresheafModule 𝒜 _ U
  letI : ∀ U, Module
      (((ProjectiveSpectrum.Proj.structureSheaf ℬ).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj U)
      ((modulePresheaf ℬ (twistGrading (S := B) ℬ n)).obj U) :=
    fun U ↦ modulePresheafModule ℬ _ U
  exact
    { val :=
        { app := fun U ↦ ConcreteCategory.ofHom
            { toFun := sectionsMap φ hφ n U.unop
              map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦
                map_add (Localization.localRingHom _ _ φ.toRingHom rfl) _ _)
              map_smul' := fun c a ↦ Subtype.ext (funext fun y ↦
                fibreMap_val_smul φ hφ U.unop c y
                  (a.1 ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩)) }
          naturality := fun _ ↦ rfl } }

/-- The morphism `θ : r^*𝒪(n) ⟶ 𝒪(n)`, for `r = AlgebraicGeometry.Proj.map φ`: the adjoint of
`pushforwardTwistMap φ hφ n`. -/
def twistMap :
    (AlgebraicGeometry.Scheme.Modules.pullback
        (AlgebraicGeometry.Proj.map φ hφ)).obj (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n :=
  ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction
    (AlgebraicGeometry.Proj.map φ hφ)).homEquiv _ _).symm (pushforwardTwistMap φ hφ n)

/-- The adjoint of `twistMap φ hφ n` is `pushforwardTwistMap φ hφ n`. -/
theorem homEquiv_twistMap :
    ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction
        (AlgebraicGeometry.Proj.map φ hφ)).homEquiv _ _) (twistMap φ hφ n) =
      pushforwardTwistMap φ hφ n :=
  Equiv.apply_symm_apply _ _

end DCAG.ProjTwistComparison
