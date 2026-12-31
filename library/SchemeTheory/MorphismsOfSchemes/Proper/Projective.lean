/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.SegreProdIso.Main
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace

/-!
# H-projective morphisms

A morphism is H-projective if it factors through a closed immersion into a projective space over the
base. Such a morphism is proper.

## Main definitions

* `AlgebraicGeometry.IsProjectiveMorphism`: H-projective morphisms.
* `AlgebraicGeometry.IsLocallyProjectiveMorphism`: morphisms that are H-projective over the members
  of an open cover of the base.
* `AlgebraicGeometry.projectiveSpaceOverBaseChangeIso`: the isomorphism `ℙⁿ_S ×_S T ≅ ℙⁿ_T`.
* `AlgebraicGeometry.projectiveSpaceOverCongr`: projective spaces over isomorphic bases are
  isomorphic.

## Main results

* `AlgebraicGeometry.isProper_of_isProjectiveMorphism`,
  `AlgebraicGeometry.isProper_of_isLocallyProjectiveMorphism`: H-projective and locally H-projective
  morphisms are proper.
* `AlgebraicGeometry.IsProjectiveMorphism.baseChange`,
  `AlgebraicGeometry.IsProjectiveMorphism.comp`: H-projective morphisms are stable under base change
  and composition.

## References

* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 01WE](https://stacks.math.columbia.edu/tag/01WE)
* [Stacks Project, Tag 01WF](https://stacks.math.columbia.edu/tag/01WF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A morphism `f : X ⟶ S` is H-projective if there is a closed immersion of `X` into some
projective space `ℙⁿ_S` over `S`. -/
@[stacks 01W8 "H-projective"]
def IsProjectiveMorphism (f : X ⟶ S) : Prop :=
  ∃ n : ℕ, ∃ i : X ⟶ projectiveSpaceOver n S,
    IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver n S ↘ S) = f

/-- A morphism is locally H-projective if its base changes to the members of some open cover of the
base are H-projective. -/
def IsLocallyProjectiveMorphism (f : X ⟶ S) : Prop :=
  ∃ 𝒰 : S.OpenCover.{u}, ∀ i : 𝒰.I₀, IsProjectiveMorphism (pullback.snd f (𝒰.f i))

/-- Projective space is proper over its base. -/
theorem isProper_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    IsProper (projectiveSpaceOver n S ↘ S) :=
  ProjectiveSpace.instIsProperOver n S

/-- An H-projective morphism is proper. -/
theorem isProper_of_isProjectiveMorphism (f : X ⟶ S) (hf : IsProjectiveMorphism f) :
    IsProper f := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  have := hi
  have := isProper_projectiveSpaceOver n S
  infer_instance

/-- The base change of projective space over `S` along `T ⟶ S` is projective space over `T`. -/
noncomputable def projectiveSpaceOverBaseChangeIso (n : ℕ) {S T : Scheme.{u}} (g : T ⟶ S) :
    pullback (projectiveSpaceOver n S ↘ S) g ≅ projectiveSpaceOver n T :=
  ProjectiveSpace.baseChangeIso n g

/-- The isomorphism `ℙⁿ_S ×_S T ≅ ℙⁿ_T` is an isomorphism over `T`. -/
theorem projectiveSpaceOverBaseChangeIso_hom_over (n : ℕ) {S T : Scheme.{u}} (g : T ⟶ S) :
    (projectiveSpaceOverBaseChangeIso n g).hom ≫ (projectiveSpaceOver n T ↘ T) =
      pullback.snd (projectiveSpaceOver n S ↘ S) g :=
  ProjectiveSpace.baseChangeIso_hom_over n g

/-- Projective spaces over isomorphic bases are isomorphic. -/
noncomputable def projectiveSpaceOverCongr (n : ℕ) {Y Z : Scheme.{u}} (e : Y ≅ Z) :
    projectiveSpaceOver n Y ≅ projectiveSpaceOver n Z where
  hom := pullback.lift (pullback.fst _ _ ≫ e.hom) (pullback.snd _ _) (terminal.hom_ext _ _)
  inv := pullback.lift (pullback.fst _ _ ≫ e.inv) (pullback.snd _ _) (terminal.hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext <;>
      simp
  inv_hom_id := by
    apply pullback.hom_ext <;>
      simp

/-- The isomorphism `projectiveSpaceOverCongr n e` lies over `e`. -/
theorem projectiveSpaceOverCongr_hom_over (n : ℕ) {Y Z : Scheme.{u}} (e : Y ≅ Z) :
    (projectiveSpaceOverCongr n e).hom ≫ (projectiveSpaceOver n Z ↘ Z) =
      (projectiveSpaceOver n Y ↘ Y) ≫ e.hom :=
  pullback.lift_fst _ _ _

namespace IsProjectiveMorphism

/-- A morphism `f : A ⟶ T` that factors through a closed immersion into `ℙⁿ_S ×_S T` over `T` is
H-projective. -/
private theorem of_closedImmersion_pullback {A T S : Scheme.{u}} {f : A ⟶ T} {n : ℕ} {g : T ⟶ S}
    (k : A ⟶ pullback (projectiveSpaceOver n S ↘ S) g) [IsClosedImmersion k]
    (hk : k ≫ pullback.snd (projectiveSpaceOver n S ↘ S) g = f) : IsProjectiveMorphism f :=
  ⟨n, k ≫ (projectiveSpaceOverBaseChangeIso n g).hom, inferInstance, by
    rw [Category.assoc, projectiveSpaceOverBaseChangeIso_hom_over, hk]⟩

/-- H-projective morphisms are stable under base change. -/
@[stacks 01WF,
  stacks 02WF "h projective"]
theorem baseChange {f : X ⟶ S} (hf : IsProjectiveMorphism f) {T : Scheme.{u}} (g : T ⟶ S) :
    IsProjectiveMorphism (pullback.snd f g) := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  have := hi
  exact of_closedImmersion_pullback
    ((pullbackRightPullbackFstIso (projectiveSpaceOver n S ↘ S) g i).inv ≫
      pullback.snd i (pullback.fst (projectiveSpaceOver n S ↘ S) g))
    (pullbackRightPullbackFstIso_inv_snd_snd (projectiveSpaceOver n S ↘ S) g i)

/-- The composite of two H-projective morphisms is H-projective, by the Segre embedding. -/
@[stacks 01WE,
  stacks 02WG "h projective"]
theorem comp {Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsProjectiveMorphism f)
    (hg : IsProjectiveMorphism g) : IsProjectiveMorphism (f ≫ g) := by
  obtain ⟨n, i, hi, hif⟩ := hf
  obtain ⟨m, j, hj, hjg⟩ := hg
  obtain ⟨s, hs, hsover⟩ := DCAG.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding n m Z
  have := hi
  have := hj
  have := hs
  obtain ⟨b, hb, hbfst⟩ :
      ∃ b : pullback (projectiveSpaceOver n Z ↘ Z) g ⟶
          pullback (projectiveSpaceOver n Z ↘ Z) (projectiveSpaceOver m Z ↘ Z),
        IsClosedImmersion b ∧
          b ≫ pullback.fst (projectiveSpaceOver n Z ↘ Z) (projectiveSpaceOver m Z ↘ Z) =
            pullback.fst (projectiveSpaceOver n Z ↘ Z) g := by
    have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      ⟨fun a c ha hc ↦ @IsClosedImmersion.comp _ _ _ a c ha hc⟩
    refine ⟨pullback.map _ g _ (projectiveSpaceOver m Z ↘ Z) (𝟙 _) j (𝟙 Z) (by simp)
      (by simpa using hjg.symm), ?_, by simp [pullback.map]⟩
    exact MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance hj
      (Category.id_comp _).symm hjg.symm
  have := hb
  have hesnd : (projectiveSpaceOverBaseChangeIso n g).inv ≫
      pullback.snd (projectiveSpaceOver n Z ↘ Z) g = (projectiveSpaceOver n Y ↘ Y) := by
    rw [← projectiveSpaceOverBaseChangeIso_hom_over n g, Iso.inv_hom_id_assoc]
  have key : ((projectiveSpaceOverBaseChangeIso n g).inv ≫ b ≫ s) ≫
      (projectiveSpaceOver (n * m + n + m) Z ↘ Z) = (projectiveSpaceOver n Y ↘ Y) ≫ g := by
    rw [Category.assoc, Category.assoc, hsover, ← Category.assoc b, hbfst,
      pullback.condition, ← Category.assoc, hesnd]
  refine ⟨n * m + n + m, i ≫ (projectiveSpaceOverBaseChangeIso n g).inv ≫ b ≫ s,
    inferInstance, ?_⟩
  rw [Category.assoc, key, ← Category.assoc, hif]

end IsProjectiveMorphism

/-- A locally H-projective morphism is proper. -/
theorem isProper_of_isLocallyProjectiveMorphism (f : X ⟶ S)
    (hf : IsLocallyProjectiveMorphism f) : IsProper f := by
  obtain ⟨𝒰, h⟩ := hf
  exact IsZariskiLocalAtTarget.of_openCover (P := @IsProper) 𝒰 fun i ↦
    isProper_of_isProjectiveMorphism _ (h i)

end AlgebraicGeometry
