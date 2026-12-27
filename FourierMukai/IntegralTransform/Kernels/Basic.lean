/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.AlgebraicSpace.InternalHom.TensorHom
public import FourierMukai.BaseChange.Cube
public import FourierMukai.BaseChange.ProjectionFormula
public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.SingleHomology
public import FourierMukai.IntegralTransform.Kernels.Defs
public import FourierMukai.Statements.Notions
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionQC
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedCriteria
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiSeparatedDiagonal
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.UnitLawNaturality

/-!
# Kernels over algebraic spaces: the common ingredients of GL26 Lemmas 2.25 and 2.26

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.5,
`sec:funct_on_kernel`.  The two lemmas there (Lemma 2.25, `lem:funct_on_kernel`, and Lemma 2.26,
`lem:convolution`; `FourierMukai/IntegralTransform/Kernels/Diagonal.lean`,
`FourierMukai/IntegralTransform/Kernels/Convolution.lean`) use:

* **the structure sheaf** `𝒪_X ∈ D(𝒪_X)` in degree zero (`structureObj`), its quasi-coherence
  (`Dqc_structureObj`), and the left unit law `𝒪_X ⊗^L - ≅ -` (`tensorLeftUnitor`: the symmetry
  of `⊗^L` followed by AxiomMath's right unit law `DerivedTensorProduct.unitNatIso`);
* **the projection map natural in the pulled-back variable** (`projNatRight`): for fixed
  `E ∈ D(X)`, the maps `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of Stacks 08IN (AxiomMath's
  `smallEtaleProjectionFormulaMap`) form a natural
  transformation in `K` (`smallEtaleProjectionFormulaMap_naturality_right`);
* **permanence of morphism properties**: a proper morphism is quasi-compact and quasi-separated,
  and flatness, quasi-compactness and quasi-separatedness are stable under base change in
  `AlgebraicSpaces B S hS` (`isQuasiCompact_of_isProper`, `isQuasiSeparated_of_isProper`,
  `isFlatHom_of_isPullback`, `isQuasiCompact_hom_of_isPullback`,
  `isQuasiSeparated_hom_of_isPullback`);
* **the triple fibre product** `Y₁ ×_S Y₂ ×_S Y₃`, modelled as `(Y₁ ×_S Y₂) ×_{Y₂} (Y₂ ×_S Y₃)`,
  and the cartesian square exhibiting its projection to `Y₁ ×_S Y₃` as a base change of
  `Y₂ ⟶ S` (`isPullback_triple`).

## Main definitions

* `FourierMukai.IntegralTransform.tensorRightUnitor`: the right unit law of `⊗^L`: `- ⊗^L 𝒪_X ≅
  𝟭`, AxiomMath's `DerivedTensorProduct.unitNatIso` for the small étale site of `X`.
* `FourierMukai.IntegralTransform.tensorLeftUnitor`: the left unit law of `⊗^L`: `𝒪_X ⊗^L - ≅ 𝟭`,
  the symmetry of `⊗^L` followed by the right unit law.

## Main results

* `FourierMukai.IntegralTransform.structureObj_eq_structureDerived`: `structureObj X`, the
  structure sheaf over the small étale site of `X`, is AxiomMath's `structureDerived X`, the
  structure sheaf over the small étale ringed topos.
* `FourierMukai.IntegralTransform.Dqc_structureObj`: `𝒪_X ∈ D_qc(X)`: its only nonzero cohomology
  sheaf is `𝒪_X`, which is quasi-coherent (Stacks 03DL(6), AxiomMath's instance
  `SheafOfModules.isQuasicoherentOnSite_unit`).
* `FourierMukai.IntegralTransform.Dqc_of_iso`: `D_qc(X)` is closed under isomorphisms (as
  AxiomMath's instance for `QcohDerived`).
* `FourierMukai.IntegralTransform.isQuasiCompact_of_isProper`: a proper morphism is quasi-compact
  (finite type includes quasi-compact, Stacks 03XF).
* `FourierMukai.IntegralTransform.isQuasiSeparated_of_isProper`: a proper morphism is
  quasi-separated: its diagonal is a closed immersion (separated), hence quasi-compact (Stacks
  04CG, AxiomMath's `isQuasiCompact_of_isClosedImmersion'`).
* `FourierMukai.IntegralTransform.isQuasiCompact_hom_of_isPullback`: quasi-compactness is stable
  under base change in `AlgebraicSpaces B S hS`: in a cartesian square, `snd` is quasi-compact if
  `a` is (AxiomMath's `IsQuasiCompact.of_isPullback`, with `AlgebraicSpaces.isPullback_hom`,
  Stacks 02X2).
* `FourierMukai.IntegralTransform.isQuasiSeparated_hom_of_isPullback`: quasi-separatedness is
  stable under base change (Stacks 03HF, AxiomMath's `isQuasiSeparated_of_isPullback`).

## Implementation notes

The proofs use AxiomMath's `isQuasiCompact_of_isClosedImmersion'` (Stacks 04CG),
`IsQuasiCompact.of_isPullback`, `isQuasiSeparated_of_isPullback` (Stacks 03HF),
`isFlat_isStableUnderBaseChange` (Stacks 03MO), `SheafOfModules.isQuasicoherentOnSite_unit`
(Stacks 03DL (6) for the structure sheaf), `AlgebraicSpaces.isPullback_hom` (Stacks 02X2) and
`DerivedTensorProduct.unitNatIso` (Stacks 0FPT).

## References

* [GL26] Lemmas 2.25 and 2.26.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 02X2, 03DL, 03HF, 03MO, 03XF, 04CG,
  08IN, 0FPT.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped CategoryTheory.Prod

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The structure sheaf -/

section Structure

variable (X : AlgebraicSpaces B S hS)

/-- `structureObj X`, the structure sheaf over the small étale site of `X`, is AxiomMath's
`structureDerived X`, the structure sheaf over the small étale ringed topos. -/
theorem structureObj_eq_structureDerived : structureObj X = structureDerived X := rfl

/-- **The right unit law of `⊗^L`**: `- ⊗^L 𝒪_X ≅ 𝟭`, AxiomMath's
`DerivedTensorProduct.unitNatIso` for the small étale site of `X`. -/
def tensorRightUnitor : (tensor X).flip.obj (structureObj X) ≅ 𝟭 (D B S hS X) :=
  (smallEtaleDerivedTensorProduct B S hS X).unitNatIso

/-- The right unit law of `⊗^L` is AxiomMath's `DerivedTensorProduct.unitNatIso`. -/
theorem tensorRightUnitor_eq :
    tensorRightUnitor X = (smallEtaleDerivedTensorProduct B S hS X).unitNatIso :=
  rfl

/-- **The left unit law of `⊗^L`**: `𝒪_X ⊗^L - ≅ 𝟭`, the symmetry of `⊗^L` followed by the right
unit law.  AxiomMath also has `DerivedTensorProduct.leftUnitor`, the unit law of the monoidal
structure of Stacks 0FPT.  The one here is built from `DerivedTensorProduct.unitNatIso` because
AxiomMath proves the compatibility of that unit law with derived pullback. -/
def tensorLeftUnitor : (tensor X).obj (structureObj X) ≅ 𝟭 (D B S hS X) :=
  (tensorBraiding X).app (structureObj X) ≪≫ tensorRightUnitor X

/-- The left unitor is the braiding followed by the right unitor. -/
theorem tensorLeftUnitor_eq : tensorLeftUnitor X =
    (tensorBraiding X).app (structureObj X) ≪≫ tensorRightUnitor X :=
  rfl

/-- **`𝒪_X ∈ D_qc(X)`**: its only nonzero cohomology sheaf is `𝒪_X`, which is quasi-coherent
(Stacks 03DL(6), AxiomMath's instance `SheafOfModules.isQuasicoherentOnSite_unit`). -/
theorem Dqc_structureObj : Dqc X (structureObj X) := by
  intro i
  by_cases hi : i = 0
  · subst hi
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
      (SheafOfModules.isQuasicoherentOnSite_unit _)
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ (Ne.symm hi))

/-- `D_qc(X)` is closed under isomorphisms (as AxiomMath's instance for `QcohDerived`). -/
theorem Dqc_of_iso {X : AlgebraicSpaces B S hS} {E E' : D B S hS X} (e : E ≅ E')
    (h : Dqc X E) : Dqc X E' := fun n ↦
  SheafOfModules.IsQuasicoherentOnSite.of_iso ((DerivedCategory.homologyFunctor _ n).mapIso e)
    (h n)

end Structure

/-! ### Permanence of properties of morphisms -/

section Morphisms

variable {X Y : AlgebraicSpaces B S hS}

/-- A proper morphism is quasi-compact (finite type includes quasi-compact, Stacks 03XF). -/
theorem isQuasiCompact_of_isProper {f : X ⟶ Y} (hf : IsProperHom f) :
    IsQuasiCompact B S hS f.hom :=
  hf.2.1.2

/-- A proper morphism is quasi-separated: its diagonal is a closed immersion (separated), hence
quasi-compact (Stacks 04CG, AxiomMath's `isQuasiCompact_of_isClosedImmersion'`). -/
theorem isQuasiSeparated_of_isProper {f : X ⟶ Y} (hf : IsProperHom f) :
    IsQuasiSeparated B S hS f.hom :=
  isQuasiCompact_of_isClosedImmersion' B S hS hf.1

variable {P X' Y' Z' : AlgebraicSpaces B S hS} {fst : P ⟶ X'} {snd : P ⟶ Y'} {a : X' ⟶ Z'}
  {b : Y' ⟶ Z'}

/-- Quasi-compactness is stable under base change in `AlgebraicSpaces B S hS`: in a cartesian
square, `snd` is quasi-compact if `a` is (AxiomMath's `IsQuasiCompact.of_isPullback`, with
`AlgebraicSpaces.isPullback_hom`, Stacks 02X2). -/
theorem isQuasiCompact_hom_of_isPullback (sq : IsPullback fst snd a b)
    (ha : IsQuasiCompact B S hS a.hom) : IsQuasiCompact B S hS snd.hom :=
  IsQuasiCompact.of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq) ha

/-- Quasi-separatedness is stable under base change (Stacks 03HF, AxiomMath's
`isQuasiSeparated_of_isPullback`). -/
theorem isQuasiSeparated_hom_of_isPullback (sq : IsPullback fst snd a b)
    (ha : IsQuasiSeparated B S hS a.hom) : IsQuasiSeparated B S hS snd.hom :=
  isQuasiSeparated_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq) ha

/-- Flatness is stable under base change (Stacks 03MO, AxiomMath's
`isFlat_isStableUnderBaseChange`). -/
theorem isFlatHom_of_isPullback (sq : IsPullback fst snd a b) (ha : IsFlatHom a) :
    IsFlatHom snd :=
  (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq ha

end Morphisms

/-! ### The projection map, natural in the pulled-back variable -/

section Projection

/-- `(uncurry F).map (c, 𝟙) = (F.map c).app _`. -/
lemma uncurry_map_prod_id {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    (F : C₁ ⥤ C₂ ⥤ C₃) {Z Z' : C₁} (c : Z ⟶ Z') (W : C₂) :
    (Functor.uncurry.obj F).map (c ×ₘ 𝟙 W) = (F.map c).app W := by
  simp

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- **The projection map as a natural transformation in the pulled-back variable**: for fixed
`E ∈ D(X)`, `K ↦ (Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K))` (Stacks 08IN). -/
def projNatRight (E : D B S hS X) :
    (tensor Y).obj ((push f).obj E) ⟶ pull f ⋙ (tensor X).obj E ⋙ push f where
  app K := smallEtaleProjectionFormulaMap B S hS f E K
  naturality _ _ k := smallEtaleProjectionFormulaMap_naturality_right f E k

/-- The transformation `projNatRight f E` at `K` is the map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` of the
projection formula. -/
@[simp] lemma projNatRight_app (E : D B S hS X) (K : D B S hS Y) :
    (projNatRight f E).app K = smallEtaleProjectionFormulaMap B S hS f E K := rfl

/-- The projection map of `tensorPullPushData` (natural in the pushed-forward variable) is
invertible at `E ∈ D_qc(X)`, `K ∈ D_qc(Y)` for `f` quasi-compact and quasi-separated
(Stacks 08IN, `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`). -/
theorem isIso_projMap_app (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) {K : D B S hS Y} (hK : Dqc Y K) {E : D B S hS X}
    (hE : Dqc X E) : IsIso (((tensorPullPushData B S hS).projMap f K).app E) :=
  (congrArg IsIso (projMap_app_eq f K E)).mpr
    (isIso_smallEtaleProjectionFormulaMap B S hS f hqc hqs E hE K hK)

end Projection

/-! ### The triple fibre product -/

section Triple

-- Stated in `AlgebraicSpaces B S hS` (not in a general category with pullbacks) so that every
-- `pullback` carries AxiomMath's instance `AlgebraicSpaces.hasPullback`, as in the rest of
-- `FourierMukaiSpaces`: two instance paths inside `D(…)` make the kernel unfold derived categories.
variable {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (f₃ : Y₃ ⟶ S')

/-- The two composites from the triple fibre product `(Y₁ ×_S Y₂) ×_{Y₂} (Y₂ ×_S Y₃)` to `S`,
through `Y₁` and through `Y₃`, agree. -/
lemma triple_w :
    (p₁₂ f₁ f₂ f₃ ≫ pullback.fst f₁ f₂) ≫ f₁ = (p₂₃ f₁ f₂ f₃ ≫ pullback.snd f₂ f₃) ≫ f₃ := by
  simp only [Category.assoc, pullback.condition]
  rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition]

/-- The projection `p₁₃` of the triple fibre product to `Y₁ ×_S Y₃`, followed by the projection to
`Y₁`, is `p₁₂` followed by the projection to `Y₁`. -/
@[reassoc] lemma p₁₃_fst :
    p₁₃ f₁ f₂ f₃ ≫ pullback.fst f₁ f₃ = p₁₂ f₁ f₂ f₃ ≫ pullback.fst f₁ f₂ :=
  pullback.lift_fst _ _ _

/-- The projection `p₁₃` of the triple fibre product to `Y₁ ×_S Y₃`, followed by the projection to
`Y₃`, is `p₂₃` followed by the projection to `Y₃`. -/
@[reassoc] lemma p₁₃_snd :
    p₁₃ f₁ f₂ f₃ ≫ pullback.snd f₁ f₃ = p₂₃ f₁ f₂ f₃ ≫ pullback.snd f₂ f₃ :=
  pullback.lift_snd _ _ _

/-- The defining cartesian square of the triple product: `p₂₃` is the base change of
`Y₁ ×_S Y₂ ⟶ Y₂` along `Y₂ ×_S Y₃ ⟶ Y₂`. -/
lemma isPullback_triple₁ :
    IsPullback (p₁₂ f₁ f₂ f₃) (p₂₃ f₁ f₂ f₃) (pullback.snd f₁ f₂) (pullback.fst f₂ f₃) :=
  IsPullback.of_hasPullback _ _

/-- **`p₁₃` is a base change of `f₂`**: the square with sides `p₁₃`, `Y₁₂₃ ⟶ Y₂`, `f₂` and
`Y₁ ×_S Y₃ ⟶ S` is cartesian, i.e. `Y₁ ×_S Y₂ ×_S Y₃ ≅ Y₂ ×_S (Y₁ ×_S Y₃)`. -/
lemma isPullback_triple :
    IsPullback (p₁₂ f₁ f₂ f₃ ≫ pullback.snd f₁ f₂) (p₁₃ f₁ f₂ f₃) f₂
      (pullback.fst f₁ f₃ ≫ f₁) := by
  refine IsPullback.of_isLimit' ⟨by simp [← pullback.condition]⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift
      (pullback.lift (s.snd ≫ pullback.fst f₁ f₃) s.fst (by
        rw [Category.assoc]; exact s.condition.symm))
      (pullback.lift s.fst (s.snd ≫ pullback.snd f₁ f₃) (by
        rw [s.condition, Category.assoc]; exact s.snd ≫= pullback.condition))
      (by simp))
    (fun s ↦ by simp) (fun s ↦ by apply pullback.hom_ext <;> simp) ?_
  intro s m h₁ h₂
  have h₁' : m ≫ p₁₂ f₁ f₂ f₃ ≫ pullback.snd f₁ f₂ = s.fst := by simpa using h₁
  have e₁ : m ≫ p₁₂ f₁ f₂ f₃ ≫ pullback.fst f₁ f₂ = s.snd ≫ pullback.fst f₁ f₃ := by
    rw [← h₂]; simp
  have e₂ : m ≫ p₂₃ f₁ f₂ f₃ ≫ pullback.snd f₂ f₃ = s.snd ≫ pullback.snd f₁ f₃ := by
    rw [← h₂]; simp
  have e₃ : m ≫ p₂₃ f₁ f₂ f₃ ≫ pullback.fst f₂ f₃ = s.fst := by
    rw [← h₁', ← pullback.condition]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa using e₁
    · simpa using h₁'
  · apply pullback.hom_ext
    · simpa using e₃
    · simpa using e₂

end Triple

end FourierMukai.IntegralTransform
