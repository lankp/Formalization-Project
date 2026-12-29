/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/CoherentUniformBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelIdentity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ExternalTensorBox
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ScalarTwist
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.GlobalSectionsOverField.SpecFieldSplitting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.CanonicalFunctor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularCoherentPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImageUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DiagonalKernelTower
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.StrongGenerator.CoherentFunctorBounds
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.UniformBound
public import Preliminaries.DerivedCategories.BoundedWindows

/-!
# A uniform bound for an exact functor on the coherent modules of a smooth proper scheme

Let `k` be a field, `X` a scheme proper and smooth over `k`, `Y` a quasi-compact scheme smooth
over `k`, and `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` an exact functor. Then there is an integer `m`
such that `F(𝓕)` has cohomology sheaves only in degrees `[-m, m]` for every coherent
`𝒪_X`-module `𝓕`.

This is the bound of [Stacks, Tag 0FZ8] for the homological functors `H^0 ∘ F`, which is how
[Stacks, Section 0G07] uses it, proved here unconditionally and directly from the diagonal:

* `𝒪_Δ` lies in `smd(add({ℰⱼ ⊠ 𝒢ⱼ}[-N, 0])^{⋆ (N + 1)})` in `D(𝒪_{X × X})`
  (`AlgebraicGeometry.exists_diagonalKernel_retractClosure_extensionProductIter`, from
  [Stacks, Tag 0FZ2], [Stacks, Tag 0FZ4] and [Stacks, Tag 0FX7]);
* the integral transform `N ↦ R pr_{2,*}(L pr_1^*𝓕 ⊗^𝐋 N)` is exact and takes `𝒪_Δ` to `𝓕`
  ([Stacks, Tag 0FYV], `AlgebraicGeometry.fourierMukaiDiagonalKernelIso`), so `𝓕` lies in
  `smd(add({Φ(ℰⱼ ⊠ 𝒢ⱼ)}[-N, 0])^{⋆ (N + 1)})` by [Stacks, Tag 0FX5];
* `Φ(ℰ ⊠ 𝒢) = Lf^*Rf_*(𝓕 ⊗ ℰ) ⊗ 𝒢` (`AlgebraicGeometry.boxTransformMap`, [Stacks, Tag 08EU] and
  [Stacks, Tag 08IB]), and `Rf_*(𝓕 ⊗ ℰ)` is a bounded complex with coherent cohomology on
  `Spec k` concentrated in `[0, t]` for a `t` depending on `f` alone
  ([Stacks, Tag 08D5] and [Stacks, Tag 02O5]), hence a finite sum of shifts of `𝒪_{Spec k}`
  (`AlgebraicGeometry.specFieldSums_of_isGE_of_isLE`); so `Φ(ℰⱼ ⊠ 𝒢ⱼ) ∈ smd(add(𝒢ⱼ[0, t]))`;
* hence `𝓕 ∈ smd(add({𝒢ⱼ}[-N, t])^{⋆ (N + 1)})` with `N`, `t` and the `𝒢ⱼ` independent of `𝓕`,
  the membership can be read in `D_perf(𝒪_X)`, it is carried by `F` ([Stacks, Tag 0FX5]), and
  the window of `F` on the finitely many perfect objects `𝒢ⱼ` bounds the window on the tower
  ([Stacks, Tag 0FX8]).

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 0FZ8](https://stacks.math.columbia.edu/tag/0FZ8)
* [Stacks Project, Tag 0FZ7](https://stacks.math.columbia.edu/tag/0FZ7)
* [Stacks Project, Tag 0FX5](https://stacks.math.columbia.edu/tag/0FX5)
* [Stacks Project, Tag 0FX8](https://stacks.math.columbia.edu/tag/0FX8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The two exact functors -/

section Functors

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

attribute [local instance] AlgebraicGeometry.commShift_pushforward
  AlgebraicGeometry.isTriangulated_pushforward

/-- `L pr_1^*M ⊗^𝐋 -` on `D(𝒪_{X ×_S Y})`, the first factor of the integral transform. -/
abbrev kernelTensorFactor (M : DerivedCategory X.Modules) :
    DerivedCategory (pullback f g).Modules ⥤ DerivedCategory (pullback f g).Modules :=
  (derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj
    ((fourierMukaiPullback f g).obj M)

/-- `L pr_1^*M ⊗^𝐋 -` commutes with the shift. -/
instance commShift_kernelTensorFactor (M : DerivedCategory X.Modules) :
    (kernelTensorFactor f g M).CommShift ℤ :=
  (canonicalDerivedTensorProduct (pullback f g).toRingedSpace.sheaf).commShift_right _

/-- `L pr_1^*M ⊗^𝐋 -` is exact. -/
instance isTriangulated_kernelTensorFactor (M : DerivedCategory X.Modules) :
    (kernelTensorFactor f g M).IsTriangulated :=
  (canonicalDerivedTensorProduct (pullback f g).toRingedSpace.sheaf).exact_right _

/-- The integral transform with a fixed argument commutes with the shift in the kernel. -/
instance commShift_kernelIntegralTransform (M : DerivedCategory X.Modules) :
    (kernelIntegralTransform f g M).CommShift ℤ :=
  inferInstanceAs ((kernelTensorFactor f g M ⋙ fourierMukaiPushforward f g).CommShift ℤ)

/-- The integral transform with a fixed argument is exact in the kernel. -/
instance isTriangulated_kernelIntegralTransform (M : DerivedCategory X.Modules) :
    (kernelIntegralTransform f g M).IsTriangulated :=
  inferInstanceAs ((kernelTensorFactor f g M ⋙ fourierMukaiPushforward f g).IsTriangulated)

end Functors

section Twist

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- `- ⊗^𝐋 B` on `D(𝒪_X)`. -/
abbrev twistTensorFactor (B : DerivedCategory X.Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (derivedTensorProductFunctor X.toRingedSpace.sheaf).flip.obj B

/-- `- ⊗^𝐋 B` commutes with the shift. -/
instance commShift_twistTensorFactor (B : DerivedCategory X.Modules) :
    (twistTensorFactor B).CommShift ℤ :=
  (canonicalDerivedTensorProduct X.toRingedSpace.sheaf).commShift_left B

/-- `- ⊗^𝐋 B` is exact. -/
instance isTriangulated_twistTensorFactor (B : DerivedCategory X.Modules) :
    (twistTensorFactor B).IsTriangulated :=
  (canonicalDerivedTensorProduct X.toRingedSpace.sheaf).exact_left B

/-- The derived pullback `L f^*` commutes with the shift. -/
instance commShift_dpull : (dpull f).CommShift ℤ :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift (f := f.toLRSHom.toShHom)

/-- The derived pullback `L f^*` is exact. -/
instance isTriangulated_dpull : (dpull f).IsTriangulated :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated (f := f.toLRSHom.toShHom)

/-- `V ↦ L f^*V ⊗^𝐋 B`, from `D(𝒪_S)` to `D(𝒪_X)`. -/
abbrev pullbackTwist (B : DerivedCategory X.Modules) :
    DerivedCategory S.Modules ⥤ DerivedCategory X.Modules :=
  dpull f ⋙ twistTensorFactor B

/-- `L f^*𝒪_S[0] ⊗^𝐋 B ≅ B`. -/
def pullbackTwistUnitIso (B : DerivedCategory X.Modules) :
    (pullbackTwist f B).obj ((DerivedCategory.singleFunctor S.Modules 0).obj
      (SheafOfModules.unit S.ringCatSheaf)) ≅ B :=
  (unitTwistIso f).app B

end Twist

/-! ### The transform of an external tensor product -/

section Box

/-- `smd(add(B[a, b]))`: direct summands of finite direct sums of the objects `B[-p]`,
`p ∈ [a, b]`. -/
abbrev shiftSums {C : Type*} [Category C] [HasShift C ℤ] (B : C) (a b : ℤ) : ObjectProperty C :=
  (⨆ p ∈ Set.Icc a b, (ObjectProperty.singleton B).isoClosure.shift p
    ).binaryProductsClosure.retractClosure

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **`L f^*(-) ⊗^𝐋 B` carries `smd(add(𝒪_{Spec k}[a, b]))` into `smd(add(B[a, b]))`**, being an
exact functor taking `𝒪_{Spec k}[0]` to `B` ([Stacks, Tag 0FX5] with no extension). -/
theorem pullbackTwist_mem_shiftSums (B : DerivedCategory X.Modules) {a b : ℤ}
    {V : DerivedCategory (Spec (.of k)).Modules} (hV : specFieldSums k a b V) :
    shiftSums B a b ((pullbackTwist f B).obj V) := by
  have h :=
    DCAG.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_inverseImage_of_le
      (pullbackTwist f B) (P := ObjectProperty.singleton
        ((DerivedCategory.singleFunctor (Spec (.of k)).Modules 0).obj
          (SheafOfModules.unit (Spec (.of k)).ringCatSheaf)))
      (Q := (ObjectProperty.singleton B).isoClosure)
      (fun Z hZ => by
        obtain rfl := (ObjectProperty.singleton_iff _ _).1 hZ
        exact ⟨B, (ObjectProperty.singleton_iff _ _).2 rfl, ⟨pullbackTwistUnitIso f B⟩⟩) a b 0
  simp only [extensionProductIter_zero, isoClosure_eq_self] at h
  exact h _ hV

end Box

end AlgebraicGeometry

end
