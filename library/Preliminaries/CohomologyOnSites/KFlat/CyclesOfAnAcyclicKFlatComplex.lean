/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/CyclesOfAnAcyclicKFlatComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoverOfSize
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness
import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
import Preliminaries.ModulesOnSites.FlatTensorShortExact
import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
import Preliminaries.Tags.StacksAttribute

/-!
# The cycles of an acyclic K-flat complex with flat terms

Let `O` be a sheaf of commutative rings on a site, and let `K` be an acyclic K-flat complex of
`O`-modules with flat terms.

## Main results

* `CochainComplex.KFlatBifunctor.acyclic_mapHomologicalComplex_of_acyclic_totalComplex`: if the
  total complex of `F(M[0], K)` is acyclic, then so is `F(M, K)`.
* `DCAG.SheafOfModules.KFlatCycles.mono_map_kernel_ι_of_exactAt`: a right exact functor maps the
  inclusion of the cycles into an exact complex to a monomorphism if the image is exact.
* `DCAG.SheafOfModules.KFlatCycles.isFlat_kernel_d_of_kFlat_of_acyclic`: the kernels of the
  differentials of `K` are flat.

## References

* [Stacks Project, Tag 0G7C](https://stacks.math.columbia.edu/tag/0G7C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- If the total complex of `F(M[0], K)` is acyclic, then so is the complex with the terms
`F(M, K^n)`. -/
theorem acyclic_mapHomologicalComplex_of_acyclic_totalComplex (M : A) (K : CochainComplex B ℤ)
    (h : (totalComplex F ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M) K).Acyclic) :
    (((F.obj M).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have (K₁ : HomologicalComplex B (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex A (ComplexShape.up ℤ)) :
      K₁.HasMapBifunctor K₂ F.flip (ComplexShape.up ℤ) := inferInstance
  have e := mapBifunctorSingleIso F.flip K M 0
  have : (DCAG.TotalSingleRow.singleRow (rowComplex F.flip K M) 0).HasTotal
      (ComplexShape.up ℤ) := HomologicalComplex₂.hasTotal_of_iso e _
  have := DCAG.TotalSingleRow.isIso_totalSingleRowUnit (rowComplex F.flip K M) 0
  have hrow (j : ℤ) := (((h j).of_iso
    (HomologicalComplex.mapBifunctorFlipIso _ K F (ComplexShape.up ℤ)).symm).of_iso
      (HomologicalComplex₂.total.mapIso e (ComplexShape.up ℤ))).of_iso
        (asIso (DCAG.TotalSingleRow.totalSingleRowUnit (rowComplex F.flip K M) 0)).symm
  exact fun j ↦ (hrow j).of_iso
    ((CategoryTheory.shiftFunctorZero' (CochainComplex D ℤ) (-0 : ℤ) neg_zero).app _)

end CochainComplex.KFlatBifunctor

namespace DCAG.SheafOfModules.KFlatCycles

section Abelian

variable {A : Type*} [Category A] [Abelian A] {B : Type*} [Category B] [Abelian B]

/-- A complex that is exact at `j` is exact as the short complex of its differentials around `j`. -/
private theorem shortComplex_exact_of_exactAt (L : CochainComplex A ℤ) (i j k : ℤ)
    (hij : i + 1 = j) (hjk : j + 1 = k) (h : L.ExactAt j) :
    (ShortComplex.mk (L.d i j) (L.d j k) (L.d_comp_d i j k)).Exact :=
  (HomologicalComplex.exactAt_iff' L i j k ((ComplexShape.up ℤ).prev_eq' hij)
    ((ComplexShape.up ℤ).next_eq' hjk)).1 h

/-- If `X ⟶ Y ⟶ Z ⟶ W` is exact, a right exact functor `T` maps the kernel of `Z ⟶ W` to a subobject
of `T Z` as soon as `T X ⟶ T Y ⟶ T Z` is exact. -/
private theorem mono_map_kernel_ι_of_exact (T : A ⥤ B) [T.Additive] [PreservesFiniteColimits T]
    {X Y Z W : A} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (hfg : f ≫ g = 0) (hgh : g ≫ h = 0)
    (h₁ : (ShortComplex.mk f g hfg).Exact) (h₂ : (ShortComplex.mk g h hgh).Exact)
    (hT : ((ShortComplex.mk f g hfg).map T).Exact) : Mono (T.map (kernel.ι h)) := by
  have hq : Epi (kernel.lift h g hgh) := (ShortComplex.mk g h hgh).exact_iff_epi_kernel_lift.1 h₂
  have hfq : f ≫ kernel.lift h g hgh = 0 := (cancel_mono (kernel.ι h)).1 (by simp [hfg])
  let φ : ShortComplex.mk f (kernel.lift h g hgh) hfq ⟶ ShortComplex.mk f g hfg :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι h }
  have hS := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h₁
  have hS' := ((ShortComplex.mk f (kernel.lift h g hgh) hfq).exact_and_epi_g_iff_g_is_cokernel.1
    ⟨hS, hq⟩).some
  have hTq := isColimitCoforkMapOfIsColimit' T hfq hS'
  have hdesc := ((ShortComplex.mk f g hfg).map T).exact_iff_mono_cokernel_desc.1 hT
  let e := (cokernelIsCokernel (T.map f)).coconePointUniqueUpToIso hTq
  have he : cokernel.π (T.map f) ≫ e.hom = T.map (kernel.lift h g hgh) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (T.map f)) hTq
      WalkingParallelPair.one
  have hTfg : T.map f ≫ T.map g = 0 := ((ShortComplex.mk f g hfg).map T).zero
  have he' : e.hom ≫ T.map (kernel.ι h) = cokernel.desc (T.map f) (T.map g) hTfg := by
    rw [← cancel_epi (cokernel.π (T.map f)), reassoc_of% he, ← T.map_comp, kernel.lift_ι,
      cokernel.π_desc]
  have : Mono (e.hom ≫ T.map (kernel.ι h)) := he' ▸ hdesc
  exact (mono_comp_iff_of_isIso e.hom _).1 this

/-- Let `T` be a right exact functor and `K` a complex that is exact in the degrees `n - 1` and `n`
and whose image is exact in the degree `n - 1`. Then `T` maps the inclusion of `Ker(d^n)` into `K^n`
to a monomorphism. -/
theorem mono_map_kernel_ι_of_exactAt (T : A ⥤ B) [T.Additive] [PreservesFiniteColimits T]
    (K : CochainComplex A ℤ) (n : ℤ)
    (hK₁ : K.ExactAt (n - 1)) (hK₂ : K.ExactAt n)
    (hTK : ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt (n - 1)) :
    Mono (T.map (kernel.ι (K.d n (n + 1)))) :=
  mono_map_kernel_ι_of_exact T (K.d (n - 2) (n - 1)) (K.d (n - 1) n) (K.d n (n + 1))
    (K.d_comp_d _ _ _) (K.d_comp_d _ _ _)
    (shortComplex_exact_of_exactAt K (n - 2) (n - 1) n (by lia) (by lia) hK₁)
    (shortComplex_exact_of_exactAt K (n - 1) n (n + 1) (by lia) rfl hK₂)
    (shortComplex_exact_of_exactAt _ (n - 2) (n - 1) n (by lia) (by lia) hTK)

end Abelian

universe v u w

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})

/-- An acyclic K-flat complex of `O`-modules stays acyclic after tensoring with an `O`-module. -/
theorem acyclic_sheafTensor_mapHomologicalComplex
    {K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ}
    (hK : CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w, w, w} R) K)
    (hKac : K.Acyclic) (M : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :
    ((((Tensor.sheafTensor.{u, v, w, w, w} R).obj M).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).Acyclic :=
  CochainComplex.KFlatBifunctor.acyclic_mapHomologicalComplex_of_acyclic_totalComplex _ M K
    (DCAG.DerivedTensor.RingedSite.acyclic_tensorComplex_of_kFlat_of_acyclic R hK hKac _)

/-- For an acyclic K-flat complex `K` and an `O`-module `M`, the map
`M ⊗_O Ker(d^n) ⟶ M ⊗_O K^n` is a monomorphism. -/
theorem mono_sheafTensor_obj_map_kernel_ι
    (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w, w, w} R) K)
    (hKac : K.Acyclic) (M : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) (n : ℤ) :
    Mono (((Tensor.sheafTensor.{u, v, w, w, w} R).obj M).map (kernel.ι (K.d n (n + 1)))) :=
  have := preservesFiniteColimits_sheafTensorObj R M
  mono_map_kernel_ι_of_exactAt _ K n (hKac (n - 1)) (hKac n)
    (acyclic_sheafTensor_mapHomologicalComplex R hK hKac M (n - 1))

/-- For an acyclic K-flat complex `K` and an `O`-module `M`, the map
`Ker(d^n) ⊗_O M ⟶ K^n ⊗_O M` is a monomorphism. -/
theorem mono_sheafTensor_map_kernel_ι_app
    (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w, w, w} R) K)
    (hKac : K.Acyclic) (M : SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) (n : ℤ) :
    Mono (((Tensor.sheafTensor.{u, v, w, w, w} R).map (kernel.ι (K.d n (n + 1)))).app M) := by
  have h₀ := mono_sheafTensor_obj_map_kernel_ι R K hK hKac M n
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso ((Tensor.sheafTensorBraiding R).app M)).app
      (Arrow.mk (kernel.ι (K.d n (n + 1)))))).1 h₀

/-- Let `K` be an acyclic K-flat complex of `O`-modules with flat terms. Then the kernel of
`d^n : K^n ⟶ K^{n + 1}` is flat. -/
@[stacks 0G7C]
theorem isFlat_kernel_d_of_kFlat_of_acyclic
    (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, v, w, w, w} R) K)
    (hacyclic : K.Acyclic)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) (K.X i))
    (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) (kernel (K.d n (n + 1))) := by
  refine FlatTwoOutOfThree.isFlat_of_mono_sheafTensor_map R _ fun {X Y} ι hι ↦ ?_
  have h₁ := mono_sheafTensor_map_kernel_ι_app R K hK hacyclic X n
  have := ((exactFunctor_iff _).1 (exact_sheafTensorObj_of_isFlat R (hflat n))).1
  have h₂ : Mono (((Tensor.sheafTensor.{u, v, w, w, w} R).obj (K.X n)).map ι) := inferInstance
  have h := ((Tensor.sheafTensor.{u, v, w, w, w} R).map (kernel.ι (K.d n (n + 1)))).naturality ι
  exact FlatTensorShortExact.mono_of_fac _ _ _ h (FlatTensorShortExact.mono_comp' _ _ h₁ h₂)

end DCAG.SheafOfModules.KFlatCycles

end
