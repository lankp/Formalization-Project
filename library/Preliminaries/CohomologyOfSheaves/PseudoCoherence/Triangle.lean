/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentTriangle.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentBiproduct.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/ApproximationTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
import Preliminaries.Categories.Functor.NatIsoMonoEpi
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology
import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence in distinguished triangles

Let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle in the derived category of modules on a ringed
space. If `K` is `(m + 1)`-pseudo-coherent and `L` is `m`-pseudo-coherent, then `M` is
`m`-pseudo-coherent. If `K` and `M` are `m`-pseudo-coherent, then so is `L`. Finite direct sums of
`m`-pseudo-coherent objects are `m`-pseudo-coherent.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_mappingCone`: mapping cones of
  morphisms of complexes.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_obj₃_of_distinguished` and
  `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_obj₂_of_distinguished`: distinguished
  triangles.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_biproduct`: finite direct sums.

## References

* [Stacks Project, Tag 08CD](https://stacks.math.columbia.edu/tag/08CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open StrictlyPerfect

universe u d

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  [HasBinaryBiproducts C]

/-- The first summand splits off a direct sum indexed by `Fin (n + 1)`. -/
private def biproductFinSuccIso (n : ℕ) (f : Fin (n + 1) → C) :
    (⨁ f) ≅ (f 0) ⊞ (⨁ (fun i : Fin n ↦ f i.succ)) where
  hom := biproduct.desc (fun j ↦ Fin.cases (motive := fun j ↦ f j ⟶ _) biprod.inl
    (fun i ↦ biproduct.ι (fun i : Fin n ↦ f i.succ) i ≫ biprod.inr) j)
  inv := biprod.desc (biproduct.ι f 0) (biproduct.desc (fun i ↦ biproduct.ι f i.succ))
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    induction j using Fin.cases <;> simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp
    · exact biproduct.hom_ext' _ _ fun i ↦ by simp

end CategoryTheory.Limits

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}}

/-- Let `V ≤ U` be opens of `X`. An approximation of `A|_U` by a strictly perfect complex restricts
to an approximation of `A|_V`. -/
theorem exists_restricted_approximation {U V : Opens X.carrier} (h : V ≤ U)
    (A : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ)
    (P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ)
    (hP : IsStrictlyPerfect P) (α : P ⟶ restrictComplex A U)
    (hα : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hα₀ : Epi (HomologicalComplex.homologyMap α m)) :
    ∃ Q : CochainComplex (OXMod.{u, u} (X.restrict V.isOpenEmbedding)) ℤ,
      IsStrictlyPerfect Q ∧
      ∃ β : Q ⟶ restrictComplex A V,
        (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j)) ∧
        Epi (HomologicalComplex.homologyMap β m) :=
  ⟨_, isStrictlyPerfect_restrictModulesOfLE h hP, _,
    isIso_and_epi_homologyMap_map_comp (restrictModulesOfLE X h) α
      (restrictComplexOfLEIso X h A) m hα hα₀⟩

/-- Two pseudo-coherent complexes have approximations by strictly perfect complexes on a common open
neighbourhood of a given point. -/
private theorem exists_common_approximations (A B : CochainComplex (OXMod.{u, u} X) ℤ) (a b : ℤ)
    (hA : IsPseudoCoherentComplexFrom A a) (hB : IsPseudoCoherentComplexFrom B b)
    (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧
      (∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧
        ∃ α : P ⟶ restrictComplex A U,
          (∀ j : ℤ, a < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
          Epi (HomologicalComplex.homologyMap α a)) ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧
        ∃ α : P ⟶ restrictComplex B U,
          (∀ j : ℤ, b < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
          Epi (HomologicalComplex.homologyMap α b) := by
  obtain ⟨U, hxU, P, hP, α, hα, hα₀⟩ := hA x
  obtain ⟨V, hxV, Q, hQ, β, hβ, hβ₀⟩ := hB x
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, exists_restricted_approximation inf_le_left A a P hP α hα hα₀,
    exists_restricted_approximation inf_le_right B b Q hQ β hβ hβ₀⟩

section MappingCone

variable {Y : RingedSpace.{u, u}} {P E A B : CochainComplex (OXMod.{u, u} Y) ℤ}

/-- Let `γ : P ⟶ E` be a morphism of strictly perfect complexes which is compatible, up to homotopy,
with `f : A ⟶ B` along approximations `α : P ⟶ A` from degree `m + 1` on and `β : E ⟶ B` from
degree `m` on. Then the cone of `γ` approximates the cone of `f` from degree `m` on. -/
private theorem exists_strictlyPerfect_mappingCone_map {γ : P ⟶ E} {f : A ⟶ B} {α : P ⟶ A}
    {β : E ⟶ B} (hP : IsStrictlyPerfect P) (hE : IsStrictlyPerfect E)
    (H : Homotopy (γ ≫ β) (α ≫ f)) (m : ℤ)
    (hα : ∀ j : ℤ, m + 1 < j → IsIso (HomologicalComplex.homologyMap α j))
    (hα₀ : Epi (HomologicalComplex.homologyMap α (m + 1)))
    (hβ : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j))
    (hβ₀ : Epi (HomologicalComplex.homologyMap β m)) :
    ∃ (D : CochainComplex (OXMod.{u, u} Y) ℤ) (_ : IsStrictlyPerfect D)
      (δ : D ⟶ CochainComplex.mappingCone f),
      (∀ i : ℤ, m < i → IsIso (HomologicalComplex.homologyMap δ i)) ∧
      Epi (HomologicalComplex.homologyMap δ m) := by
  have hβ' (i : ℤ) (hi : m ≤ i) : Mono (HomologicalComplex.homologyMap β (i + 1)) :=
    have := hβ (i + 1) (by lia)
    inferInstance
  refine ⟨CochainComplex.mappingCone γ, isStrictlyPerfect_mappingCone γ hP hE,
    CochainComplex.mappingCone.mapOfHomotopy H, fun i hi ↦ ?_,
    epi_homologyMap_mappingCone_of_homotopy H m hβ₀ hα₀ (hβ' m le_rfl)⟩
  refine isIso_homologyMap_mappingCone_of_homotopy H i ?_ (hβ i hi) (hα (i + 1) (by lia))
    (hβ' i hi.le)
  obtain rfl | hi := (Int.add_one_le_iff.2 hi).eq_or_lt
  · exact hα₀
  · have := hα i hi
    infer_instance

/-- An approximation from degree `m` on by a strictly perfect complex can be replaced by one by a
strictly perfect complex with no terms in degrees below `m`. -/
private theorem exists_boundedBelow_approximation {P₀ : CochainComplex (OXMod.{u, u} Y) ℤ} (m : ℤ)
    (hP₀ : IsStrictlyPerfect P₀) (α₀ : P₀ ⟶ A)
    (hα₀ : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α₀ j))
    (hα₀epi : Epi (HomologicalComplex.homologyMap α₀ m)) :
    ∃ P : CochainComplex (OXMod.{u, u} Y) ℤ,
      IsStrictlyPerfect P ∧ (∀ j : ℤ, j < m → IsZero (P.X j)) ∧
      ∃ α : P ⟶ A,
        (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
        Epi (HomologicalComplex.homologyMap α m) :=
  ⟨_, isStrictlyPerfect_stupidTrunc hP₀ (ComplexShape.embeddingUpIntGE m),
    P₀.isZero_X_stupidTrunc_embeddingUpIntGE m, P₀.ιStupidTrunc _ ≫ α₀,
    fun j hj ↦ isIso_homologyMap_comp _ _ j
      (P₀.isIso_homologyMap_ιStupidTrunc_embeddingUpIntGE m j hj) (hα₀ j hj),
    epi_homologyMap_comp _ _ m (P₀.epi_homologyMap_ιStupidTrunc_embeddingUpIntGE m) hα₀epi⟩

end MappingCone

/-- Let `W ≤ U` be opens of `X`. The cone of the restriction to `W` of `f|_U` is the restriction to
`W` of the cone of `f`. -/
def mappingConeRestrictComplexOfLEIso (X : RingedSpace.{u, u}) {U W : Opens X.carrier}
    (hWU : W ≤ U) {A B : CochainComplex (OXMod.{u, u} X) ℤ} (f : A ⟶ B) :
    CochainComplex.mappingCone
        (((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (restrictComplexMap f U)) ≅
      restrictComplex (CochainComplex.mappingCone f) W :=
  (CochainComplex.mappingCone.mapHomologicalComplexIso (restrictComplexMap f U)
      (restrictModulesOfLE X hWU)).symm ≪≫
    ((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso f (restrictModules X U)).symm ≪≫
    restrictComplexOfLEIso X hWU (CochainComplex.mappingCone f)

/-- The cone of a morphism from an `(m + 1)`-pseudo-coherent complex to an `m`-pseudo-coherent
complex is `m`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_mappingCone
    {A B : CochainComplex (OXMod.{u, u} X) ℤ} (f : A ⟶ B) (m : ℤ)
    (hA : IsPseudoCoherentComplexFrom A (m + 1)) (hB : IsPseudoCoherentComplexFrom B m) :
    IsPseudoCoherentComplexFrom (CochainComplex.mappingCone f) m := by
  intro x
  obtain ⟨U, hxU, ⟨P₀, hP₀, α₀, hα₀, hα₀epi⟩, Q, hQ, β, hβ, hβepi⟩ :=
    exists_common_approximations A B (m + 1) m hA hB x
  obtain ⟨P, hP, hPbound, α, hα, hαepi⟩ :=
    exists_boundedBelow_approximation (m + 1) hP₀ α₀ hα₀ hα₀epi
  obtain ⟨W, hWU, hxW, γ, ⟨H⟩⟩ := exists_local_lift_homotopy_of_le
    (α ≫ restrictComplexMap f U) β (m + 1) hP hPbound (fun j hj ↦ hβ j (by lia))
    (have := hβ (m + 1) (by lia); inferInstance) x hxU
  obtain ⟨D, hD, δ, hδ, hδepi⟩ := exists_strictlyPerfect_mappingCone_map
    (isStrictlyPerfect_restrictModulesOfLE hWU hP) (isStrictlyPerfect_restrictModulesOfLE hWU hQ)
    (H.trans (Homotopy.ofEq (Functor.map_comp _ _ _))) m
    (fun j hj ↦ isIso_homologyMap_mapHomologicalComplex _ α j (hα j hj))
    (epi_homologyMap_mapHomologicalComplex _ α (m + 1) hαepi)
    (fun j hj ↦ isIso_homologyMap_mapHomologicalComplex _ β j (hβ j hj))
    (epi_homologyMap_mapHomologicalComplex _ β m hβepi)
  exact ⟨W, hxW, D, hD, δ ≫ (mappingConeRestrictComplexOfLEIso X hWU f).hom,
    fun j hj ↦ isIso_homologyMap_comp _ _ j (hδ j hj) (isIso_homologyMap_of_iso _ j),
    epi_homologyMap_comp _ _ m hδepi (epi_homologyMap_of_iso _ m)⟩

/-- If a complex `A` is `m`-pseudo-coherent, then `A[n]` is `(m - n)`-pseudo-coherent. -/
@[sga "6 I 2.5" "a), bounded clause"]
theorem IsPseudoCoherentComplexFrom.shift {A : CochainComplex (OXMod.{u, u} X) ℤ} {m : ℤ}
    (hA : IsPseudoCoherentComplexFrom A m) (n : ℤ) :
    IsPseudoCoherentComplexFrom (A⟦n⟧) (m - n) := by
  intro x
  obtain ⟨U, hx, P, hP, α, hα, hα₀⟩ := hA x
  refine ⟨U, hx, P⟦n⟧, isStrictlyPerfect_shift hP n,
    α⟦n⟧' ≫ ((((restrictModules X U).mapHomologicalComplex
      (ComplexShape.up ℤ)).commShiftIso n).app A).symm.hom, fun j hj ↦
      isIso_homologyMap_comp _ _ j ?_ (isIso_homologyMap_of_iso _ j),
      epi_homologyMap_comp _ _ (m - n) ?_ (epi_homologyMap_of_iso _ (m - n))⟩
  · exact (NatIso.isIso_map_iff
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso n j (n + j) rfl)
      α).mpr (hα (n + j) (by lia))
  · exact (NatIso.epi_map_iff
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso n (m - n) m
        (by lia)) α).mpr hα₀

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- If an object `A` of the derived category is `m`-pseudo-coherent, then `A[n]` is
`(m - n)`-pseudo-coherent. -/
theorem IsPseudoCoherentFrom.shift {A : DerivedCategory (OXMod.{u, u} X)} {m : ℤ}
    (hA : IsPseudoCoherentFrom A m) (n : ℤ) : IsPseudoCoherentFrom (A⟦n⟧) (m - n) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := hA
  exact ⟨P⟦n⟧, hP.shift n,
    ⟨(DerivedCategory.Q.commShiftIso n).app P ≪≫ (shiftFunctor _ n).mapIso e⟩⟩

/-- If the first term of a distinguished triangle is `(m + 1)`-pseudo-coherent and the second is
`m`-pseudo-coherent, then the third is `m`-pseudo-coherent. -/
@[stacks 08CD "part (1)"]
theorem isPseudoCoherentFrom_obj₃_of_distinguished (m : ℤ)
    (T : Triangle (DerivedCategory (OXMod.{u, u} X))) (hT : T ∈ distinguishedTriangles)
    (hK : IsPseudoCoherentFrom T.obj₁ (m + 1)) (hL : IsPseudoCoherentFrom T.obj₂ m) :
    IsPseudoCoherentFrom T.obj₃ m := by
  obtain ⟨A, B, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).mp hT
  exact ⟨CochainComplex.mappingCone f, isPseudoCoherentComplexFrom_mappingCone f m
      (isPseudoCoherentComplexFrom_of_iso T.obj₁ (m + 1) hK A (asIso e.hom.hom₁).symm)
      (isPseudoCoherentComplexFrom_of_iso T.obj₂ m hL B (asIso e.hom.hom₂).symm),
    ⟨(asIso e.hom.hom₃).symm⟩⟩

/-- If the first and third terms of a distinguished triangle are `m`-pseudo-coherent, then so is the
second. -/
@[stacks 08CD "part (2)", sga "6 I 2.5" "b), ringed space"]
theorem isPseudoCoherentFrom_obj₂_of_distinguished (m : ℤ)
    (T : Triangle (DerivedCategory (OXMod.{u, u} X))) (hT : T ∈ distinguishedTriangles)
    (hK : IsPseudoCoherentFrom T.obj₁ m) (hM : IsPseudoCoherentFrom T.obj₃ m) :
    IsPseudoCoherentFrom T.obj₂ m :=
  isPseudoCoherentFrom_obj₃_of_distinguished m T.invRotate (inv_rot_of_distTriang T hT)
    (by simpa using hM.shift (-1)) hK

/-- The direct sum of two `m`-pseudo-coherent objects is `m`-pseudo-coherent. -/
@[sga "6 I 2.12" "Sufficiency"]
theorem isPseudoCoherentFrom_biprod (m : ℤ) {A B : DerivedCategory (OXMod.{u, u} X)}
    (hA : IsPseudoCoherentFrom A m) (hB : IsPseudoCoherentFrom B m) :
    IsPseudoCoherentFrom (A ⊞ B) m :=
  isPseudoCoherentFrom_obj₂_of_distinguished m (binaryBiproductTriangle A B)
    (binaryBiproductTriangle_distinguished A B) hA hB

/-- A finite direct sum of `m`-pseudo-coherent objects is `m`-pseudo-coherent. -/
@[sga "6 I 2.12" "partial"]
theorem isPseudoCoherentFrom_biproduct (m : ℤ) (n : ℕ)
    (f : Fin n → DerivedCategory (OXMod.{u, u} X))
    (hf : ∀ i : Fin n, IsPseudoCoherentFrom (f i) m) :
    IsPseudoCoherentFrom (⨁ f) m := by
  induction n with
  | zero =>
    have h : IsZero (⨁ f) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j ↦ isEmptyElim j)
    exact (isPseudoCoherent_of_isZero h).isPseudoCoherentFrom m
  | succ n ih =>
    exact (isPseudoCoherentFrom_biprod m (hf 0) (ih _ fun i ↦ hf i.succ)).of_iso
      (biproductFinSuccIso n f).symm

/-- A finite direct sum of copies of an `m`-pseudo-coherent object is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_biproduct_const (m : ℤ)
    {A : DerivedCategory (OXMod.{u, u} X)} (hA : IsPseudoCoherentFrom A m) (n : ℕ) :
    IsPseudoCoherentFrom (⨁ (fun _ : Fin n ↦ A)) m :=
  isPseudoCoherentFrom_biproduct m n _ fun _ ↦ hA

end AlgebraicGeometry.RingedSpace

end
