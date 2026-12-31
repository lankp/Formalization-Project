/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/GraphKernelAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The graph kernel of a morphism along an adjunction

Let `L ⊣ R` be an adjunction between abelian categories and `φ : G ⟶ L F`. The graph kernel of `φ`
is the kernel of the difference `F ⊞ R G ⟶ R L F` of the unit at `F` and `R φ`. If `R` is fully
faithful and `L` is left exact, `L` of the graph kernel is `G`, and its projection to `F` becomes
`φ`.

## Main results

* `DCAG.GraphKernel.graphKernelPullbackIso`: `L` of the graph kernel of `φ` is `G`.
* `DCAG.GraphKernel.graphKernelPullbackIso_hom_comp`: under this isomorphism `L` of the projection
  to `F` is `φ`.
* `DCAG.GraphKernel.graphKernelProjection_mono`: the projection is a monomorphism if `φ` is. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.GraphKernel

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

section Standard

variable [Abelian B]

/-- The kernel of `(𝟙, -f) : X ⊞ Y ⟶ X` is `Y`, embedded in `X ⊞ Y` as the graph `(f, 𝟙)` of
`f : Y ⟶ X`. -/
def standardGraphKernelIso {X Y : B} (f : Y ⟶ X) : kernel (biprod.desc (𝟙 X) (-f)) ≅ Y where
  hom := kernel.ι _ ≫ biprod.snd
  inv := kernel.lift _ (biprod.lift f (𝟙 Y)) (by simp [biprod.lift_desc])
  hom_inv_id := by
    have h : kernel.ι (biprod.desc (𝟙 X) (-f)) ≫ biprod.fst +
        -(kernel.ι (biprod.desc (𝟙 X) (-f)) ≫ biprod.snd ≫ f) = 0 := by
      simpa [biprod.desc_eq] using kernel.condition (biprod.desc (𝟙 X) (-f))
    refine (cancel_mono (kernel.ι _)).1 (biprod.hom_ext _ _ ?_ ?_)
    · simp [add_neg_eq_zero.mp h]
    · simp
  inv_hom_id := by simp

end Standard

variable [Abelian A] [Abelian B] {L : A ⥤ B} {R : B ⥤ A}
  (adj : L ⊣ R) (F : A) {G : B} (φ : G ⟶ L.obj F)

/-- The unit of the adjunction at `F` minus the image under `R` of `φ`, out of the direct sum of
`F` and `R.obj G`. -/
def graphKernelMap : F ⊞ R.obj G ⟶ R.obj (L.obj F) :=
  biprod.desc (adj.unit.app F) (-R.map φ)

/-- The graph kernel of `φ : G ⟶ L.obj F`: the object of `A` obtained by glueing `F` and
`R.obj G` along the graph of `R.map φ`. -/
def graphKernel : A :=
  kernel (graphKernelMap adj F φ)

/-- The first projection of the graph kernel of `φ` to `F`. -/
def graphKernelProjection : graphKernel adj F φ ⟶ F :=
  kernel.ι (graphKernelMap adj F φ) ≫ biprod.fst

/-- The kernel inclusion of `graphKernelMap` equalises the unit with `R.map φ`. -/
private theorem graphKernel_ι_comp_unit {C : Type u₂} [Category.{v₂} C] {L' : A ⥤ C} {R' : C ⥤ A}
    (adj' : L' ⊣ R') (F' : A) {G' : C} (φ' : G' ⟶ L'.obj F') :
    kernel.ι (graphKernelMap adj' F' φ') ≫ biprod.fst ≫ adj'.unit.app F' =
      kernel.ι (graphKernelMap adj' F' φ') ≫ biprod.snd ≫ R'.map φ' := by
  have h := kernel.condition (graphKernelMap adj' F' φ')
  simp only [graphKernelMap, biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg] at h
  exact add_neg_eq_zero.mp h

section Pullback

variable [L.Additive] [R.Full] [R.Faithful]

/-- `L (F ⊞ R G)` is `L F ⊞ G`, by the counit at `G`. -/
def pullbackSourceIso [PreservesBinaryBiproducts L] :
    L.obj (F ⊞ R.obj G) ≅ L.obj F ⊞ G :=
  L.mapBiprod F (R.obj G) ≪≫ biprod.mapIso (Iso.refl _) (asIso (adj.counit.app G))

/-- The second component of `pullbackSourceIso` is `L` of the projection, followed by the counit. -/
@[reassoc (attr := simp)]
theorem pullbackSourceIso_hom_snd [PreservesBinaryBiproducts L] :
    (pullbackSourceIso (G := G) adj F).hom ≫ biprod.snd = L.map biprod.snd ≫ adj.counit.app G := by
  rw [pullbackSourceIso, Iso.trans_hom, Functor.mapBiprod_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_snd, biprod.lift_snd_assoc, asIso_hom]

/-- `L` of the difference of the unit and `R φ` is `(𝟙, -φ)`, by the counits. -/
theorem map_graphKernelMap_comp_counit [PreservesBinaryBiproducts L] :
    L.map (graphKernelMap adj F φ) ≫ (asIso (adj.counit.app (L.obj F))).hom =
      (pullbackSourceIso adj F).hom ≫ biprod.desc (𝟙 (L.obj F)) (-φ) := by
  have h₁ : biprod.inl ≫ (pullbackSourceIso (G := G) adj F).inv = L.map biprod.inl := by
    dsimp [pullbackSourceIso, Functor.mapBiprod_inv]
    simp [biprod.inl_desc]
  have h₂ : biprod.inr ≫ (pullbackSourceIso (G := G) adj F).inv =
      inv (adj.counit.app G) ≫ L.map biprod.inr := by
    dsimp [pullbackSourceIso, Functor.mapBiprod_inv]
    simp [biprod.inr_desc]
  rw [← Iso.inv_comp_eq]
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [reassoc_of% h₁, ← L.map_comp_assoc]
    simp [graphKernelMap]
  · rw [reassoc_of% h₂, ← L.map_comp_assoc]
    simp [graphKernelMap, Functor.map_neg]

variable [PreservesFiniteLimits L]

/-- The image under `L` of the graph kernel of `φ : G ⟶ L.obj F` is `G`. -/
def graphKernelPullbackIso : L.obj (graphKernel adj F φ) ≅ G :=
  have : PreservesColimitsOfShape (Discrete WalkingPair) L :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  PreservesKernel.iso L (graphKernelMap adj F φ) ≪≫
    kernel.mapIso _ _ (pullbackSourceIso adj F) (asIso (adj.counit.app (L.obj F)))
      (map_graphKernelMap_comp_counit adj F φ) ≪≫ standardGraphKernelIso φ

/-- The identification of `L.obj (graphKernel adj F φ)` with `G` is induced by the second
projection of the direct sum followed by the counit of the adjunction. -/
theorem graphKernelPullbackIso_hom :
    (graphKernelPullbackIso adj F φ).hom =
      L.map (kernel.ι (graphKernelMap adj F φ) ≫ biprod.snd) ≫ adj.counit.app G := by
  simp [graphKernelPullbackIso, standardGraphKernelIso, graphKernel,
    kernelComparison_comp_ι_assoc]

/-- Under the identification of `L.obj (graphKernel adj F φ)` with `G`, the image of the
projection to `F` is `φ`. -/
theorem graphKernelPullbackIso_hom_comp :
    (graphKernelPullbackIso adj F φ).hom ≫ φ = L.map (graphKernelProjection adj F φ) := by
  rw [graphKernelPullbackIso_hom, graphKernelProjection]
  have hk := graphKernel_ι_comp_unit adj F φ
  dsimp only [graphKernel]
  simp only [Category.assoc, ← adj.counit_naturality φ, ← Functor.map_comp_assoc, ← hk]
  simp

end Pullback

omit [Abelian B] in
/-- If `φ` is a monomorphism then so is the projection of the graph kernel of `φ` to `F`. -/
theorem graphKernelProjection_mono [Mono φ] : Mono (graphKernelProjection adj F φ) := by
  have : PreservesLimitsOfShape WalkingCospan R :=
    (adj.rightAdjoint_preservesLimits).preservesLimitsOfShape
  have : R.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape R
  have hk := graphKernel_ι_comp_unit adj F φ
  change Mono (kernel.ι (graphKernelMap adj F φ) ≫ biprod.fst)
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  refine (cancel_mono (kernel.ι (graphKernelMap adj F φ))).1
    (biprod.hom_ext _ _ (by simpa only [Category.assoc] using hab) ?_)
  rw [← cancel_mono (R.map φ)]
  simp only [Category.assoc, ← hk, reassoc_of% hab]

end DCAG.GraphKernel

end
