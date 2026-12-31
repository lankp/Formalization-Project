/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# Direct sums of flat sheaves of modules

## Main results

* `DCAG.SheafOfModules.FlatCoproduct.isFlat_coproduct`: a direct sum of flat sheaves of modules is
  flat.
* `DCAG.SheafOfModules.FlatCoproduct.isFlat_colimit`: a colimit of flat sheaves of modules is flat
  if colimits of its shape are exact.

## References

* [Stacks Project, Tag 03EU](https://stacks.math.columbia.edu/tag/03EU)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules.FlatCoproduct

open AlgebraicGeometry.SheafOfModules

/-! ### Comparison of the two tensor products -/

section Presheaf

variable {C : Type u} [Category.{v} C]

/-- The tensor product of presheaves of modules in the definition of flatness is that of Mathlib's
monoidal structure. -/
def tensorObjIso (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (G F : PresheafOfModules.{w} (ringPresheaf O)) :
    PresheafOfModules.tensorObj G F ≅ G ⊗ F :=
  _root_.PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by
    intro X Y f
    simp only [Iso.refl_hom]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl)

/-- `tensorObjIso` is natural in the left-hand factor, so the two objectwise tensor
endofunctors `· ⊗ F` of presheaves of modules are isomorphic. -/
def tensorRightIso (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (F : PresheafOfModules.{w} (ringPresheaf O)) :
    PresheafOfModules.tensorRight F ≅ (curriedTensor _).flip.obj F :=
  NatIso.ofComponents (fun G ↦ tensorObjIso O G F) (by
    intro G H φ
    apply _root_.PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl)

end Presheaf

section Sheaf

/-- A sheaf of modules `F` is flat if and only if the functor `G ↦ G ⊗ F` is exact. -/
lemma isFlat_iff_exactFunctor_sheafTensor
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    IsFlat.{v, u, w, w} (O := O) F ↔
      exactFunctor (_root_.SheafOfModules.{w} (Tensor.ringSheaf O)) _
        ((Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F) :=
  Iff.rfl

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

/-- The functor `F ↦ (G ↦ G ⊗ F)` from sheaves of modules to endofunctors preserves colimits. -/
instance preservesColimitsOfShape_sheafTensor_flip (O : Sheaf J CommRingCat.{max u v})
    (K : Type*) [Category K] :
    PreservesColimitsOfShape K
      (Tensor.sheafTensor.{u, v, max u v, max u v, max u v} O).flip :=
  preservesColimitsOfShape_of_evaluation
    (Tensor.sheafTensor.{u, v, max u v, max u v, max u v} O).flip
    K fun G ↦ by
    rw [flip_comp_evaluation]
    exact ⟨fun {diagram} ↦ _root_.SheafOfModules.preservesColimitsOfSize_sheafTensor_obj
      O G diagram⟩

end Sheaf

/-! ### A colimit of exact functors is exact -/

section ExactColimit

variable {A : Type*} [Category* A] {I : Type*} [Category* I]

/-- If colimits of shape `I` in `A` are exact, then a colimit of a diagram of exact endofunctors of
`A` is exact. -/
lemma exactFunctor_colimit [HasColimitsOfShape I A] [HasExactColimitsOfShape I A]
    (T : I ⥤ A ⥤ A) (hT : ∀ i, exactFunctor A A (T.obj i)) :
    exactFunctor A A (colimit T) := by
  let : PreservesFiniteLimits (colim : (I ⥤ A) ⥤ A) :=
    HasExactColimitsOfShape.preservesFiniteLimits (J := I) (C := A)
  let : PreservesFiniteLimits T.flip :=
    preservesFiniteLimits_of_evaluation _ fun i ↦ ((exactFunctor_iff _).1 (hT i)).1
  let : PreservesFiniteColimits T.flip :=
    preservesFiniteColimits_of_evaluation _ fun i ↦ ((exactFunctor_iff _).1 (hT i)).2
  exact (exactFunctor_iff _).2
    ⟨preservesFiniteLimits_of_natIso (colimitIsoFlipCompColim T).symm,
      preservesFiniteColimits_of_natIso (colimitIsoFlipCompColim T).symm⟩

end ExactColimit

/-! ### Direct sums of flat sheaves of modules -/

section Main

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

/-! Each of the following is seated as a named declaration rather than left to instance
synthesis: the search chains `SheafOfModules → PresheafOfModules → AddCommGrpCat` and
`Abelian → HasFiniteLimits → HasFiniteProducts` both exhaust the heartbeat limit when
nested inside the search for `AB4OfSize`. -/

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}] in
/-- Presheaves of modules have small colimits. -/
lemma hasColimitsOfSize_presheafOfModules (R : Sheaf J RingCat.{max u v}) :
    HasColimitsOfSize.{max u v, max u v} (PresheafOfModules.{max u v} R.obj) := by
  infer_instance

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- Sheaves of modules have small colimits. -/
lemma hasColimitsOfSize_sheafOfModules (R : Sheaf J RingCat.{max u v}) :
    HasColimitsOfSize.{max u v, max u v} (_root_.SheafOfModules.{max u v} R) :=
  let _ := hasColimitsOfSize_presheafOfModules R
  inferInstance

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- Sheaves of modules have small coproducts. -/
lemma hasColimitsOfShape_discrete (R : Sheaf J RingCat.{max u v}) (ι : Type (max u v)) :
    HasColimitsOfShape (Discrete ι) (_root_.SheafOfModules.{max u v} R) :=
  let _ := hasColimitsOfSize_sheafOfModules R
  inferInstance

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- Sheaves of modules have finite biproducts, being an abelian category. -/
lemma hasFiniteBiproducts_sheafOfModules (R : Sheaf J RingCat.{max u v}) :
    HasFiniteBiproducts (_root_.SheafOfModules.{max u v} R) :=
  let _ : Abelian (_root_.SheafOfModules.{max u v} R) := instAbelianSheafOfModules R
  HasFiniteBiproducts.of_hasFiniteProducts

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- Small coproducts of sheaves of modules are exact. -/
lemma hasExactColimitsOfShape_discrete (R : Sheaf J RingCat.{max u v})
    (ι : Type (max u v)) :
    HasExactColimitsOfShape (Discrete ι) (_root_.SheafOfModules.{max u v} R) := by
  let _ : Abelian (_root_.SheafOfModules.{max u v} R) := instAbelianSheafOfModules R
  let _ := hasColimitsOfSize_sheafOfModules R
  let _ := hasFiniteBiproducts_sheafOfModules R
  let _ : AB5OfSize.{max u v, max u v} (_root_.SheafOfModules.{max u v} R) :=
    instAB5SheafOfModules R
  let _ : AB4OfSize.{max u v} (_root_.SheafOfModules.{max u v} R) :=
    AB4.of_AB5 (_root_.SheafOfModules.{max u v} R)
  exact AB4OfSize.ofShape ι

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- A colimit of flat sheaves of modules along a shape whose colimits are exact is flat. -/
theorem isFlat_colimit {O : Sheaf J CommRingCat.{max u v}} {I : Type*} [Category I]
    [HasColimitsOfShape I
      (_root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf O))]
    [HasExactColimitsOfShape I
      (_root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf O))]
    (F : I ⥤ _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hF : ∀ i, IsFlat (F.obj i)) :
    IsFlat (colimit F) := by
  have hcol := exactFunctor_colimit
    (F ⋙ (Tensor.sheafTensor.{u, v, max u v, max u v, max u v} O).flip)
    fun i ↦ (isFlat_iff_exactFunctor_sheafTensor O (F.obj i)).1 (hF i)
  have := (preservesColimitsOfShape_sheafTensor_flip O I).preservesColimit (K := F)
  rw [isFlat_iff_exactFunctor_sheafTensor]
  exact (exactFunctor _ _).prop_of_iso
    (preservesColimitIso (Tensor.sheafTensor.{u, v, max u v, max u v, max u v} O).flip F).symm
    hcol

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- A direct sum of flat sheaves of modules is flat. -/
@[stacks 03EU]
theorem isFlat_coproduct {O : Sheaf J CommRingCat.{max u v}} {ι : Type (max u v)}
    (F : ι → _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hF : ∀ i, IsFlat (F i)) :
    IsFlat (∐ F) := by
  let _ := hasColimitsOfShape_discrete (DCAG.SheafOfModules.Tensor.ringSheaf O) ι
  let _ := hasExactColimitsOfShape_discrete (DCAG.SheafOfModules.Tensor.ringSheaf O) ι
  exact isFlat_colimit (Discrete.functor F) fun i ↦ hF i.as

end Main

end DCAG.SheafOfModules.FlatCoproduct
