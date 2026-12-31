/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TwoOutOfThreeShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.KFlat.KFlatComplexesDefinition
public import Preliminaries.ModulesOnSites.Flat
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# K-flat complexes in a short exact sequence

Let `O` be a sheaf of commutative rings on a site, and let `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` be a short exact
sequence of complexes of `O`-modules such that `K₃` has flat terms. No universe of the site is
related to that of the sections of `O`.

## Main results

* `DCAG.SheafOfModules.KFlatTwoOutOfThree.shortExact_tensorComplex`: the sequence stays short exact
  after tensoring with a complex.
* `DCAG.SheafOfModules.KFlatTwoOutOfThree.kFlat_left_of_shortExact`: if `K₂` and `K₃` are K-flat,
  then so is `K₁`.
* `DCAG.SheafOfModules.KFlatTwoOutOfThree.kFlat_right_of_shortExact`: if `K₁` and `K₂` are K-flat,
  then so is `K₃`.

## References

* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
* [Stacks Project, Tag 0G7B](https://stacks.math.columbia.edu/tag/0G7B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules (IsFlat)

universe v u w

namespace DCAG.SheafOfModules.KFlatTwoOutOfThree

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

/-- If coproducts of the shape `β` are exact, then a coproduct of short exact sequences is short
exact. -/
theorem shortExact_coproduct {β : Type*}
    [HasColimitsOfShape (Discrete β) A] [HasExactColimitsOfShape (Discrete β) A]
    (T : β → ShortComplex A) (hT : ∀ b, (T b).ShortExact)
    {c₁ : Cofan fun b ↦ (T b).X₁} (hc₁ : IsColimit c₁)
    {c₂ : Cofan fun b ↦ (T b).X₂} (hc₂ : IsColimit c₂)
    {c₃ : Cofan fun b ↦ (T b).X₃} (hc₃ : IsColimit c₃)
    (f : c₁.pt ⟶ c₂.pt) (g : c₂.pt ⟶ c₃.pt) (hfg : f ≫ g = 0)
    (hf : ∀ b, c₁.inj b ≫ f = (T b).f ≫ c₂.inj b)
    (hg : ∀ b, c₂.inj b ≫ g = (T b).g ≫ c₃.inj b) :
    (ShortComplex.mk f g hfg).ShortExact := by
  let sf : Discrete.functor (fun b ↦ (T b).X₁) ⟶ Discrete.functor fun b ↦ (T b).X₂ :=
    Discrete.natTrans fun b ↦ (T b.as).f
  let sg : Discrete.functor (fun b ↦ (T b).X₂) ⟶ Discrete.functor fun b ↦ (T b).X₃ :=
    Discrete.natTrans fun b ↦ (T b.as).g
  let S : ShortComplex (Discrete β ⥤ A) := ShortComplex.mk sf sg (by ext b; exact (T b.as).zero)
  have hE : JointlyReflectIsomorphisms fun b : β ↦ (evaluation (Discrete β) A).obj ⟨b⟩ :=
    ⟨fun f h ↦ have (x : Discrete β) : IsIso (f.app x) := h x.as
      NatIso.isIso_of_isIso_app f⟩
  have hS : S.Exact := (hE.exact_iff S).2 fun b ↦ (hT b).exact
  have (b : Discrete β) : Mono (sf.app b) := (hT b.as).mono_f
  have (b : Discrete β) : Epi (sg.app b) := (hT b.as).epi_g
  have := NatTrans.mono_of_mono_app sf
  have := NatTrans.epi_of_epi_app sg
  exact ShortComplex.ShortExact.mk'
    (Limits.colim.exact_mapShortComplex hS hc₁ hc₂ hc₃ f g (fun j ↦ hf j.as) fun j ↦ hg j.as)
    (Limits.colim.map_mono' sf hc₁ hc₂ f fun j ↦ hf j.as)
    (Limits.colim.map_epi' sg c₂ hc₃ g fun j ↦ hg j.as)

/-- In a short exact sequence of complexes, the first is acyclic if the other two are. -/
theorem acyclic_X₁_of_shortExact (T : ShortComplex (CochainComplex A ℤ)) (hT : T.ShortExact)
    (h₂ : T.X₂.Acyclic) (h₃ : T.X₃.Acyclic) : T.X₁.Acyclic := by
  intro j
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hT.homology_exact₁ (j - 1) j (by simp)).isZero_X₂
    ((h₃ (j - 1)).isZero_homology.eq_of_src _ _) ((h₂ j).isZero_homology.eq_of_tgt _ _)

/-- In a short exact sequence of complexes, the third is acyclic if the other two are. -/
theorem acyclic_X₃_of_shortExact (T : ShortComplex (CochainComplex A ℤ)) (hT : T.ShortExact)
    (h₁ : T.X₁.Acyclic) (h₂ : T.X₂.Acyclic) : T.X₃.Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hT.homology_exact₃ i (i + 1) (by simp)).isZero_X₂
    ((h₂ i).isZero_homology.eq_of_src _ _) ((h₁ (i + 1)).isZero_homology.eq_of_tgt _ _)

end Abelian

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})

variable [(Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
  [∀ M : SheafOfModules.{w} (Tensor.ringSheaf R),
    ((Tensor.sheafTensor.{_, _, _, w, w} R).obj M).Additive]

/-- A short exact sequence of `O`-modules with flat third term stays short exact after tensoring
with an `O`-module on the left. -/
theorem shortExact_map_sheafTensor_obj
    (Q : ShortComplex (SheafOfModules.{w} (Tensor.ringSheaf R))) (hQ : Q.ShortExact)
    (hflat : IsFlat.{v, u, w, w} (O := R) Q.X₃) (G : SheafOfModules.{w} (Tensor.ringSheaf R)) :
    (Q.map ((Tensor.sheafTensor R).obj G)).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (Q.mapNatIso ((Tensor.sheafTensorBraiding R).app G))).2
    (FlatCover.shortExact_map_sheafTensorFlipObj R Q hQ hflat G)

variable [∀ K₁ K₂ : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ,
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- The functor `Tot(F ⊗_O -)` is additive. -/
instance additive_tensorComplex_obj
    (F : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ) :
    ((Tensor.tensorComplex R).obj F).Additive :=
  Tensor.Reduction.map₂HomologicalComplex_obj_additive (Tensor.sheafTensor R) F

/-- On the summand `F^p ⊗_O K^q`, the map `Tot(F ⊗_O φ)` is `F^p ⊗_O φ^q`. -/
theorem ι_comp_tensorComplex_map
    (F K L : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ) (φ : K ⟶ L)
    (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιMapBifunctor F K (Tensor.sheafTensor R) (ComplexShape.up ℤ) p q n h ≫
        (((Tensor.tensorComplex R).obj F).map φ).f n =
      ((Tensor.sheafTensor R).obj (F.X p)).map (φ.f q) ≫
        HomologicalComplex.ιMapBifunctor F L (Tensor.sheafTensor R) (ComplexShape.up ℤ) p q n
          h := by
  refine (HomologicalComplex.ι_mapBifunctorMap (f₁ := 𝟙 F) (f₂ := φ)
    (F := Tensor.sheafTensor R) (c := ComplexShape.up ℤ) p q n h).trans ?_
  simp

/-- A short exact sequence of complexes of `O`-modules whose third complex has flat terms stays
short exact after tensoring with a complex. -/
@[sga "4 XVII 4.1.1" "(ii), special case"]
theorem shortExact_tensorComplex
    (F : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ)
    (S : ShortComplex (CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ))
    (hS : S.ShortExact) (hflat : ∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (S.X₃.X i)) :
    (S.map ((Tensor.tensorComplex R).obj F)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  let T := (Tensor.tensorComplex R).obj F
  let β : Type := {pq : ℤ × ℤ // pq.1 + pq.2 = n}
  have := KFlatResolution.hasColimitsOfShape_discrete R β
  have := KFlatResolution.hasExactColimitsOfShape_discrete R β
  let cofan (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ) :
      Cofan fun b : β ↦ ((Tensor.sheafTensor R).obj (F.X b.val.1)).obj (K.X b.val.2) :=
    Cofan.mk ((T.obj K).X n) fun b ↦ HomologicalComplex.ιMapBifunctor F K (Tensor.sheafTensor R)
      (ComplexShape.up ℤ) b.val.1 b.val.2 n b.property
  have hcofan (K) : IsColimit (cofan K) :=
    (((Tensor.sheafTensor R).mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj F).obj K |>.toGradedObject.isColimitCofanMapObj
        (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) n
  exact shortExact_coproduct
    (fun b : β ↦ (S.map (HomologicalComplex.eval _ (ComplexShape.up ℤ) b.val.2)).map
      ((Tensor.sheafTensor R).obj (F.X b.val.1)))
    (fun b ↦ shortExact_map_sheafTensor_obj R _
      (hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℤ) b.val.2)) (hflat b.val.2) _)
    (hcofan S.X₁) (hcofan S.X₂) (hcofan S.X₃) ((T.map S.f).f n) ((T.map S.g).f n)
    (congrArg (HomologicalComplex.Hom.f · n) (S.map T).zero)
    (fun b ↦ ι_comp_tensorComplex_map R F S.X₁ S.X₂ S.f b.val.1 b.val.2 n b.property)
    fun b ↦ ι_comp_tensorComplex_map R F S.X₂ S.X₃ S.g b.val.1 b.val.2 n b.property

variable (S : ShortComplex (CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ))

/-- Let `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` be a short exact sequence of complexes of `O`-modules such that `K₃`
has flat terms. If `K₂` and `K₃` are K-flat, then so is `K₁`. -/
@[stacks 0G7B "left complex"]
theorem kFlat_left_of_shortExact (hS : S.ShortExact)
    (hflat : ∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (S.X₃.X i))
    (h₂ : SheafOfModules.KFlat R S.X₂) (h₃ : SheafOfModules.KFlat R S.X₃) :
    SheafOfModules.KFlat R S.X₁ := fun F hF ↦
  acyclic_X₁_of_shortExact _ (shortExact_tensorComplex R F S hS hflat) (h₂ F hF) (h₃ F hF)

/-- Let `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` be a short exact sequence of complexes of `O`-modules such that `K₃`
has flat terms. If `K₁` and `K₂` are K-flat, then so is `K₃`. -/
@[stacks 0G7B "right complex"]
theorem kFlat_right_of_shortExact (hS : S.ShortExact)
    (hflat : ∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (S.X₃.X i))
    (h₁ : SheafOfModules.KFlat R S.X₁) (h₂ : SheafOfModules.KFlat R S.X₂) :
    SheafOfModules.KFlat R S.X₃ := fun F hF ↦
  acyclic_X₃_of_shortExact _ (shortExact_tensorComplex R F S hS hflat) (h₁ F hF) (h₂ F hF)

end DCAG.SheafOfModules.KFlatTwoOutOfThree

end
