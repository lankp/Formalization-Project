/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPullbackCommutative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraPullback
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Commutative multiplication in degree one and pullback
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry TensorProduct PresheafOfModules
open DCAG.PresheafOfModules.ChangeOfRings
open DCAG.Sheaves.BilinearChangeOfRings
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.GradedAlgebraInverseImage

namespace DCAG.Sheaves.BilinearChangeOfRings

universe v u w

/-- The extension of scalars of a symmetric bilinear map is symmetric. -/
lemma baseChange₂_comm {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (b : M →ₗ[R] M →ₗ[R] P) (hb : ∀ m n : M, b m n = b n m) (x y : S ⊗[R] M) :
    baseChange₂ (S := S) b x y = baseChange₂ (S := S) b y x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | tmul c n => rw [baseChange₂_tmul, baseChange₂_tmul, mul_comm, hb]
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add (baseChange₂ (S := S) b) y₁ y₂, LinearMap.add_apply, ← h₁, ← h₂,
        map_add (baseChange₂ (S := S) b (a ⊗ₜ[R] m)) y₁ y₂]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add (baseChange₂ (S := S) b) x₁ x₂, LinearMap.add_apply, h₁, h₂,
      map_add (baseChange₂ (S := S) b y) x₁ x₂]

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)
  {M P : PMod O₁}

/-- The extension of scalars of a symmetric bilinear map of presheaves of modules is symmetric, over
an object. -/
lemma cofApp_comm (β : DCAG.BilinearMap M M P)
    (hβ : ∀ (X : Cᵒᵖ) (x y : M.obj X), β.app X x y = β.app X y x) (X : Cᵒᵖ)
    (x y : cofObj θ M X) : cofApp θ β X x y = cofApp θ β X y x := by
  let := (θ.app X).hom.toAlgebra
  exact baseChange₂_comm (S := O₂.obj X) (bilAt β X) (fun m n ↦ hβ X m n) x y

/-- The extension of scalars of a symmetric bilinear map of presheaves of modules is symmetric. -/
lemma cofBil_app_comm (β : DCAG.BilinearMap M M P)
    (hβ : ∀ (X : Cᵒᵖ) (x y : M.obj X), β.app X x y = β.app X y x) (X : Cᵒᵖ)
    (x y : ((changeOfRings θ).obj M).obj X) :
    (cofBil θ β).app X x y = (cofBil θ β).app X y x :=
  cofApp_comm θ β hβ X x y

end DCAG.Sheaves.BilinearChangeOfRings

namespace DCAG.GradedAlgebra

universe v u t a

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {P : ℤ → PresheafOfModules.{a} R₀} (A : GradedAlgebra P)

/-- If sections of degree one of a presheaf of graded algebras commute, then so do those of its
sheafification. -/
theorem sheafify_mul_one_one_comm
    (hc : ∀ (X : Cᵒᵖ) (x y : (P 1).obj X),
      (A.mul 1 1).app X x y = (A.mul 1 1).app X y x)
    (U : Cᵒᵖ) (s u : ((A.sheafify α).piece 1).val.obj U) :
    ((A.sheafify α).mul 1 1).app U s u = ((A.sheafify α).mul 1 1).app U u s := by
  have hid : A.sheafifyGen α (𝟙 (P 1)) = 𝟙 ((A.sheafify α).piece 1) :=
    (sheafification α).map_id (P 1)
  have h := A.pairwiseCommutes_sheafifyGen α (gen := 𝟙 (P 1)) hc
  rw [hid] at h
  exact h U s u

end DCAG.GradedAlgebra

namespace DCAG.Sheaves.GradedAlgebraInverseImage

universe t w w' v u v' u'

section Operations

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget RingCat.{w'})] [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  {O : Sheaf K RingCat.{w'}} (A : SheafOfModules.GradedAlgebra.{w', w'} O)

omit [K.HasSheafCompose (forget RingCat.{w'})] in
/-- If sections of degree `i` commute, then their multiplication is a symmetric morphism of sheaves
of sets. -/
lemma mulSheafHom_comm (i : ℤ)
    (hc : ∀ (X : Dᵒᵖ) (x y : (A.piece i).val.obj X),
      (A.mul i i).app X x y = (A.mul i i).app X y x) :
    (prod.lift prod.snd prod.fst :
          pieceSheaf A i ⨯ pieceSheaf A i ⟶ pieceSheaf A i ⨯ pieceSheaf A i) ≫
        mulSheafHom A i i =
      mulSheafHom A i i := by
  refine hom_ext_sections fun V s ↦ ?_
  have hs : s = Functor.prodObjMk ((sectionsFunctor K V).map prod.fst s)
      ((sectionsFunctor K V).map prod.snd s) :=
    (Functor.prodObjMk_map_fst_map_snd s).symm
  rw [Functor.map_comp_apply, Functor.map_lift_apply, sections_mulSheafHom]
  conv_rhs => rw [hs]
  rw [sections_mulSheafHom]
  exact hc V _ _

end Operations

section Transport

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  {O : Sheaf K RingCat.{w'}} (A : SheafOfModules.GradedAlgebra.{w', w'} O)

omit [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The transport of a sheaf of graded algebras along a functor preserves commutativity in degree
`i`. -/
theorem transportMulApp_comm (i : ℤ)
    (hc : ∀ (X : Dᵒᵖ) (x y : (A.piece i).val.obj X),
      (A.mul i i).app X x y = (A.mul i i).app X y x)
    (X : Cᵒᵖ) (x y : (transportSections J Φ X).obj (pieceSheaf A i)) :
    transportMulApp J Φ A i i X x y = transportMulApp J Φ A i i X y x := by
  have hm := mulSheafHom_comm A i hc
  change (transportSections J Φ X).map (mulSheafHom A i i) (Functor.prodObjMk x y) =
    (transportSections J Φ X).map (mulSheafHom A i i) (Functor.prodObjMk y x)
  conv_lhs => rw [← hm]
  rw [Functor.map_comp_apply, Functor.map_lift_apply, Functor.map_snd_prodObjMk,
    Functor.map_fst_prodObjMk]

/-- The transport of a sheaf of graded algebras along a functor preserves commutativity in degree
one. -/
theorem transportGradedAlgebra_mul_one_one_comm
    (hc : ∀ (X : Dᵒᵖ) (x y : (A.piece 1).val.obj X),
      (A.mul 1 1).app X x y = (A.mul 1 1).app X y x)
    (X : Cᵒᵖ) (x y : ((transportGradedAlgebra J Φ A).piece 1).val.obj X) :
    ((transportGradedAlgebra J Φ A).mul 1 1).app X x y =
      ((transportGradedAlgebra J Φ A).mul 1 1).app X y x :=
  transportMulApp_comm J Φ A 1 hc X x y

end Transport

section InverseImage

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'}) (A : SheafOfModules.GradedAlgebra.{w', w'} O)

/-- The inverse image of a sheaf of graded algebras preserves commutativity in degree one. -/
theorem inverseImageGradedAlgebra_mul_one_one_comm
    (hc : ∀ (X : Dᵒᵖ) (x y : (A.piece 1).val.obj X),
      (A.mul 1 1).app X x y = (A.mul 1 1).app X y x)
    (X : Cᵒᵖ) (x y : ((inverseImageGradedAlgebra f O A).piece 1).val.obj X) :
    ((inverseImageGradedAlgebra f O A).mul 1 1).app X x y =
      ((inverseImageGradedAlgebra f O A).mul 1 1).app X y x := by
  have : PreservesFiniteLimits f.inverseImage := f.preservesFiniteLimits
  exact transportGradedAlgebra_mul_one_one_comm J f.inverseImage A hc X x y

end InverseImage

end DCAG.Sheaves.GradedAlgebraInverseImage

namespace DCAG.Sheaves.GradedAlgebraExtendScalars

universe v u w

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)
  (J : GrothendieckTopology C)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf O₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf O₂))
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Extension of scalars of a sheaf of graded algebras preserves commutativity in degree one. -/
theorem extendScalarsGradedAlgebra_mul_one_one_comm
    (B : SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁))
    (hc : ∀ (X : Cᵒᵖ) (x y : (B.piece 1).val.obj X),
      (B.mul 1 1).app X x y = (B.mul 1 1).app X y x)
    (U : Cᵒᵖ) (s u : ((extendScalarsGradedAlgebra θ J h₁ h₂ B).piece 1).val.obj U) :
    ((extendScalarsGradedAlgebra θ J h₁ h₂ B).mul 1 1).app U s u =
      ((extendScalarsGradedAlgebra θ J h₁ h₂ B).mul 1 1).app U u s :=
  DCAG.GradedAlgebra.sheafify_mul_one_one_comm
    (𝟙 (commRingSheaf J O₂ h₂).obj)
    (changeOfRingsGradedAlgebra θ (forgetSheaf J h₁ B))
    (fun X x y ↦ cofBil_app_comm θ (B.mul 1 1) hc X x y) U s u

end DCAG.Sheaves.GradedAlgebraExtendScalars

namespace DCAG.Sheaves.GradedAlgebraPullback

universe w v u

variable {X Y : RingedTopos.{v, u, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The pullback of a sheaf of graded algebras preserves commutativity in degree one. -/
theorem toposPullbackGradedAlgebra_mul_one_one_comm
    (B : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (hc : ∀ (V : Y.Cᵒᵖ) (x y : (B.piece 1).val.obj V),
      (B.mul 1 1).app V x y = (B.mul 1 1).app V y x)
    (U : X.Cᵒᵖ) (s u : ((toposPullbackGradedAlgebra f B).piece 1).val.obj U) :
    ((toposPullbackGradedAlgebra f B).mul 1 1).app U s u =
      ((toposPullbackGradedAlgebra f B).mul 1 1).app U u s := by
  refine DCAG.Sheaves.GradedAlgebraExtendScalars.extendScalarsGradedAlgebra_mul_one_one_comm
    (fSharpCommRing f) X.J _ _
    (inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B) ?_ U s u
  exact fun V x y ↦
    inverseImageGradedAlgebra_mul_one_one_comm f.toToposHom
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B hc V x y

end DCAG.Sheaves.GradedAlgebraPullback
