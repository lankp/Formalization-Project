/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras

/-!
# Universal properties of sheafified graded algebras

## Main definitions

* `DCAG.GradedAlgebra.UnitalHom`: homomorphisms of graded algebras of presheaves of modules.
* `SheafOfModules.tensorPowerSheafifyIso`: the sheafification of a family of presheaves of modules
  with the recursion of the tensor powers is the family of tensor powers of the sheafification.

## Main results

* `DCAG.GradedAlgebra.isUniversal_sheafify`: the sheafification of a graded algebra with a universal
  property for restrictions of scalars has the universal property for sheaves.
* `DCAG.GradedAlgebra.isTensorAlgebra_sheafify`, `DCAG.GradedAlgebra.isExteriorAlgebra_sheafify`,
  `DCAG.GradedAlgebra.isSymmetricAlgebra_sheafify`: this statement for tensor, exterior and
  symmetric algebras.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules

open scoped TensorProduct

universe v u t a w

/-! ### Congruence and extensionality on sections -/

namespace SheafOfModules

section Congr

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- An equation between morphisms of sheaves of modules, read on sections. -/
theorem hom_congr_app_apply {M N : SheafOfModules.{a} R} {φ ψ : M ⟶ N} (h : φ = ψ) (X : Cᵒᵖ)
    (x : M.val.obj X) : φ.val.app X x = ψ.val.app X x := by rw [h]

/-- The inverse of an isomorphism of sheaves of modules undoes it on sections. -/
theorem iso_inv_hom_app_apply {M N : SheafOfModules.{a} R} (e : M ≅ N) (X : Cᵒᵖ)
    (x : M.val.obj X) : e.inv.val.app X (e.hom.val.app X x) = x :=
  hom_congr_app_apply e.hom_inv_id X x

end Congr

end SheafOfModules

/-! ### Homomorphisms of graded algebras of presheaves of modules -/

namespace DCAG

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}} {ι : Type} [AddMonoid ι]
  {P Q S : ι → PresheafOfModules.{a} R}

/-- A homomorphism of graded algebras of presheaves of modules: a morphism of presheaves of modules
in each degree, preserving products of homogeneous local sections. -/
structure GradedAlgebra.Hom (A : GradedAlgebra P) (B : GradedAlgebra Q) where
  /-- The morphism of presheaves of modules in each degree. -/
  app (n : ι) : P n ⟶ Q n
  /-- Products of homogeneous local sections are preserved. -/
  map_mul (i j : ι) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X) :
    PresheafOfModules.Hom.app (app (i + j)) X ((A.mul i j).app X x y) =
      (B.mul i j).app X (PresheafOfModules.Hom.app (app i) X x)
        (PresheafOfModules.Hom.app (app j) X y)

/-- A unital homomorphism of graded algebras of presheaves of modules: a `Hom` which in addition
carries the degree-zero unit to the degree-zero unit. -/
structure GradedAlgebra.UnitalHom (A : GradedAlgebra P) (B : GradedAlgebra Q)
    extends GradedAlgebra.Hom A B where
  /-- The degree-zero unit is preserved. -/
  map_one (X : Cᵒᵖ) :
    PresheafOfModules.Hom.app (toHom.app 0) X (A.one.eval X) = B.one.eval X

namespace GradedAlgebra

variable {A : GradedAlgebra P} {B : GradedAlgebra Q} {D : GradedAlgebra S}

/-- Two homomorphisms of graded algebras of presheaves of modules are equal if they are equal in
every degree. -/
@[ext]
theorem Hom.ext {f g : Hom A B} (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g; congr; funext n; exact h n

/-- Two unital homomorphisms of graded algebras are equal if they are equal in every degree. -/
@[ext]
theorem UnitalHom.ext {f g : UnitalHom A B} (h : ∀ n, f.app n = g.app n) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := Hom.ext h
  rfl

end GradedAlgebra

end DCAG

/-! ### Restriction of scalars of a sheaf of graded algebras -/

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}}

/-- A sheaf of graded algebras over `R`, read as a graded algebra of presheaves of `R₀`-modules
along `α : R₀ ⟶ R.obj`. -/
noncomputable def restrictScalars (B : GradedAlgebra.{t, a} R) (α : R₀ ⟶ R.obj) :
    DCAG.GradedAlgebra (fun n : ℤ =>
      (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).obj (B.piece n)) where
  mul i j :=
    { app := fun X => (B.mul i j).app X
      map_smul_left := fun X r x y => (B.mul i j).map_smul_left X (α.app X r) x y
      map_smul_right := fun X r x y => (B.mul i j).map_smul_right X (α.app X r) x y
      naturality := fun f x y => (B.mul i j).naturality f x y }
  one := PresheafOfModules.sectionsMk (fun X => B.one.eval X) fun {_ _} f =>
    PresheafOfModules.sections_property B.one f
  mul_assoc i j k X x y z := B.mul_assoc i j k X x y z
  one_mul i X x := B.one_mul i X x
  mul_one i X x := B.mul_one i X x

end SheafOfModules.GradedAlgebra

/-! ### Sections of a sheafification -/

namespace PresheafOfModules

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- Two morphisms out of the sheafification of a presheaf of modules are equal if they agree on the
images of its sections. -/
theorem sheafification_hom_ext_apply {M : PresheafOfModules.{a} R₀} {N : SheafOfModules.{a} R}
    {f g : (sheafification α).obj M ⟶ N}
    (h : ∀ (X : Cᵒᵖ) (s : M.obj X),
      f.val.app X (PresheafOfModules.Hom.app (sheafifyUnit α M) X s) =
        g.val.app X (PresheafOfModules.Hom.app (sheafifyUnit α M) X s)) : f = g :=
  sheafification_hom_ext (PresheafOfModules.hom_ext fun X =>
    ModuleCat.hom_ext (LinearMap.ext fun s => h X s))

/-- The sheafification of a presheaf of modules with no nonzero sections has no nonzero sections. -/
theorem sheafification_section_eq_zero (M : PresheafOfModules.{a} R₀)
    (hM : ∀ (X : Cᵒᵖ) (m : M.obj X), m = 0) {X : Cᵒᵖ}
    (s : ((sheafification α).obj M).val.obj X) : s = 0 := by
  refine DCAG.eq_of_isSeparated ((sheafification α).obj M) (DCAG.liftSieve_mem α M s) ?_
  rintro Y f ⟨m, hm⟩
  have hm' : PresheafOfModules.Hom.app (sheafifyUnit α M) (op Y) m =
    ((sheafification α).obj M).val.map f.op s := hm
  rw [← hm', hM (op Y) m, map_zero]
  exact (map_zero _).symm

end Sheafify

end PresheafOfModules

/-! ### The universal property of a sheafified graded algebra -/

namespace DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {P : ℤ → PresheafOfModules.{a} R₀} (A : GradedAlgebra P)
  {B : SheafOfModules.GradedAlgebra.{t, a} R}

/-- A unital homomorphism out of a sheafified graded algebra, restricted along the sheafification
units. -/
noncomputable def restrictUnitalHom
    (h : SheafOfModules.GradedAlgebra.UnitalHom (A.sheafify α) B) :
    UnitalHom A (B.restrictScalars α) where
  app n := sheafifyUnit α (P n) ≫
    (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).map (h.app n)
  map_mul i j X x y := by
    have hm := h.map_mul i j X (PresheafOfModules.Hom.app (sheafifyUnit α (P i)) X x)
      (PresheafOfModules.Hom.app (sheafifyUnit α (P j)) X y)
    rw [A.sheafify_mul_unit α i j X x y] at hm
    exact hm
  map_one X := by
    have hm := h.map_one X
    rw [A.sheafify_one_eval α X] at hm
    exact hm

/-- In degree `n`, `A.restrictUnitalHom α h` sends a section `s` to the image under `h.app n` of
its image in the sheafification. -/
@[simp]
theorem restrictUnitalHom_app_apply
    (h : SheafOfModules.GradedAlgebra.UnitalHom (A.sheafify α) B) (n : ℤ) (X : Cᵒᵖ)
    (s : (P n).obj X) :
    PresheafOfModules.Hom.app ((A.restrictUnitalHom α h).app n) X s =
      (h.app n).val.app X (PresheafOfModules.Hom.app (sheafifyUnit α (P n)) X s) := rfl

/-- A degree in which the sectionwise algebra has no sections is a degree in which its
sheafification has none. -/
theorem sheafify_piece_eq_zero (n : ℤ) (hP : ∀ (X : Cᵒᵖ) (m : (P n).obj X), m = 0) (X : Cᵒᵖ)
    (x : ((A.sheafify α).piece n).val.obj X) : x = 0 :=
  PresheafOfModules.sheafification_section_eq_zero α (P n) hP x

section Universal

variable {F : PresheafOfModules.{a} R₀} (gen : F ⟶ P 1)
  (Pr : ∀ B : SheafOfModules.GradedAlgebra.{t, a} R,
    ((sheafification α).obj F ⟶ B.piece 1) → Prop)

/-- Let `A` be a graded algebra of presheaves of modules with a generator from `F` and `Pr` a
property of generators. If the generator of the sheafification of `A` has `Pr`, and `A` maps
uniquely to the restriction of scalars of every sheaf of graded algebras with a generator with `Pr`,
then the sheafification of `A` is universal for `Pr`. -/
theorem isUniversal_sheafify
    (hgen : Pr (A.sheafify α) (A.sheafifyGen α gen))
    (huniv : ∀ (B : SheafOfModules.GradedAlgebra.{t, a} R)
      (κ : (sheafification α).obj F ⟶ B.piece 1), Pr B κ →
      ∃! g : UnitalHom A (B.restrictScalars α), ∀ (X : Cᵒᵖ) (s : F.obj X),
        PresheafOfModules.Hom.app (g.app 1) X (PresheafOfModules.Hom.app gen X s) =
          κ.val.app X (PresheafOfModules.Hom.app (sheafifyUnit α F) X s)) :
    SheafOfModules.GradedAlgebra.IsUniversal Pr (A.sheafify α) (A.sheafifyGen α gen) := by
  refine ⟨hgen, fun B κ hκ => ?_⟩
  obtain ⟨g, hg, hgu⟩ := huniv B κ hκ
  obtain ⟨hh, hhspec, hhu⟩ := A.existsUnique_desc α g.app g.map_mul g.map_one
  refine ⟨hh, sheafification_hom_ext_apply α fun X s => ?_, fun h' hh' => ?_⟩
  · rw [show (A.sheafifyGen α gen ≫ hh.app 1).val.app X
        (PresheafOfModules.Hom.app (sheafifyUnit α F) X s) =
      (hh.app 1).val.app X ((A.sheafifyGen α gen).val.app X
        (PresheafOfModules.Hom.app (sheafifyUnit α F) X s)) from rfl,
      A.sheafifyGen_unit α gen X s, hhspec 1 X (PresheafOfModules.Hom.app gen X s), hg X s]
  · have hgg : A.restrictUnitalHom α h' = g := hgu _ fun X s => by
      rw [restrictUnitalHom_app_apply, ← A.sheafifyGen_unit α gen X s]
      exact SheafOfModules.hom_congr_app_apply hh' X
        (PresheafOfModules.Hom.app (sheafifyUnit α F) X s)
    exact hhu h' fun n X s => by subst hgg; rfl

/-- The sheafification of a graded algebra that maps uniquely to all restrictions of scalars is the
tensor algebra of the sheafification of its generators. -/
theorem isTensorAlgebra_sheafify
    (huniv : ∀ (B : SheafOfModules.GradedAlgebra.{t, a} R)
      (κ : (sheafification α).obj F ⟶ B.piece 1),
      ∃! g : UnitalHom A (B.restrictScalars α), ∀ (X : Cᵒᵖ) (s : F.obj X),
        PresheafOfModules.Hom.app (g.app 1) X (PresheafOfModules.Hom.app gen X s) =
          κ.val.app X (PresheafOfModules.Hom.app (sheafifyUnit α F) X s)) :
    SheafOfModules.GradedAlgebra.IsTensorAlgebra (A.sheafify α) (A.sheafifyGen α gen) :=
  A.isUniversal_sheafify α gen (fun _ _ => True) trivial fun B κ _ => huniv B κ

/-- The exterior-algebra instance of `DCAG.GradedAlgebra.isUniversal_sheafify`. -/
theorem isExteriorAlgebra_sheafify
    (hsq : ∀ (X : Cᵒᵖ) (x : F.obj X),
      (A.mul 1 1).app X (PresheafOfModules.Hom.app gen X x)
        (PresheafOfModules.Hom.app gen X x) = 0)
    (huniv : ∀ (B : SheafOfModules.GradedAlgebra.{t, a} R)
      (κ : (sheafification α).obj F ⟶ B.piece 1),
      SheafOfModules.GradedAlgebra.SquareZero κ →
      ∃! g : UnitalHom A (B.restrictScalars α), ∀ (X : Cᵒᵖ) (s : F.obj X),
        PresheafOfModules.Hom.app (g.app 1) X (PresheafOfModules.Hom.app gen X s) =
          κ.val.app X (PresheafOfModules.Hom.app (sheafifyUnit α F) X s)) :
    SheafOfModules.GradedAlgebra.IsExteriorAlgebra (A.sheafify α) (A.sheafifyGen α gen) :=
  A.isUniversal_sheafify α gen (fun _ κ => SheafOfModules.GradedAlgebra.SquareZero κ)
    (A.squareZero_sheafifyGen α gen hsq) huniv

/-- The symmetric-algebra instance of `DCAG.GradedAlgebra.isUniversal_sheafify`. -/
theorem isSymmetricAlgebra_sheafify
    (hc : ∀ (X : Cᵒᵖ) (x y : F.obj X),
      (A.mul 1 1).app X (PresheafOfModules.Hom.app gen X x)
          (PresheafOfModules.Hom.app gen X y) =
        (A.mul 1 1).app X (PresheafOfModules.Hom.app gen X y)
          (PresheafOfModules.Hom.app gen X x))
    (huniv : ∀ (B : SheafOfModules.GradedAlgebra.{t, a} R)
      (κ : (sheafification α).obj F ⟶ B.piece 1),
      SheafOfModules.GradedAlgebra.PairwiseCommutes κ →
      ∃! g : UnitalHom A (B.restrictScalars α), ∀ (X : Cᵒᵖ) (s : F.obj X),
        PresheafOfModules.Hom.app (g.app 1) X (PresheafOfModules.Hom.app gen X s) =
          κ.val.app X (PresheafOfModules.Hom.app (sheafifyUnit α F) X s)) :
    SheafOfModules.GradedAlgebra.IsSymmetricAlgebra (A.sheafify α) (A.sheafifyGen α gen) :=
  A.isUniversal_sheafify α gen (fun _ κ => SheafOfModules.GradedAlgebra.PairwiseCommutes κ)
    (A.pairwiseCommutes_sheafifyGen α gen hc) huniv

end Universal

end DCAG.GradedAlgebra

/-! ### The tensor-power comparison -/

namespace PresheafOfModules

section Bridges

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj)
  [Presheaf.IsLocallyInjective J (toRingCatMap J a)]
  [Presheaf.IsLocallySurjective J (toRingCatMap J a)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The tensor product bifunctor on sheaves of modules, on a morphism, read on the unit image of a
pure tensor. -/
theorem tensorSheafBifunctor_map_unit_tmul
    {M₁ M₂ N₁ N₂ : SheafOfModules.{w} (toRingCat J Osharp)} (fg : (M₁, N₁) ⟶ (M₂, N₂))
    (X : Cᵒᵖ) (x : M₁.val.obj X) (y : N₁.val.obj X) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).map fg.1).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj _).map fg.2)).val.app X
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
          (PresheafOfModules.tensorObj M₁.val N₁.val)) X (x ⊗ₜ y)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
          (PresheafOfModules.tensorObj M₂.val N₂.val)) X
        (fg.1.val.app X x ⊗ₜ fg.2.val.app X y) := by
  refine (hom_congr_apply
    (congrArg (SheafOfModules.forget
      (DCAG.SheafOfModules.Tensor.ringSheaf Osharp)).map
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Osharp fg.1 fg.2)) X
    (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
        (tensorObj M₁.val N₁.val)) X (x ⊗ₜ y))).trans ?_
  refine (DCAG.SheafOfModules.Tensor.unit_naturality_apply
    (tensorHom fg.1.val fg.2.val) X (x ⊗ₜ y)).trans ?_
  exact congrArg (fun z => Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      Osharp).unit.app (PresheafOfModules.tensorObj M₂.val N₂.val)) X z)
    (tensorHom_tmul fg.1.val fg.2.val X x y)

/-- The inverse of `sheafificationTensorIso` sends the image of `x ⊗ₜ y` to the tensor product of
the images of `x` and `y`. -/
theorem sheafificationTensorIso_inv_unit_tmul
    (F G : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))
    (X : Cᵒᵖ) (x : F.obj X) (y : G.obj X) :
    ((sheafificationTensorIso J a).app (F, G)).inv.val.app X
        (Hom.app (moduleSheafificationUnit J a (tensorObj F G)) X (x ⊗ₜ y)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
          (PresheafOfModules.tensorObj ((moduleSheafification J a).obj F).val
            ((moduleSheafification J a).obj G).val)) X
        (Hom.app (moduleSheafificationUnit J a F) X x ⊗ₜ
          Hom.app (moduleSheafificationUnit J a G) X y) := by
  rw [← sheafificationTensorIso_hom_unit_tmul J a F G X x y]
  exact SheafOfModules.iso_inv_hom_app_apply ((sheafificationTensorIso J a).app (F, G)) X _

end Bridges

end PresheafOfModules

namespace SheafOfModules

section TensorPower

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj)
  [Presheaf.IsLocallyInjective J (toRingCatMap J a)]
  [Presheaf.IsLocallySurjective J (toRingCatMap J a)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The sheafified sectionwise tensor powers are the tensor powers. -/
noncomputable def tensorPowerSheafifyIso
    {Q : ℕ → PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat)}
    {F : SheafOfModules.{w} (toRingCat J Osharp)}
    (e0 : (moduleSheafification J a).obj (Q 0) ≅ SheafOfModules.unit (toRingCat J Osharp))
    (e1 : (moduleSheafification J a).obj (Q 1) ≅ F)
    (e2 : ∀ n : ℕ, Q (n + 2) ≅ tensorObj (Q 1) (Q (n + 1))) :
    ∀ n : ℕ, (moduleSheafification J a).obj (Q n) ≅ tensorPower J F n
  | 0 => e0
  | 1 => e1
  | (n + 2) =>
      (moduleSheafification J a).mapIso (e2 n) ≪≫
        ((sheafificationTensorIso J a).app (Q 1, Q (n + 1))).symm ≪≫
          (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).mapIso e1).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj _).mapIso (tensorPowerSheafifyIso e0 e1
          e2 (n + 1)))

variable {Q : ℕ → PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat)}
  {F : SheafOfModules.{w} (toRingCat J Osharp)}
  (e0 : (moduleSheafification J a).obj (Q 0) ≅ SheafOfModules.unit (toRingCat J Osharp))
  (e1 : (moduleSheafification J a).obj (Q 1) ≅ F)
  (e2 : ∀ n : ℕ, Q (n + 2) ≅ tensorObj (Q 1) (Q (n + 1)))

/-- The isomorphism `tensorPowerSheafifyIso` in degree `n + 2` in terms of that in degree `n + 1`,
on sections. -/
theorem tensorPowerSheafifyIso_add_two_hom_apply (n : ℕ) (X : Cᵒᵖ)
    (t : ((moduleSheafification J a).obj (Q (n + 2))).val.obj X) :
    (tensorPowerSheafifyIso J a e0 e1 e2 (n + 2)).hom.val.app X t =
      (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).map e1.hom).app _ ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj _).map
            (tensorPowerSheafifyIso J a e0 e1 e2 (n + 1)).hom).val.app X
        (((sheafificationTensorIso J a).app (Q 1, Q (n + 1))).inv.val.app X
          (((moduleSheafification J a).map (e2 n).hom).val.app X t)) := rfl

/-- If a section of `Q (n + 2)` corresponds to `x ⊗ₜ y`, then `tensorPowerSheafifyIso` sends its
image to the tensor product of the images of `x` and `y`. -/
theorem tensorPowerSheafifyIso_add_two_unit (n : ℕ) (X : Cᵒᵖ) (z : (Q (n + 2)).obj X)
    (x : (Q 1).obj X) (y : (Q (n + 1)).obj X)
    (hz : PresheafOfModules.Hom.app (e2 n).hom X z = x ⊗ₜ y) :
    (tensorPowerSheafifyIso J a e0 e1 e2 (n + 2)).hom.val.app X
        (PresheafOfModules.Hom.app (moduleSheafificationUnit J a (Q (n + 2))) X z) =
      PresheafOfModules.Hom.app
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
          (PresheafOfModules.tensorObj F.val (tensorPower J F (n + 1)).val)) X
        (e1.hom.val.app X
            (PresheafOfModules.Hom.app (moduleSheafificationUnit J a (Q 1)) X x) ⊗ₜ
          (tensorPowerSheafifyIso J a e0 e1 e2 (n + 1)).hom.val.app X
            (PresheafOfModules.Hom.app (moduleSheafificationUnit J a (Q (n + 1))) X y)) := by
  have h1 := (unit_naturality_apply (α := toRingCatMap J a) (e2 n).hom X z).trans
    (congrArg
      (fun z => PresheafOfModules.Hom.app
        (moduleSheafificationUnit J a (tensorObj (Q 1) (Q (n + 1)))) X z) hz)
  refine (tensorPowerSheafifyIso_add_two_hom_apply J a e0 e1 e2 n X _).trans ?_
  rw [h1, sheafificationTensorIso_inv_unit_tmul]
  exact tensorSheafBifunctor_map_unit_tmul J
    (Iso.prod e1 (tensorPowerSheafifyIso J a e0 e1 e2 (n + 1))).hom X _ _

end TensorPower

end SheafOfModules
