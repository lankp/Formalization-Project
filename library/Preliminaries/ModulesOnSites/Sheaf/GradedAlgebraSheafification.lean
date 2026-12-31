/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras

/-!
# Sheafification of graded algebras of presheaves of modules

## Main definitions

* `DCAG.GradedAlgebra.sheafify`: the graded algebra structure on the sheafifications of the
  homogeneous parts of a graded algebra.
* `DCAG.GradedAlgebra.sheafifyGradedHom`: the sheafification of a homomorphism of graded algebras.

## Main results

* `DCAG.GradedAlgebra.existsUnique_desc`: the universal property of the sheafification.
* `DCAG.GradedAlgebra.pairwiseCommutes_sheafifyGen`, `DCAG.GradedAlgebra.squareZero_sheafifyGen`: if
  the generators in degree one commute, or have square zero, then so do their images.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory Opposite PresheafOfModules

universe v u t a

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The sheafification of a presheaf of modules, read again as a presheaf of `R₀`-modules by
restriction of scalars: the codomain of the sheafification unit. -/
noncomputable abbrev sheafifyRestrict (M : PresheafOfModules.{a} R₀) :
    PresheafOfModules.{a} R₀ :=
  (SheafOfModules.forget R ⋙ restrictScalars α).obj ((sheafification α).obj M)

/-- The unit of the sheafification adjunction for presheaves of modules. -/
noncomputable abbrev sheafifyUnit (M : PresheafOfModules.{a} R₀) : M ⟶ sheafifyRestrict α M :=
  (sheafificationAdjunction α).unit.app M

end PresheafOfModules

namespace DCAG

section Heq

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Degreewise congruence along an equality of degrees. -/
theorem heq_apply {ι : Type*} (F G : ι → Type a) (g : ∀ i, F i → G i) {i j : ι} (hij : i = j)
    {x : F i} {y : F j} (hxy : HEq x y) : HEq (g i x) (g j y) := by
  subst hij
  exact heq_of_eq (congrArg (g i) (eq_of_heq hxy))

/-- Two sections of a sheaf of modules are equal if their restrictions along a covering sieve are.
-/
theorem eq_of_isSeparated (M : SheafOfModules.{a} R) {X : Cᵒᵖ} {u v : M.val.obj X}
    {S : Sieve X.unop} (hS : S ∈ J X.unop)
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.val.map f.op u = M.val.map f.op v) : u = v :=
  M.isSheaf.isSeparated _ _ hS u v fun _ f hf => h f hf

/-- Two sections of two equal sheaves of modules are equal if their restrictions along a covering
sieve are. -/
theorem heq_of_isSeparated {M N : SheafOfModules.{a} R} (hMN : M = N) {X : Cᵒᵖ}
    {u : M.val.obj X} {v : N.val.obj X} {S : Sieve X.unop} (hS : S ∈ J X.unop)
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → HEq (M.val.map f.op u) (N.val.map f.op v)) :
    HEq u v := by
  subst hMN
  exact heq_of_eq (M.isSheaf.isSeparated _ _ hS u v fun _ f hf => eq_of_heq (h f hf))

end Heq

section Lift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The sieve of local lifts of a section of a sheafified presheaf of modules along the
sheafification unit. -/
noncomputable abbrev liftSieve (M : PresheafOfModules.{a} R₀) {X : Cᵒᵖ}
    (s : (sheafifyRestrict α M).obj X) : Sieve X.unop :=
  Presheaf.imageSieve ((toPresheaf R₀).map (sheafifyUnit α M)) s

/-- A section of a sheafified presheaf of modules lifts along the sheafification unit on a
covering sieve: the unit is locally surjective. -/
theorem liftSieve_mem (M : PresheafOfModules.{a} R₀) {X : Cᵒᵖ}
    (s : (sheafifyRestrict α M).obj X) : liftSieve α M s ∈ J X.unop :=
  Presheaf.imageSieve_mem J ((toPresheaf R₀).map (sheafifyUnit α M)) s

/-- Membership in `DCAG.liftSieve` is the existence of a local lift along the unit. -/
theorem exists_lift_of_liftSieve (M : PresheafOfModules.{a} R₀) {X : Cᵒᵖ}
    (s : (sheafifyRestrict α M).obj X) {Y : C} (f : Y ⟶ X.unop) (hf : liftSieve α M s f) :
    ∃ m : M.obj (op Y), Hom.app (sheafifyUnit α M) (op Y) m =
      (sheafifyRestrict α M).map f.op s := hf

/-- `DCAG.exists_lift_of_liftSieve`, with the section and restriction written in the
sheafified presheaf of modules. -/
private theorem exists_unit_eq_map_of_liftSieve {M : PresheafOfModules.{a} R₀} {X : Cᵒᵖ}
    {s : ((sheafification α).obj M).val.obj X} {Y : C} {f : Y ⟶ X.unop}
    (hf : liftSieve α M s f) :
    ∃ m : M.obj (op Y), Hom.app (sheafifyUnit α M) (op Y) m =
      ((sheafification α).obj M).val.map f.op s :=
  hf

end Lift

namespace GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {P : ℤ → PresheafOfModules.{a} R₀} (A : GradedAlgebra P)

/-- The multiplication of a graded algebra of presheaves of modules, followed by the
sheafification unit of the target. -/
noncomputable def mulUnit (i j : ℤ) :
    BilinearMap (P i) (P j) (sheafifyRestrict α (P (i + j))) :=
  (A.mul i j).postcomp (sheafifyUnit α (P (i + j)))

/-- `DCAG.GradedAlgebra.mulUnit` extended along the sheafification unit in the first
variable. -/
noncomputable def mulExtendLeft (i j : ℤ) :
    BilinearMap (sheafifyRestrict α (P i)) (P j) (sheafifyRestrict α (P (i + j))) :=
  (BilinearMap.compLeftEquiv (N := P j)
    ((sheafification α).obj (P (i + j))).isSheaf (sheafifyUnit α (P i))).symm (A.mulUnit α i j)

/-- `DCAG.GradedAlgebra.mulUnit` extended along the sheafification unit in both variables.
It is bilinear over the presheaf of rings `R₀`. -/
noncomputable def mulExtend (i j : ℤ) :
    BilinearMap (sheafifyRestrict α (P i)) (sheafifyRestrict α (P j))
      (sheafifyRestrict α (P (i + j))) :=
  (BilinearMap.compRightEquiv (M := sheafifyRestrict α (P i))
    ((sheafification α).obj (P (i + j))).isSheaf
    (sheafifyUnit α (P j))).symm (A.mulExtendLeft α i j)

/-- The multiplication of the sheafified graded algebra. -/
noncomputable def sheafifyMul (i j : ℤ) :
    SheafOfModules.BilinearMap ((sheafification α).obj (P i)) ((sheafification α).obj (P j))
      ((sheafification α).obj (P (i + j))) :=
  BilinearMap.ofRestrictScalars α (A.mulExtend α i j)
    ((sheafification α).obj (P (i + j))).isSheaf.isSeparated

/-- The sheafified multiplication extends the given one: on the unit-images of two homogeneous
local sections it is the unit-image of their product. -/
theorem sheafifyMul_unit (i j : ℤ) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X) :
    (A.sheafifyMul α i j).app X (Hom.app (sheafifyUnit α (P i)) X x)
        (Hom.app (sheafifyUnit α (P j)) X y) =
      Hom.app (sheafifyUnit α (P (i + j))) X ((A.mul i j).app X x y) :=
  (BilinearMap.congr_app
      ((BilinearMap.compRightEquiv (M := sheafifyRestrict α (P i))
        ((sheafification α).obj (P (i + j))).isSheaf
        (sheafifyUnit α (P j))).apply_symm_apply (A.mulExtendLeft α i j)) X
      (Hom.app (sheafifyUnit α (P i)) X x) y).trans
    (BilinearMap.congr_app
      ((BilinearMap.compLeftEquiv (N := P j)
        ((sheafification α).obj (P (i + j))).isSheaf
        (sheafifyUnit α (P i))).apply_symm_apply (A.mulUnit α i j)) X x y)

/-- If two sections `a` and `b` of the sheafifications restrict to the images of `x` and `y`, then
their product restricts to the image of the product of `x` and `y`. -/
theorem sheafifyMul_restrict (i j : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (b₁ : ((sheafification α).obj (P i)).val.obj X)
    (b₂ : ((sheafification α).obj (P j)).val.obj X)
    (x : (P i).obj Y) (y : (P j).obj Y)
    (hx : Hom.app (sheafifyUnit α (P i)) Y x =
      ((sheafification α).obj (P i)).val.map f b₁)
    (hy : Hom.app (sheafifyUnit α (P j)) Y y =
      ((sheafification α).obj (P j)).val.map f b₂) :
    ((sheafification α).obj (P (i + j))).val.map f ((A.sheafifyMul α i j).app X b₁ b₂) =
      Hom.app (sheafifyUnit α (P (i + j))) Y ((A.mul i j).app Y x y) := by
  refine ((A.sheafifyMul α i j).naturality f b₁ b₂).trans ?_
  rw [← hx, ← hy]
  exact A.sheafifyMul_unit α i j Y x y

/-- The unit of the sheafified graded algebra: the unit-image of the given unit. -/
noncomputable def sheafifyOne : ((sheafification α).obj (P 0)).sections :=
  PresheafOfModules.sectionsMk (fun X => Hom.app (sheafifyUnit α (P 0)) X (A.one.eval X))
    fun {X _} f => ((naturality_apply (sheafifyUnit α (P 0)) f (A.one.eval X)).symm).trans
      (congrArg (fun s => Hom.app (sheafifyUnit α (P 0)) _ s)
        (PresheafOfModules.sections_property A.one f))

/-- The unit of the sheafified algebra, evaluated at `X`, is the unit-image of the unit of `A` at
`X`. -/
@[simp]
theorem sheafifyOne_eval (X : Cᵒᵖ) :
    (A.sheafifyOne α).eval X = Hom.app (sheafifyUnit α (P 0)) X (A.one.eval X) := rfl

/-- The multiplication of the sheafification of a graded algebra is associative. -/
private theorem sheafifyMul_assoc (i j k : ℤ) (X : Cᵒᵖ)
    (x : ((sheafification α).obj (P i)).val.obj X)
    (y : ((sheafification α).obj (P j)).val.obj X)
    (z : ((sheafification α).obj (P k)).val.obj X) :
    HEq ((A.sheafifyMul α (i + j) k).app X ((A.sheafifyMul α i j).app X x y) z)
      ((A.sheafifyMul α i (j + k)).app X x ((A.sheafifyMul α j k).app X y z)) := by
  refine heq_of_isSeparated
    (congrArg (fun n : ℤ => (sheafification α).obj (P n)) (add_assoc i j k))
    (J.intersection_covering
      (J.intersection_covering (liftSieve_mem α (P i) x) (liftSieve_mem α (P j) y))
      (liftSieve_mem α (P k) z)) ?_
  rintro Y f ⟨⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩, ⟨z₀, hz₀⟩⟩
  have hx : Hom.app (sheafifyUnit α (P i)) (op Y) x₀ =
    ((sheafification α).obj (P i)).val.map f.op x := hx₀
  have hy : Hom.app (sheafifyUnit α (P j)) (op Y) y₀ =
    ((sheafification α).obj (P j)).val.map f.op y := hy₀
  have hz : Hom.app (sheafifyUnit α (P k)) (op Y) z₀ =
    ((sheafification α).obj (P k)).val.map f.op z := hz₀
  rw [A.sheafifyMul_restrict α (i + j) k f.op _ z ((A.mul i j).app (op Y) x₀ y₀) z₀
      (A.sheafifyMul_restrict α i j f.op x y x₀ y₀ hx hy).symm hz,
    A.sheafifyMul_restrict α i (j + k) f.op x _ x₀ ((A.mul j k).app (op Y) y₀ z₀) hx
      (A.sheafifyMul_restrict α j k f.op y z y₀ z₀ hy hz).symm]
  exact heq_apply _ _ (fun n s => Hom.app (sheafifyUnit α (P n)) (op Y) s) (add_assoc i j k)
    (A.mul_assoc i j k (op Y) x₀ y₀ z₀)

/-- The sheafification of a graded algebra of presheaves of modules. -/
noncomputable def sheafify : SheafOfModules.GradedAlgebra.{t, a} R where
  piece n := (sheafification α).obj (P n)
  mul i j := A.sheafifyMul α i j
  one := A.sheafifyOne α
  mul_assoc := by exact A.sheafifyMul_assoc α
  one_mul i X x := by
    refine heq_of_isSeparated
      (congrArg (fun n : ℤ => (sheafification α).obj (P n)) (zero_add i))
      (liftSieve_mem α (P i) x) ?_
    rintro Y f ⟨x₀, hx₀⟩
    have hx : Hom.app (sheafifyUnit α (P i)) (op Y) x₀ =
      ((sheafification α).obj (P i)).val.map f.op x := hx₀
    rw [A.sheafifyMul_restrict α 0 i f.op _ x (A.one.eval (op Y)) x₀
        (PresheafOfModules.sections_property (A.sheafifyOne α) f.op).symm hx, ← hx]
    exact heq_apply _ _ (fun n s => Hom.app (sheafifyUnit α (P n)) (op Y) s) (zero_add i)
      (A.one_mul i (op Y) x₀)
  mul_one i X x := by
    refine heq_of_isSeparated
      (congrArg (fun n : ℤ => (sheafification α).obj (P n)) (add_zero i))
      (liftSieve_mem α (P i) x) ?_
    rintro Y f ⟨x₀, hx₀⟩
    have hx : Hom.app (sheafifyUnit α (P i)) (op Y) x₀ =
      ((sheafification α).obj (P i)).val.map f.op x := hx₀
    rw [A.sheafifyMul_restrict α i 0 f.op x _ x₀ (A.one.eval (op Y)) hx
        (PresheafOfModules.sections_property (A.sheafifyOne α) f.op).symm, ← hx]
    exact heq_apply _ _ (fun n s => Hom.app (sheafifyUnit α (P n)) (op Y) s) (add_zero i)
      (A.mul_one i (op Y) x₀)

/-! ### The sheafified algebra, degreewise -/

/-- The unit of `sheafify`, evaluated at `X`, is the unit-image of the unit of `A` at `X`. -/
theorem sheafify_one_eval (X : Cᵒᵖ) :
    (A.sheafify α).one.eval X = Hom.app (sheafifyUnit α (P 0)) X (A.one.eval X) := rfl

/-- The multiplication of the sheafified algebra on unit-images of homogeneous local sections,
stated for `sheafify` itself. -/
theorem sheafify_mul_unit (i j : ℤ) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X) :
    ((A.sheafify α).mul i j).app X (Hom.app (sheafifyUnit α (P i)) X x)
        (Hom.app (sheafifyUnit α (P j)) X y) =
      Hom.app (sheafifyUnit α (P (i + j))) X ((A.mul i j).app X x y) :=
  A.sheafifyMul_unit α i j X x y

/-- The statement `sheafifyMul_restrict` for the multiplication of `sheafify`. -/
theorem sheafify_mul_restrict (i j : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (b₁ : ((A.sheafify α).piece i).val.obj X) (b₂ : ((A.sheafify α).piece j).val.obj X)
    (x : (P i).obj Y) (y : (P j).obj Y)
    (hx : Hom.app (sheafifyUnit α (P i)) Y x = ((A.sheafify α).piece i).val.map f b₁)
    (hy : Hom.app (sheafifyUnit α (P j)) Y y = ((A.sheafify α).piece j).val.map f b₂) :
    ((A.sheafify α).piece (i + j)).val.map f (((A.sheafify α).mul i j).app X b₁ b₂) =
      Hom.app (sheafifyUnit α (P (i + j))) Y ((A.mul i j).app Y x y) :=
  A.sheafifyMul_restrict α i j f b₁ b₂ x y hx hy

/-! ### The morphism action of the sheafification -/

/-- The sheafification unit commutes with a morphism of presheaves and its sheafification, on
local lifts. -/
private theorem unit_map_lift {F G : PresheafOfModules.{a} R₀} (gen : F ⟶ G) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (b : ((sheafification α).obj F).val.obj X) (s : F.obj Y)
    (hs : Hom.app (sheafifyUnit α F) Y s = ((sheafification α).obj F).val.map f b) :
    Hom.app (sheafifyUnit α G) Y (Hom.app gen Y s) =
      ((sheafification α).obj G).val.map f (Hom.app ((sheafification α).map gen).val X b) := by
  rw [← unit_naturality_apply (α := α) gen Y s, hs]
  exact naturality_apply ((sheafification α).map gen).val f b

section Map

variable {Q : ℤ → PresheafOfModules.{a} R₀} (B : GradedAlgebra Q) (g : ∀ n, P n ⟶ Q n)

/-- The sheafification of a degreewise multiplicative family of morphisms. -/
noncomputable def sheafifyGradedHom
    (hg : ∀ (i j : ℤ) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X),
      Hom.app (g (i + j)) X ((A.mul i j).app X x y) =
        (B.mul i j).app X (Hom.app (g i) X x) (Hom.app (g j) X y)) :
    A.sheafify α ⟶ B.sheafify α where
  app n := (sheafification α).map (g n)
  map_mul i j X b₁ b₂ := by
    refine eq_of_isSeparated ((B.sheafify α).piece (i + j))
      (J.intersection_covering (liftSieve_mem α (P i) b₁) (liftSieve_mem α (P j) b₂)) ?_
    rintro Y f ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
    have hx : Hom.app (sheafifyUnit α (P i)) (op Y) x₀ =
      ((A.sheafify α).piece i).val.map f.op b₁ := hx₀
    have hy : Hom.app (sheafifyUnit α (P j)) (op Y) y₀ =
      ((A.sheafify α).piece j).val.map f.op b₂ := hy₀
    have h'x : Hom.app (sheafifyUnit α (Q i)) (op Y) (Hom.app (g i) (op Y) x₀) =
        ((B.sheafify α).piece i).val.map f.op
          (Hom.app ((sheafification α).map (g i)).val X b₁) :=
      ((unit_naturality_apply (α := α) (g i) (op Y) x₀).symm.trans
        (congrArg (fun z => Hom.app ((sheafification α).map (g i)).val (op Y) z) hx)).trans
        (naturality_apply ((sheafification α).map (g i)).val f.op b₁)
    have h'y : Hom.app (sheafifyUnit α (Q j)) (op Y) (Hom.app (g j) (op Y) y₀) =
        ((B.sheafify α).piece j).val.map f.op
          (Hom.app ((sheafification α).map (g j)).val X b₂) :=
      ((unit_naturality_apply (α := α) (g j) (op Y) y₀).symm.trans
        (congrArg (fun z => Hom.app ((sheafification α).map (g j)).val (op Y) z) hy)).trans
        (naturality_apply ((sheafification α).map (g j)).val f.op b₂)
    refine Eq.trans ?_ (B.sheafify_mul_restrict α i j f.op _ _
      (Hom.app (g i) (op Y) x₀) (Hom.app (g j) (op Y) y₀) h'x h'y).symm
    refine (naturality_apply ((sheafification α).map (g (i + j))).val f.op
      (((A.sheafify α).mul i j).app X b₁ b₂)).symm.trans ?_
    refine Eq.trans (congrArg
      (fun z => Hom.app ((sheafification α).map (g (i + j))).val (op Y) z)
      (A.sheafify_mul_restrict α i j f.op b₁ b₂ x₀ y₀ hx hy)) ?_
    exact (unit_naturality_apply (α := α) (g (i + j)) (op Y) ((A.mul i j).app (op Y) x₀ y₀)).trans
      (congrArg (fun z => Hom.app (sheafifyUnit α (Q (i + j))) (op Y) z) (hg i j (op Y) x₀ y₀))

/-- In degree `n`, `sheafifyGradedHom` is the sheafification of the morphism `g n`. -/
@[simp]
theorem sheafifyGradedHom_app
    (hg : ∀ (i j : ℤ) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X),
      Hom.app (g (i + j)) X ((A.mul i j).app X x y) =
        (B.mul i j).app X (Hom.app (g i) X x) (Hom.app (g j) X y)) (n : ℤ) :
    (A.sheafifyGradedHom α B g hg).app n = (sheafification α).map (g n) := rfl

end Map

/-! ### Degree-one generators -/

section Generator

variable {F : PresheafOfModules.{a} R₀} (gen : F ⟶ P 1)

/-- The sheafification of a degree-one generator of a graded algebra of presheaves of modules:
a degree-one generator of the sheafified algebra. -/
noncomputable def sheafifyGen : (sheafification α).obj F ⟶ (A.sheafify α).piece 1 :=
  (sheafification α).map gen

/-- The sheafified generator carries the unit-image of a local section `s` of `F` to the unit-image
of `gen s`. -/
theorem sheafifyGen_unit (X : Cᵒᵖ) (s : F.obj X) :
    (A.sheafifyGen α gen).val.app X (Hom.app (sheafifyUnit α F) X s) =
      Hom.app (sheafifyUnit α (P 1)) X (Hom.app gen X s) :=
  PresheafOfModules.unit_naturality_apply gen X s

/-- A local lift of a local section of `F` along the sheafification unit gives a local lift of
its image under the sheafified generator. -/
theorem sheafifyGen_lift {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (b : ((sheafification α).obj F).val.obj X) (s : F.obj Y)
    (hs : Hom.app (sheafifyUnit α F) Y s = ((sheafification α).obj F).val.map f b) :
    Hom.app (sheafifyUnit α (P 1)) Y (Hom.app gen Y s) =
      ((A.sheafify α).piece 1).val.map f ((A.sheafifyGen α gen).val.app X b) :=
  unit_map_lift α gen f b s hs

/-- If the sections in degree one in the image of `gen` commute, then so do those in the image of
its sheafification. -/
theorem pairwiseCommutes_sheafifyGen
    (hc : ∀ (X : Cᵒᵖ) (x y : F.obj X),
      (A.mul 1 1).app X (Hom.app gen X x) (Hom.app gen X y) =
        (A.mul 1 1).app X (Hom.app gen X y) (Hom.app gen X x)) :
    SheafOfModules.GradedAlgebra.PairwiseCommutes (A.sheafifyGen α gen) := by
  intro X s u
  refine eq_of_isSeparated ((A.sheafify α).piece (1 + 1))
    (J.intersection_covering (liftSieve_mem α F s) (liftSieve_mem α F u)) ?_
  rintro Y f ⟨hs, hu⟩
  obtain ⟨s₀, hs⟩ := exists_unit_eq_map_of_liftSieve α hs
  obtain ⟨u₀, hu⟩ := exists_unit_eq_map_of_liftSieve α hu
  rw [A.sheafify_mul_restrict α 1 1 f.op _ _ (Hom.app gen (op Y) s₀) (Hom.app gen (op Y) u₀)
      (A.sheafifyGen_lift α gen f.op s s₀ hs) (A.sheafifyGen_lift α gen f.op u u₀ hu),
    A.sheafify_mul_restrict α 1 1 f.op _ _ (Hom.app gen (op Y) u₀) (Hom.app gen (op Y) s₀)
      (A.sheafifyGen_lift α gen f.op u u₀ hu) (A.sheafifyGen_lift α gen f.op s s₀ hs)]
  exact congrArg (fun w => Hom.app (sheafifyUnit α (P (1 + 1))) (op Y) w) (hc (op Y) s₀ u₀)

/-- If the sections in degree one in the image of `gen` have square zero, then so do those in the
image of its sheafification. -/
theorem squareZero_sheafifyGen
    (hc : ∀ (X : Cᵒᵖ) (x : F.obj X),
      (A.mul 1 1).app X (Hom.app gen X x) (Hom.app gen X x) = 0) :
    SheafOfModules.GradedAlgebra.SquareZero (A.sheafifyGen α gen) := by
  intro X s
  refine eq_of_isSeparated ((A.sheafify α).piece (1 + 1)) (liftSieve_mem α F s) ?_
  rintro Y f hs
  obtain ⟨s₀, hs⟩ := exists_unit_eq_map_of_liftSieve α hs
  rw [A.sheafify_mul_restrict α 1 1 f.op _ _ (Hom.app gen (op Y) s₀) (Hom.app gen (op Y) s₀)
      (A.sheafifyGen_lift α gen f.op s s₀ hs) (A.sheafifyGen_lift α gen f.op s s₀ hs),
    hc (op Y) s₀]
  exact (map_zero _).trans (map_zero _).symm

end Generator

/-! ### The universal property of the sheafified algebra -/

section Descent

variable {B : SheafOfModules.GradedAlgebra.{t, a} R}
  (g : ∀ n : ℤ, P n ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj (B.piece n))

/-- The degreewise morphism out of the sheafified algebra determined by a degreewise morphism
out of the graded algebra of presheaves. -/
noncomputable def descApp (n : ℤ) : (A.sheafify α).piece n ⟶ B.piece n :=
  ((sheafificationAdjunction α).homEquiv (P n) (B.piece n)).symm (g n)

/-- The morphism `descApp` carries the unit-image of a local section `s` of the degree-`n` piece
to `g n s`. -/
theorem descApp_unit (n : ℤ) (X : Cᵒᵖ) (s : (P n).obj X) :
    (A.descApp α g n).val.app X (Hom.app (sheafifyUnit α (P n)) X s) = Hom.app (g n) X s :=
  PresheafOfModules.hom_congr_apply
    (sheafificationAdjunction_unit_comp_homEquiv_symm α (g n)) X s

variable
  (hmul : ∀ (i j : ℤ) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X),
    Hom.app (g (i + j)) X ((A.mul i j).app X x y) =
      (B.mul i j).app X (Hom.app (g i) X x) (Hom.app (g j) X y))
  (hone : ∀ X : Cᵒᵖ, Hom.app (g 0) X (A.one.eval X) = B.one.eval X)

include hmul hone in
/-- The universal property of the sheafification of a graded algebra. -/
theorem existsUnique_desc :
    ∃! h : SheafOfModules.GradedAlgebra.UnitalHom (A.sheafify α) B,
      ∀ (n : ℤ) (X : Cᵒᵖ) (s : (P n).obj X),
        (h.app n).val.app X (Hom.app (sheafifyUnit α (P n)) X s) = Hom.app (g n) X s := by
  refine ⟨{ app := A.descApp α g
            map_mul := ?_
            map_one := ?_ }, A.descApp_unit α g, ?_⟩
  · intro i j X b₁ b₂
    refine eq_of_isSeparated (B.piece (i + j))
      (J.intersection_covering (liftSieve_mem α (P i) b₁) (liftSieve_mem α (P j) b₂)) ?_
    rintro Y f ⟨hx, hy⟩
    obtain ⟨x₀, hx⟩ := exists_unit_eq_map_of_liftSieve α hx
    obtain ⟨y₀, hy⟩ := exists_unit_eq_map_of_liftSieve α hy
    rw [← naturality_apply (A.descApp α g (i + j)).val f.op,
      A.sheafify_mul_restrict α i j f.op b₁ b₂ x₀ y₀ hx hy, A.descApp_unit α g (i + j),
      hmul i j (op Y) x₀ y₀, (B.mul i j).naturality f.op,
      ← naturality_apply (A.descApp α g i).val f.op, ← naturality_apply (A.descApp α g j).val f.op]
    exact (congrArg₂ (fun u v ↦ (B.mul i j).app (op Y) u v)
      ((congrArg _ hx.symm).trans (A.descApp_unit α g i (op Y) x₀))
      ((congrArg _ hy.symm).trans (A.descApp_unit α g j (op Y) y₀))).symm
  · intro X
    exact (A.descApp_unit α g 0 X (A.one.eval X)).trans (hone X)
  · intro h hh
    refine SheafOfModules.GradedAlgebra.UnitalHom.ext fun n => ?_
    refine sheafification_hom_ext (PresheafOfModules.hom_ext fun X => ?_)
    exact ModuleCat.hom_ext (LinearMap.ext fun s =>
      (hh n X s).trans (A.descApp_unit α g n X s).symm)

end Descent

end GradedAlgebra

end DCAG
