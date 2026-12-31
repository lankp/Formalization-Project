/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Site.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.GradedPieces

/-!
# The symmetric algebra of a presheaf of modules as a graded algebra

## Main definitions

* `DCAG.SymGraded.siteGradedPiece`: the presheaf of modules `U ↦ Sym^n(F(U))`.
* `DCAG.SymGraded.siteMul`: the product `Sym^i(F) × Sym^j(F) ⟶ Sym^{i + j}(F)`.
* `DCAG.SymGraded.siteOne`: the unit of the symmetric algebra as a global section of degree zero.
* `DCAG.SymGraded.sitePresheafAlgebra`: the graded algebra `U ↦ Sym(F(U))`.

## Main results

* `DCAG.SymGraded.siteMul_comm`: the product of `Sym(F)` is commutative.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe v u w

namespace DCAG.SymGraded

/-! ### The graded pieces of a semilinear base change -/

section Algebraic

variable {R S : Type w} [CommRing R] [CommRing S]
  {M : Type w} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module S N]

/-- Two homogeneous elements of a symmetric algebra are equal if their degrees and their underlying
elements are. -/
theorem heq_gradedPiece_of_coe_eq {i j : ℤ} (h : i = j) {x : gradedPiece (R := R) M i}
    {y : gradedPiece (R := R) M j}
    (hxy : (x : SymmetricAlgebra R M) = (y : SymmetricAlgebra R M)) : HEq x y := by
  subst h
  exact heq_of_eq (Subtype.ext hxy)

/-- The symmetric algebra is zero in negative degrees. -/
private theorem eq_zero_of_mem_gradedPiece_negSucc {k : ℕ} {x : SymmetricAlgebra R M}
    (hx : x ∈ gradedPiece (R := R) M (Int.negSucc k)) : x = 0 :=
  Submodule.mem_bot R |>.1 hx

/-- A semilinear map of symmetric algebras preserves degrees. -/
theorem mapₛₗ_mem_gradedPiece (φ : R →+* S) (u : M →ₛₗ[φ] N) (n : ℤ)
    {x : SymmetricAlgebra R M} (hx : x ∈ gradedPiece (R := R) M n) :
    SymmetricAlgebra.mapₛₗ φ u x ∈ gradedPiece (R := S) N n := by
  match n with
  | .ofNat k => exact SymmetricAlgebra.mapₛₗ_mem_symmetricPower φ u k hx
  | .negSucc k =>
      rw [eq_zero_of_mem_gradedPiece_negSucc hx, map_zero]
      exact Submodule.zero_mem _

/-- The map of the parts of degree `n` that a semilinear map of modules gives. -/
def gradedMapₛₗ (n : ℤ) (φ : R →+* S) (u : M →ₛₗ[φ] N) :
    gradedPiece (R := R) M n →ₛₗ[φ] gradedPiece (R := S) N n where
  toFun x := ⟨SymmetricAlgebra.mapₛₗ φ u x, mapₛₗ_mem_gradedPiece φ u n x.2⟩
  map_add' x y := Subtype.ext (map_add (SymmetricAlgebra.mapₛₗ φ u) x.1 y.1)
  map_smul' r x := Subtype.ext (SymmetricAlgebra.mapₛₗ_smul φ u r x)

/-- The map `gradedMapₛₗ` is `SymmetricAlgebra.mapₛₗ` on elements. -/
@[simp]
theorem gradedMapₛₗ_coe (n : ℤ) (φ : R →+* S) (u : M →ₛₗ[φ] N) (x : gradedPiece (R := R) M n) :
    (gradedMapₛₗ n φ u x : SymmetricAlgebra S N) = SymmetricAlgebra.mapₛₗ φ u x := rfl

end Algebraic

section Congr

variable {R : Type w} [CommRing R] {P Q : Type w} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- The isomorphism of the parts of degree `n` that an isomorphism of modules gives. -/
def gradedCongr (n : ℤ) (e : P ≃ₗ[R] Q) :
    gradedPiece (R := R) P n ≃ₗ[R] gradedPiece (R := R) Q n :=
  { gradedMapₛₗ n (RingHom.id R) e.toLinearMap with
    invFun := gradedMapₛₗ n (RingHom.id R) e.symm.toLinearMap
    left_inv := fun x ↦ Subtype.ext
      ((SymmetricAlgebra.mapₛₗ_eq_comp e.toLinearMap e.symm.toLinearMap LinearMap.id
        (fun _ ↦ rfl) (fun m ↦ (e.symm_apply_apply m).symm) (x : SymmetricAlgebra R P)).symm.trans
          (SymmetricAlgebra.mapₛₗ_eq_self (φ := RingHom.id R) LinearMap.id (fun _ ↦ rfl)
            (fun _ ↦ rfl) (x : SymmetricAlgebra R P)))
    right_inv := fun y ↦ Subtype.ext
      ((SymmetricAlgebra.mapₛₗ_eq_comp e.symm.toLinearMap e.toLinearMap LinearMap.id
        (fun _ ↦ rfl) (fun m ↦ (e.apply_symm_apply m).symm)
          (y : SymmetricAlgebra R Q)).symm.trans
          (SymmetricAlgebra.mapₛₗ_eq_self (φ := RingHom.id R) LinearMap.id (fun _ ↦ rfl)
            (fun _ ↦ rfl) (y : SymmetricAlgebra R Q))) }

/-- The isomorphism `gradedCongr` is `SymmetricAlgebra.mapₛₗ` on elements. -/
@[simp]
theorem gradedCongr_coe (n : ℤ) (e : P ≃ₗ[R] Q) (x : gradedPiece (R := R) P n) :
    (gradedCongr n e x : SymmetricAlgebra R Q) =
      SymmetricAlgebra.mapₛₗ (RingHom.id R) e.toLinearMap (x : SymmetricAlgebra R P) := rfl

end Congr

/-! ### The presheaf of sectionwise graded pieces -/

section Presheaf

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

/-- Restriction of sections of the part of degree `n`. -/
def siteRestrict (n : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n →+
      gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y) n :=
  (gradedMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)).toAddMonoidHom

/-- The map `siteRestrict` is `SymmetricAlgebra.mapₛₗ` on elements. -/
theorem siteRestrict_coe (n : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n) :
    (siteRestrict F n f x : SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      SymmetricAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x := rfl

/-- The presheaf of groups `U ↦ Sym^n(F(U))`. -/
def siteGradedPieceAb (n : ℤ) : Cᵒᵖ ⥤ Ab.{w} where
  obj X := AddCommGrpCat.of (gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n)
  map f := AddCommGrpCat.ofHom (siteRestrict F n f)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ Subtype.ext ?_)
    exact SymmetricAlgebra.mapₛₗ_eq_self (F.restrictₛₗ (𝟙 X))
      (fun r ↦ congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj X => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_id X))
      (fun m ↦ F.map_id_apply X m) x
  map_comp {X _ Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ Subtype.ext ?_)
    exact SymmetricAlgebra.mapₛₗ_eq_comp (F.restrictₛₗ f) (F.restrictₛₗ g) (F.restrictₛₗ (f ≫ g))
      (fun r ↦ congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj Z => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_comp f g))
      (fun m ↦ F.map_comp_apply f g m) x

/-- The group `Sym^n(F(U))` as a module over `O(U)`. -/
instance siteGradedPieceAbModule (n : ℤ) (X : Cᵒᵖ) :
    Module ((O ⋙ forget₂ _ RingCat).obj X) ((siteGradedPieceAb F n).obj X) :=
  inferInstanceAs (Module ((O ⋙ forget₂ _ RingCat).obj X)
    (gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n))

/-- The presheaf of modules `U ↦ Sym^n(F(U))`. -/
def siteGradedPiece (n : ℤ) : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat) :=
  PresheafOfModules.ofPresheaf (siteGradedPieceAb F n) fun {_ _} _ r _ ↦
    Subtype.ext (SymmetricAlgebra.mapₛₗ_smul _ _ r _)

/-- Restriction of `U ↦ Sym^n(F(U))` is `SymmetricAlgebra.mapₛₗ` on elements. -/
theorem siteGradedPiece_map_val (n : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : (siteGradedPiece F n).obj X) :
    ((siteGradedPiece F n).map f x).val =
      SymmetricAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x.val := rfl

/-- The product `Sym^i(F) × Sym^j(F) ⟶ Sym^{i + j}(F)`. -/
def siteMul (i j : ℤ) :
    DCAG.BilinearMap (siteGradedPiece F i) (siteGradedPiece F j)
      (siteGradedPiece F (i + j)) where
  app X := AddMonoidHom.mk' (fun x ↦ (symMulₗ (F.obj X) i j x).toAddMonoidHom)
    fun x x' ↦ AddMonoidHom.ext fun y ↦
      congrArg (fun g : gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) j →ₗ[(O ⋙
          forget₂ _ RingCat).obj X]
          gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (i + j) => g y)
        (map_add (symMulₗ (F.obj X) i j) x x')
  map_smul_left X r x y :=
    congrArg (fun g : gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) j →ₗ[(O ⋙
        forget₂ _ RingCat).obj X]
        gradedPiece (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (i + j) => g y)
      ((symMulₗ (F.obj X) i j).map_smul r x)
  map_smul_right X r x y := (symMulₗ (F.obj X) i j x).map_smul r y
  naturality _ _ _ := Subtype.ext (map_mul _ _ _)

/-- The product `siteMul` is that of the symmetric algebra on elements. -/
@[simp]
theorem siteMul_app_val (i j : ℤ) (X : Cᵒᵖ) (x : (siteGradedPiece F i).obj X)
    (y : (siteGradedPiece F j).obj X) :
    ((siteMul F i j).app X x y).val = x.val * y.val := rfl

/-- The unit of the symmetric algebra as a global section of degree zero. -/
def siteOne : (siteGradedPiece F 0).sections :=
  PresheafOfModules.sectionsMk (fun X ↦ oneG (F.obj X)) fun {_ _} _ ↦
    Subtype.ext (map_one _)

/-- The section `siteOne` is the unit over every object. -/
@[simp]
theorem siteOne_eval (X : Cᵒᵖ) : (siteOne F).eval X = oneG (F.obj X) := rfl

/-- The graded algebra `U ↦ Sym(F(U))`. -/
def sitePresheafAlgebra : DCAG.GradedAlgebra (siteGradedPiece F) where
  mul := siteMul F
  one := siteOne F
  mul_assoc i j k _ _ _ _ :=
    heq_gradedPiece_of_coe_eq (add_assoc i j k) (_root_.mul_assoc _ _ _)
  one_mul i _ _ := heq_gradedPiece_of_coe_eq (zero_add i) (_root_.one_mul _)
  mul_one i _ _ := heq_gradedPiece_of_coe_eq (add_zero i) (_root_.mul_one _)

/-- The product of `Sym(F)` is commutative. -/
theorem siteMul_comm (i j : ℤ) (X : Cᵒᵖ) (x : (siteGradedPiece F i).obj X)
    (y : (siteGradedPiece F j).obj X) :
    HEq ((siteMul F i j).app X x y) ((siteMul F j i).app X y x) :=
  heq_gradedPiece_of_coe_eq (add_comm i j) (_root_.mul_comm _ _)

/-- The parts of `Sym(F)` of negative degree are zero. -/
theorem siteGradedPiece_eq_zero_of_neg {n : ℤ} (hn : n < 0) (X : Cᵒᵖ)
    (x : (siteGradedPiece F n).obj X) : x = 0 := by
  match n, hn with
  | .negSucc _, _ => exact Subtype.ext (eq_zero_of_mem_gradedPiece_negSucc x.2)

/-! ### The degree-one generator -/

/-- **The degree-one generator** `F ⟶ Sym^1 F`, the sectionwise degree-one inclusion of the
symmetric algebra. -/
def siteGen : F ⟶ siteGradedPiece F 1 where
  app X := ModuleCat.ofHom (ιG (R := (O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext
    (SymmetricAlgebra.mapₛₗ_ι ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) m).symm)

/-- On underlying elements, `siteGen F` over `X` is the canonical map
`SymmetricAlgebra.ι` of the sections of `F` over `X`. -/
@[simp]
theorem siteGen_app_val (X : Cᵒᵖ) (m : F.obj X) :
    (PresheafOfModules.Hom.app (siteGen F) X m).val =
      SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) m := rfl

end Presheaf

end DCAG.SymGraded

end
