/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Product.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shortened; general universes; the
instance on products
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.GradedSubmodule
public import Preliminaries.DifferentialGradedAlgebra.Abelian.Basic

/-!
# Products of differential graded modules

The product `∏ᵢ fᵢ` of a family of differential graded modules has `(∏ᵢ fᵢ)ⁿ = ∏ᵢ (fᵢ)ⁿ`.  Its
underlying module is `⨁ₙ ∏ᵢ (fᵢ)ⁿ`, in general a proper submodule of the product of the underlying
modules.

## Main definitions

* `DifferentialGradedModule.product`: the product, with projections `product.π`.
* `DifferentialGradedModule.product.isLimit`: its universal property.

## References

* [Stacks Project, Tag 09JJ](https://stacks.math.columbia.edu/tag/09JJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w w' t

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R} {ι : Type t}

section Object

variable (f : ι → DifferentialGradedModule.{u, v, w} A)

/-- The submodule `∏ᵢ (fᵢ)ⁿ` of `∏ᵢ fᵢ`. -/
def productPiece (n : ℤ) : Submodule R (∀ i, (f i).M) :=
  Submodule.pi Set.univ fun i ↦ (f i).grading n

/-- An element of `∏ᵢ fᵢ` lies in `∏ᵢ (fᵢ)ⁿ` if and only if its components have degree `n`. -/
theorem mem_productPiece {n : ℤ} {x : ∀ i, (f i).M} :
    x ∈ productPiece f n ↔ ∀ i, x i ∈ (f i).grading n := by
  simp [productPiece, Submodule.mem_pi]

/-- The submodules `∏ᵢ (fᵢ)ⁿ` for different `n` are independent. -/
theorem iSupIndep_productPiece : iSupIndep (productPiece f) := by
  refine fun n ↦ Submodule.disjoint_def.2 fun x hx hx' ↦ funext fun i ↦ ?_
  have hi := (DirectSum.Decomposition.isInternal (f i).grading).submodule_iSupIndep n
  refine Submodule.disjoint_def.1 hi _ ((mem_productPiece f).1 hx i) ?_
  have h := Submodule.mem_map_of_mem (f := LinearMap.proj (R := R) i) hx'
  simp only [Submodule.map_iSup] at h
  have hle (m : ℤ) : (productPiece f m).map (LinearMap.proj i) ≤ (f i).grading m := by
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_productPiece f).1 hy i
  exact (iSup₂_mono fun m _ ↦ hle m : _ ≤ ⨆ (m) (_ : m ≠ n), (f i).grading m) h

/-- An additive map that sends the homogeneous elements of degree `n` to `P (d n)` has values in
`⨆ₙ P n`. -/
private theorem map_mem_iSup_of_decompose {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (𝒜 : ℤ → Submodule R M)
    [DirectSum.Decomposition 𝒜] (F : M →+ N) (P : ℤ → Submodule S N) (d : ℤ → ℤ)
    (hF : ∀ n x, x ∈ 𝒜 n → F x ∈ P (d n)) (t : M) : F t ∈ ⨆ n, P n := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 t, map_sum]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.mem_iSup_of_mem (d n) (hF n _ (DirectSum.decompose 𝒜 t n).2)

/-- The underlying module `⨁ₙ ∏ᵢ (fᵢ)ⁿ` of the product, as a submodule of `∏ᵢ fᵢ`. -/
@[implicit_reducible]
def productSubmodule : Submodule (MulOpposite A.A) (∀ i, (f i).M) where
  carrier := {x | x ∈ ⨆ n, productPiece f n}
  add_mem' := (⨆ n, productPiece f n).add_mem
  zero_mem' := (⨆ n, productPiece f n).zero_mem
  smul_mem' c x (hx : x ∈ ⨆ n, productPiece f n) := by
    change c • x ∈ ⨆ n, productPiece f n
    induction hx using Submodule.iSup_induction' with
    | mem n y hy =>
      exact map_mem_iSup_of_decompose A.grading
        (AddMonoidHom.mk' (fun a : A.A ↦ MulOpposite.op a • y) fun a b ↦
          add_smul (MulOpposite.op a) _ y)
        (productPiece f) (n + ·) (fun m a ha ↦ (mem_productPiece f).2 fun i ↦
          (f i).smul_mem n m (y i) a ((mem_productPiece f).1 hy i) ha) c.unop
    | zero => exact (smul_zero (A := ∀ i, (f i).M) c).symm ▸ zero_mem _
    | add a b _ _ iha ihb => exact (smul_add c a b).symm ▸ add_mem iha ihb

/-- The underlying module of the product is `⨆ₙ ∏ᵢ (fᵢ)ⁿ`. -/
theorem productSubmodule_restrictScalars :
    (productSubmodule f).restrictScalars R = ⨆ n, productPiece f n := rfl

/-- Additive maps `T ⟶ fᵢ` that send elements of degree `n` to elements of degree `d n` are the
components of a map to the product. -/
theorem pi_mem_productSubmodule {T : DifferentialGradedModule.{u, v, w'} A}
    (g : ∀ i, T.M →+ (f i).M)
    (d : ℤ → ℤ) (hg : ∀ (i : ι) (n : ℤ) (x : T.M), x ∈ T.grading n → g i x ∈ (f i).grading (d n))
    (t : T.M) : (fun i ↦ g i t) ∈ (productSubmodule f).restrictScalars R :=
  map_mem_iSup_of_decompose T.grading (AddMonoidHom.pi g) (productPiece f) d
    (fun n x hx ↦ (mem_productPiece f).2 fun i ↦ hg i n x hx) t

/-- The componentwise differential on `⨁ₙ ∏ᵢ (fᵢ)ⁿ`. -/
def productD : productSubmodule f →ₗ[R] productSubmodule f :=
  let D : (∀ i, (f i).M) →ₗ[R] ∀ i, (f i).M := LinearMap.pi fun i ↦ (f i).d ∘ₗ LinearMap.proj i
  LinearMap.restrict D
    (p := (productSubmodule f).restrictScalars R) (q := (productSubmodule f).restrictScalars R)
    fun x hx ↦ by
      rw [productSubmodule_restrictScalars] at hx ⊢
      induction hx using Submodule.iSup_induction' with
      | mem n y hy =>
        exact Submodule.mem_iSup_of_mem (n + 1) ((mem_productPiece f).2 fun i ↦
          (f i).d_mem n _ ((mem_productPiece f).1 hy i))
      | zero => exact (map_zero D).symm ▸ zero_mem _
      | add a b _ _ iha ihb => exact (map_add D a b).symm ▸ add_mem iha ihb

/-- The grading of the product by the submodules `∏ᵢ (fᵢ)ⁿ`. -/
def productGrading (n : ℤ) : Submodule R (productSubmodule f) :=
  Submodule.inducedGrading (productPiece f) ((productSubmodule f).restrictScalars R) n

/-- The product of a family of differential graded modules, with the componentwise action and
differential. -/
@[implicit_reducible]
noncomputable def product : DifferentialGradedModule.{u, v, max t w} A where
  M := productSubmodule f
  grading := productGrading f
  decomposition := Submodule.inducedGrading.decompositionOfEqISup (productPiece f)
    (iSupIndep_productPiece f) _ (productSubmodule_restrictScalars f)
  smul_mem n m _ a hx ha := (mem_productPiece f).2 fun i ↦
    (f i).smul_mem n m _ a ((mem_productPiece f).1 hx i) ha
  d := productD f
  d_comp_d := LinearMap.ext fun x ↦
    Subtype.ext (funext fun i ↦ LinearMap.congr_fun (f i).d_comp_d (x.1 i))
  d_mem n _ hx := (mem_productPiece f).2 fun i ↦ (f i).d_mem n _ ((mem_productPiece f).1 hx i)
  leibniz n m x a hx ha := Subtype.ext (funext fun i ↦
    (f i).leibniz n m (x.1 i) a ((mem_productPiece f).1 hx i) ha)

end Object

variable (f : ι → DifferentialGradedModule.{u, v, max t w} A)

/-- The projection `∏ⱼ fⱼ ⟶ fᵢ`. -/
noncomputable def product.π (i : ι) : product f ⟶ f i where
  toFun := LinearMap.proj i ∘ₗ ((productSubmodule f).restrictScalars R).subtype
  map_smul _ _ := rfl
  map_grading _ _ hx := (mem_productPiece f).1 hx i
  map_d := rfl

/-- Elements of the product with the same components are equal. -/
theorem product.eq_of_π_eq {x y : (product f).M}
    (h : ∀ i, (product.π f i).toFun x = (product.π f i).toFun y) : x = y :=
  Subtype.ext (funext h)

/-- An element of the product with components zero is zero. -/
theorem product.eq_zero_of_π_eq_zero (y : (product f).M)
    (h : ∀ i, (product.π f i).toFun y = 0) : y = 0 :=
  product.eq_of_π_eq f fun i ↦ (h i).trans (map_zero (product.π f i).toFun).symm

/-- An element of the product is homogeneous of degree `n` if and only if its components are. -/
theorem product.mem_grading_iff {n : ℤ} (x : (product f).M) :
    x ∈ (product f).grading n ↔ ∀ i, (product.π f i).toFun x ∈ (f i).grading n :=
  mem_productPiece f

/-- A family of elements of degree `n` is the family of components of an element of degree `n`. -/
theorem product.exists_mem_grading (n : ℤ) (q : ∀ i, (f i).M) (hq : ∀ i, q i ∈ (f i).grading n) :
    ∃ y ∈ (product f).grading n, ∀ i, (product.π f i).toFun y = q i :=
  ⟨⟨q, Submodule.mem_iSup_of_mem n ((mem_productPiece f).2 hq)⟩, (mem_productPiece f).2 hq, fun _ ↦
    rfl⟩

variable {T : DifferentialGradedModule.{u, v, max t w} A}

/-- The homomorphism to the product with given components. -/
noncomputable def product.lift (g : ∀ i, T ⟶ f i) : T ⟶ product f where
  toFun := LinearMap.codRestrict ((productSubmodule f).restrictScalars R)
    (LinearMap.pi fun i ↦ (g i).toFun) fun t ↦ pi_mem_productSubmodule f
      (fun i ↦ (g i).toFun.toAddMonoidHom) id (fun i n x hx ↦ (g i).map_grading n x hx) t
  map_smul x a := Subtype.ext (funext fun i ↦ (g i).map_smul x a)
  map_grading n x hx := (mem_productPiece f).2 fun i ↦ (g i).map_grading n x hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (funext fun i ↦ LinearMap.congr_fun (g i).map_d x)

/-- The composite of `product.lift f g` with a projection. -/
@[reassoc (attr := simp)] theorem product.π_lift (g : ∀ i, T ⟶ f i) (i : ι) :
    product.lift f g ≫ product.π f i = g i :=
  Hom.ext rfl

/-- Homomorphisms to the product with the same components are equal. -/
theorem product.hom_ext {a b : T ⟶ product f}
    (h : ∀ i, a ≫ product.π f i = b ≫ product.π f i) : a = b :=
  Hom.ext (LinearMap.ext fun t ↦
    product.eq_of_π_eq f fun i ↦ LinearMap.congr_fun (congrArg Hom.toFun (h i)) t)

/-- The product of differential graded modules is their product in the category of differential
graded modules. -/
noncomputable def product.isLimit : IsLimit (Fan.mk (product f) (product.π f)) :=
  Fan.IsLimit.mk _ (fun s ↦ product.lift f fun i ↦ s.proj i)
    (fun s i ↦ product.π_lift f (fun i ↦ s.proj i) i)
    fun _ _ hm ↦ product.hom_ext f fun i ↦ (hm i).trans (product.π_lift f _ i).symm

/-- The category of differential graded modules has products. -/
instance instHasProducts : HasProducts.{w} (DifferentialGradedModule.{u, v, w} A) :=
  hasProducts_of_limit_fans _ fun f ↦ product.isLimit f

end DifferentialGradedModule
