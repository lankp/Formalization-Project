/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseAlgebraUniversal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseExteriorSymmetricAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraConstruction

/-!
# The universal properties of the exterior and symmetric algebras of a presheaf of modules

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u w a

namespace DCAG.GradedAlgebra

/-! ### A homogeneous section is determined by its ungraded image -/

section Incl

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
  {Q : ℤ → PresheafOfModules.{a} R} (D : DCAG.GradedAlgebra Q)

/-- A homogeneous section is determined by its image in the direct sum. -/
theorem incl_injective (i : ℤ) (X : Cᵒᵖ) : Function.Injective (D.incl (X := X) i) :=
  DirectSum.of_injective (β := fun j ↦ ((Q j).obj X : Type a)) i

end Incl

end DCAG.GradedAlgebra

namespace PresheafOfModules

/-! ### The tensor algebra -/

section Tensor

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

variable {Q : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (D : DCAG.GradedAlgebra Q) (lam : F ⟶ Q 1)

/-- A ring homomorphism that sends the generators to degree one sends products of `n` generators to
degree `n`. -/
private theorem exists_incl_of_mem_pow_range (X : Cᵒᵖ) {A : Type*} [Semiring A]
    [Algebra ((O ⋙ forget₂ _ RingCat).obj X) A]
    (ι : F.obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] A) (φ : A →+* D.Total X)
    (h₀ : ∀ r, φ (algebraMap ((O ⋙ forget₂ _ RingCat).obj X) A r) =
      D.incl 0 (r • D.one.eval X))
    (h₁ : ∀ m, φ (ι m) = D.incl 1 (lam.app X m)) (n : ℕ) {x : A}
    (hx : x ∈ LinearMap.range ι ^ n) : ∃ y : (Q (n : ℤ)).obj X, φ x = D.incl (n : ℤ) y := by
  induction hx using Submodule.pow_induction_on_right' with
  | algebraMap r => exact ⟨r • D.one.eval X, h₀ r⟩
  | add x y i hx hy ihx ihy =>
      obtain ⟨p, hp⟩ := ihx
      obtain ⟨q, hq⟩ := ihy
      exact ⟨p + q, by rw [map_add, hp, hq, D.incl_add]⟩
  | mul_mem i x hx ih m hm =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨m₀, rfl⟩ := hm
      refine ⟨(D.mul (i : ℤ) 1).app X p (lam.app X m₀), ?_⟩
      rw [map_mul, hp, h₁]
      simp [D.incl_mul_incl]

/-- A value in degree `n` is its component in degree `n`. -/
private theorem incl_proj_of_exists_incl (X : Cᵒᵖ) {A : Type*} [Semiring A] (φ : A →+* D.Total X)
    {P : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)} (val : ∀ n, (P n).obj X → A)
    (hval₀ : ∀ n, val n 0 = 0) (hneg : ∀ n, n < 0 → ∀ y : (P n).obj X, y = 0)
    (hex : ∀ (k : ℕ) (y : (P k).obj X), ∃ z : (Q (k : ℤ)).obj X, φ (val k y) = D.incl (k : ℤ) z)
    (n : ℤ) (y : (P n).obj X) : D.incl n (D.proj X n (φ (val n y))) = φ (val n y) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    obtain ⟨z, hz⟩ := hex k y
    rw [hz, D.proj_incl]
  · rw [hneg n hn y, hval₀, map_zero, map_zero, D.incl_zero]

/-- A unital homomorphism is determined in degree zero. -/
private theorem incl_unitalHom_app_zero_of_pow_range (X : Cᵒᵖ) {A : Type*} [Semiring A]
    [Algebra ((O ⋙ forget₂ _ RingCat).obj X) A]
    (ι : F.obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] A) (φ : A →+* D.Total X)
    {P : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)} {G : DCAG.GradedAlgebra P}
    (g : DCAG.GradedAlgebra.UnitalHom G D) (val : (P 0).obj X → A) (hinj : Function.Injective val)
    (hmem : ∀ y, val y ∈ LinearMap.range ι ^ 0)
    (hone : ∀ r, val (r • G.one.eval X) = algebraMap ((O ⋙ forget₂ _ RingCat).obj X) A r)
    (h₀ : ∀ r, φ (algebraMap ((O ⋙ forget₂ _ RingCat).obj X) A r) =
      D.incl 0 (r • D.one.eval X))
    (y : (P 0).obj X) : D.incl 0 (PresheafOfModules.Hom.app (g.app 0) X y) = φ (val y) := by
  have hy := hmem y
  rw [pow_zero] at hy
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hy
  obtain rfl : y = r • G.one.eval X := hinj (by rw [hone, hr])
  rw [map_smul, g.map_one X, hone, h₀]

/-- A unital homomorphism is determined by its values on the generators. -/
private theorem incl_unitalHom_app_of_pow_range (X : Cᵒᵖ) {A : Type*} [Semiring A]
    [Algebra ((O ⋙ forget₂ _ RingCat).obj X) A]
    (ι : F.obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] A) (φ : A →+* D.Total X)
    {P : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)} {G : DCAG.GradedAlgebra P}
    (gen : F ⟶ P 1) (g : DCAG.GradedAlgebra.UnitalHom G D) (val : ∀ n, (P n).obj X → A)
    (hinj : ∀ n, Function.Injective (val n))
    (hrange : ∀ (k : ℕ) (v : A), v ∈ LinearMap.range ι ^ k ↔ ∃ y, val k y = v)
    (hadd : ∀ n y y', val n (y + y') = val n y + val n y') (hval₀ : ∀ n, val n 0 = 0)
    (hmul : ∀ i y m, val (i + 1) ((G.mul i 1).app X y (PresheafOfModules.Hom.app gen X m)) =
      val i y * ι m)
    (hneg : ∀ n, n < 0 → ∀ y : (P n).obj X, y = 0)
    (hzero : ∀ y, D.incl 0 (PresheafOfModules.Hom.app (g.app 0) X y) = φ (val 0 y))
    (hstep : ∀ i y m, D.incl i (PresheafOfModules.Hom.app (g.app i) X y) = φ (val i y) →
      D.incl (i + 1) (PresheafOfModules.Hom.app (g.app (i + 1)) X
        ((G.mul i 1).app X y (PresheafOfModules.Hom.app gen X m))) = φ (val i y * ι m))
    (n : ℤ) (y : (P n).obj X) :
    D.incl n (PresheafOfModules.Hom.app (g.app n) X y) = φ (val n y) := by
  have key : ∀ (k : ℕ) (v : A), v ∈ LinearMap.range ι ^ k → ∀ y : (P k).obj X, val k y = v →
      D.incl (k : ℤ) (PresheafOfModules.Hom.app (g.app (k : ℤ)) X y) = φ v := by
    intro k v hv
    induction hv using Submodule.pow_induction_on_right' with
    | algebraMap r =>
        intro y hy
        exact hy ▸ hzero y
    | add v v' i hv hv' ihv ihv' =>
        intro y hy
        obtain ⟨y₁, rfl⟩ := (hrange i v).1 hv
        obtain ⟨y₂, rfl⟩ := (hrange i v').1 hv'
        obtain rfl : y = y₁ + y₂ := hinj _ (hy.trans (hadd _ _ _).symm)
        rw [map_add, D.incl_add, ihv _ rfl, ihv' _ rfl, map_add]
    | mul_mem i v hv ih m hm =>
        intro y hy
        obtain ⟨m₀, rfl⟩ := hm
        obtain ⟨y₁, rfl⟩ := (hrange i v).1 hv
        obtain rfl : y = (G.mul (i : ℤ) 1).app X y₁ (PresheafOfModules.Hom.app gen X m₀) :=
          hinj _ (hy.trans (hmul _ _ _).symm)
        exact hstep (i : ℤ) y₁ m₀ (ih _ rfl)
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact key k _ ((hrange k _).2 ⟨y, rfl⟩) y rfl
  · rw [hneg n hn y, map_zero, D.incl_zero, hval₀, map_zero]

end Tensor

end PresheafOfModules

namespace PresheafOfModules

/-! ### The exterior algebra -/

section Exterior

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- An element of the exterior algebra of degree `n`, as a section of the degree-`n` piece. -/
noncomputable def exteriorAlgebraPieceMk (n : ℤ) (X : Cᵒᵖ)
    (v : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
    (hv : v ∈ ExteriorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n) :
    (exteriorAlgebraPiece n F).obj X :=
  (⟨v, hv⟩ : ↥(ExteriorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n))

/-- The element of `exteriorAlgebraPieceMk n X v` is `v`. -/
@[simp]
theorem exteriorAlgebraPieceVal_mk (n : ℤ) (X : Cᵒᵖ)
    (v : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
    (hv : v ∈ ExteriorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n) :
    exteriorAlgebraPieceVal n F X (exteriorAlgebraPieceMk F n X v hv) = v := rfl

variable {Q : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (D : DCAG.GradedAlgebra Q) (lam : F ⟶ Q 1)
  (hsq : ∀ (X : Cᵒᵖ) (m : F.obj X),
    (D.mul 1 1).app X (lam.app X m) (lam.app X m) = 0)

include hsq in
/-- The images of the generators square to zero. -/
theorem genLin_mul_self (X : Cᵒᵖ) (m : F.obj X) :
    D.genLin lam X m * D.genLin lam X m = 0 := by
  rw [DCAG.GradedAlgebra.genLin_apply, D.incl_mul_incl, hsq X m, D.incl_zero]

/-- The ring homomorphism from the exterior algebra that extends `lam`. -/
noncomputable def exteriorAlgebraTotalLift (X : Cᵒᵖ) :
    ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →+* D.Total X :=
  ExteriorAlgebra.liftRing (fun r x y ↦ D.smul_mul_eq (X := X) r x y)
    (fun r x y ↦ D.mul_smul_eq (X := X) r x y) (D.genLin lam X)
    (genLin_mul_self F D lam hsq X)

/-- `exteriorAlgebraTotalLift` sends a generator to its image under `lam`. -/
@[simp]
theorem exteriorAlgebraTotalLift_ι (X : Cᵒᵖ) (m : F.obj X) :
    exteriorAlgebraTotalLift F D lam hsq X (ExteriorAlgebra.ι _ m) = D.incl 1 (lam.app X m) :=
  ExteriorAlgebra.liftRing_ι m

/-- `exteriorAlgebraTotalLift` is linear. -/
theorem exteriorAlgebraTotalLift_smul (X : Cᵒᵖ) (r : (O ⋙ forget₂ _ RingCat).obj X)
    (x : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    exteriorAlgebraTotalLift F D lam hsq X (r • x) =
      r • exteriorAlgebraTotalLift F D lam hsq X x :=
  ExteriorAlgebra.liftRing_smul r x

/-- `exteriorAlgebraTotalLift` sends a scalar to its image in `D`. -/
theorem exteriorAlgebraTotalLift_algebraMap (X : Cᵒᵖ)
    (r : (O ⋙ forget₂ _ RingCat).obj X) :
    exteriorAlgebraTotalLift F D lam hsq X (algebraMap _ _ r) = D.structureMap X r := by
  rw [Algebra.algebraMap_eq_smul_one, exteriorAlgebraTotalLift_smul]
  exact congrArg _ (map_one ..)

/-- `exteriorAlgebraTotalLift` sends a scalar `r` to `r • 1` in degree zero. -/
theorem exteriorAlgebraTotalLift_algebraMap_incl (X : Cᵒᵖ)
    (r : (O ⋙ forget₂ _ RingCat).obj X) :
    exteriorAlgebraTotalLift F D lam hsq X (algebraMap _ _ r) =
      D.incl 0 (r • D.one.eval X) := by
  rw [exteriorAlgebraTotalLift_algebraMap, D.incl_smul]
  exact congrArg (r • ·) (D.one_eq_incl X)

/-- `exteriorAlgebraTotalLift` sends degree `n` to degree `n`. -/
theorem exists_incl_exteriorAlgebraTotalLift (X : Cᵒᵖ) (n : ℕ)
    {x : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)}
    (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) :
      F.obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] _) ^ n) :
    ∃ y : (Q (n : ℤ)).obj X, exteriorAlgebraTotalLift F D lam hsq X x = D.incl (n : ℤ) y :=
  exists_incl_of_mem_pow_range F D lam X _ _
    (exteriorAlgebraTotalLift_algebraMap_incl F D lam hsq X)
    (exteriorAlgebraTotalLift_ι F D lam hsq X) n hx

/-- `exteriorAlgebraTotalLift` commutes with restriction. -/
theorem exteriorAlgebraTotalLift_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : ExteriorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    D.totalRestrict f (exteriorAlgebraTotalLift F D lam hsq X x) =
      exteriorAlgebraTotalLift F D lam hsq Y
        (ExteriorAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x) := by
  have key : (D.totalRestrictRingHom f).comp (exteriorAlgebraTotalLift F D lam hsq X) =
      (exteriorAlgebraTotalLift F D lam hsq Y).comp
        (ExteriorAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)) := by
    refine ExteriorAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_)
    · change D.totalRestrict f (exteriorAlgebraTotalLift F D lam hsq X (algebraMap _ _ r)) =
        exteriorAlgebraTotalLift F D lam hsq Y (ExteriorAlgebra.mapₛₗ _ (F.restrictₛₗ f)
          (algebraMap _ _ r))
      rw [exteriorAlgebraTotalLift_algebraMap, ExteriorAlgebra.mapₛₗ_algebraMap,
        exteriorAlgebraTotalLift_algebraMap, D.structureMap_naturality]
    · change D.totalRestrict f (exteriorAlgebraTotalLift F D lam hsq X (ExteriorAlgebra.ι _ m)) =
        exteriorAlgebraTotalLift F D lam hsq Y (ExteriorAlgebra.mapₛₗ _ (F.restrictₛₗ f)
          (ExteriorAlgebra.ι _ m))
      rw [exteriorAlgebraTotalLift_ι, ExteriorAlgebra.mapₛₗ_ι, exteriorAlgebraTotalLift_ι,
        D.totalRestrict_incl]
      refine congrArg (D.incl 1) ?_
      rw [DCAG.sectionRestrict_apply]
      exact (PresheafOfModules.naturality_apply lam f m).symm
  exact congrFun (congrArg (fun g : ExteriorAlgebra _ _ →+* D.Total Y ↦ g.toFun) key) x

/-- `exteriorAlgebraTotalLift` on the degree-`n` piece. -/
noncomputable def exteriorAlgebraDescLin (n : ℤ) (X : Cᵒᵖ) :
    (exteriorAlgebraPiece n F).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] D.Total X where
  toFun x := exteriorAlgebraTotalLift F D lam hsq X (exteriorAlgebraPieceVal n F X x)
  map_add' _ _ := map_add (exteriorAlgebraTotalLift F D lam hsq X) _ _
  map_smul' r _ := exteriorAlgebraTotalLift_smul F D lam hsq X r _

/-- The degree-`n` component of `exteriorAlgebraTotalLift`. -/
noncomputable def exteriorAlgebraDescAppLin (n : ℤ) (X : Cᵒᵖ) :
    (exteriorAlgebraPiece n F).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] (Q n).obj X :=
  (D.proj X n).comp (exteriorAlgebraDescLin F D lam hsq n X)

/-- The image of `exteriorAlgebraDescAppLin` in the direct sum is `exteriorAlgebraTotalLift`. -/
theorem incl_exteriorAlgebraDescAppLin (n : ℤ) (X : Cᵒᵖ)
    (x : (exteriorAlgebraPiece n F).obj X) :
    D.incl n (exteriorAlgebraDescAppLin F D lam hsq n X x) =
      exteriorAlgebraTotalLift F D lam hsq X (exteriorAlgebraPieceVal n F X x) :=
  incl_proj_of_exists_incl D X _ (fun n ↦ exteriorAlgebraPieceVal n F X) (fun _ ↦ rfl)
    (fun _ hn y ↦ exteriorAlgebraPiece_eq_zero_of_neg hn F X y)
    (fun k y ↦ exists_incl_exteriorAlgebraTotalLift F D lam hsq X k
      (y : ↥(ExteriorAlgebra.intPiece _ _ (k : ℤ))).2) n x

/-- `exteriorAlgebraDescAppLin` commutes with restriction. -/
theorem exteriorAlgebraDescAppLin_naturality (n : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (exteriorAlgebraPiece n F).obj X) :
    DCAG.sectionRestrict (Q n) f (exteriorAlgebraDescAppLin F D lam hsq n X x) =
      exteriorAlgebraDescAppLin F D lam hsq n Y
        (DCAG.sectionRestrict (exteriorAlgebraPiece n F) f x) := by
  refine D.incl_injective n Y ?_
  rw [← D.totalRestrict_incl f n (exteriorAlgebraDescAppLin F D lam hsq n X x),
    incl_exteriorAlgebraDescAppLin, incl_exteriorAlgebraDescAppLin,
    exteriorAlgebraTotalLift_naturality]
  rfl

/-- The morphism from the degree-`n` piece of the exterior algebra that `lam` determines. -/
noncomputable def exteriorAlgebraDescApp (n : ℤ) : exteriorAlgebraPiece n F ⟶ Q n where
  app X := ModuleCat.ofHom (exteriorAlgebraDescAppLin F D lam hsq n X)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (exteriorAlgebraDescAppLin_naturality F D lam hsq _ f x).symm)

/-- The image of `exteriorAlgebraDescApp` in the direct sum is `exteriorAlgebraTotalLift`. -/
@[simp]
theorem incl_exteriorAlgebraDescApp (n : ℤ) (X : Cᵒᵖ)
    (x : (exteriorAlgebraPiece n F).obj X) :
    D.incl n (PresheafOfModules.Hom.app (exteriorAlgebraDescApp F D lam hsq n) X x) =
      exteriorAlgebraTotalLift F D lam hsq X (exteriorAlgebraPieceVal n F X x) :=
  incl_exteriorAlgebraDescAppLin F D lam hsq n X x

/-- The unital homomorphism from the exterior algebra that extends `lam`. -/
noncomputable def exteriorAlgebraDesc :
    DCAG.GradedAlgebra.UnitalHom (exteriorAlgebraGradedAlgebra F) D where
  app := exteriorAlgebraDescApp F D lam hsq
  map_mul i j X x y := by
    refine D.incl_injective (i + j) X ?_
    rw [incl_exteriorAlgebraDescApp, ← D.incl_mul_incl, incl_exteriorAlgebraDescApp,
      incl_exteriorAlgebraDescApp, ← map_mul]
    rfl
  map_one X := by
    refine D.incl_injective 0 X ?_
    rw [incl_exteriorAlgebraDescApp, ← D.one_eq_incl]
    exact map_one _

/-- `exteriorAlgebraDesc` extends `lam`. -/
theorem exteriorAlgebraDesc_gen (X : Cᵒᵖ) (m : F.obj X) :
    PresheafOfModules.Hom.app ((exteriorAlgebraDesc F D lam hsq).app 1) X
        (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X m) =
      PresheafOfModules.Hom.app lam X m := by
  refine D.incl_injective 1 X ?_
  change D.incl 1 (PresheafOfModules.Hom.app (exteriorAlgebraDescApp F D lam hsq 1) X _) = _
  rw [incl_exteriorAlgebraDescApp, exteriorAlgebraPieceVal_gen, exteriorAlgebraTotalLift_ι]

variable (g : DCAG.GradedAlgebra.UnitalHom (exteriorAlgebraGradedAlgebra F) D)

/-- A unital homomorphism from the exterior algebra is `exteriorAlgebraTotalLift` in degree zero. -/
theorem incl_unitalHom_exteriorAlgebra_app_zero (X : Cᵒᵖ)
    (y : (exteriorAlgebraPiece (0 : ℤ) F).obj X) :
    D.incl 0 (PresheafOfModules.Hom.app (g.app 0) X y) =
      exteriorAlgebraTotalLift F D lam hsq X (exteriorAlgebraPieceVal 0 F X y) :=
  incl_unitalHom_app_zero_of_pow_range F D X _ _ g (exteriorAlgebraPieceVal 0 F X)
    (exteriorAlgebraPieceVal_injective _ F X)
    (fun y ↦ (y : ↥(ExteriorAlgebra.intPiece _ _ 0)).2)
    (fun r ↦ by
      change r • exteriorAlgebraPieceVal 0 F X ((exteriorAlgebraOne F).eval X) = _
      rw [exteriorAlgebraPieceVal_one, Algebra.algebraMap_eq_smul_one])
    (exteriorAlgebraTotalLift_algebraMap_incl F D lam hsq X) y

/-- If a unital homomorphism from the exterior algebra is `exteriorAlgebraTotalLift` in degree `i`,
then it is so on products with a generator. -/
theorem incl_unitalHom_exteriorAlgebra_app_mul_gen
    (hg : ∀ (X : Cᵒᵖ) (m : F.obj X),
      PresheafOfModules.Hom.app (g.app 1) X
          (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X m) =
        PresheafOfModules.Hom.app lam X m)
    (i : ℤ) (X : Cᵒᵖ) (y : (exteriorAlgebraPiece i F).obj X) (m₀ : F.obj X)
    (h : D.incl i (PresheafOfModules.Hom.app (g.app i) X y) =
      exteriorAlgebraTotalLift F D lam hsq X (exteriorAlgebraPieceVal i F X y)) :
    D.incl (i + 1) (PresheafOfModules.Hom.app (g.app (i + 1)) X
        (((exteriorAlgebraGradedAlgebra F).mul i 1).app X y
          (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X m₀))) =
      exteriorAlgebraTotalLift F D lam hsq X
        (exteriorAlgebraPieceVal i F X y * ExteriorAlgebra.ι _ m₀) := by
  rw [g.map_mul i 1 X y (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X m₀),
    ← D.incl_mul_incl, h, hg X m₀, ← exteriorAlgebraTotalLift_ι F D lam hsq X m₀, ← map_mul]

/-- A unital homomorphism from the exterior algebra that extends `lam` is
`exteriorAlgebraTotalLift`. -/
theorem incl_unitalHom_exteriorAlgebra_app
    (hg : ∀ (X : Cᵒᵖ) (m : F.obj X),
      PresheafOfModules.Hom.app (g.app 1) X
          (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X m) =
        PresheafOfModules.Hom.app lam X m)
    (n : ℤ) (X : Cᵒᵖ) (x : (exteriorAlgebraPiece n F).obj X) :
    D.incl n (PresheafOfModules.Hom.app (g.app n) X x) =
      exteriorAlgebraTotalLift F D lam hsq X (exteriorAlgebraPieceVal n F X x) :=
  incl_unitalHom_app_of_pow_range F D X _ _ (exteriorAlgebraGen F) g
    (fun n ↦ exteriorAlgebraPieceVal n F X) (fun n ↦ exteriorAlgebraPieceVal_injective n F X)
    (fun k v ↦ ⟨fun hv ↦ ⟨exteriorAlgebraPieceMk F k X v hv, rfl⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ (y : ↥(ExteriorAlgebra.intPiece _ _ (k : ℤ))).2⟩)
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ hn y ↦ exteriorAlgebraPiece_eq_zero_of_neg hn F X y)
    (incl_unitalHom_exteriorAlgebra_app_zero F D lam hsq g X)
    (fun i y m h ↦ incl_unitalHom_exteriorAlgebra_app_mul_gen F D lam hsq g hg i X y m h) n x

include hsq in
/-- A morphism `lam` to degree one whose values square to zero extends uniquely to a unital
homomorphism from the exterior algebra. -/
theorem existsUnique_unitalHom_exteriorAlgebra :
    ∃! g : DCAG.GradedAlgebra.UnitalHom (exteriorAlgebraGradedAlgebra F) D,
      ∀ (X : Cᵒᵖ) (m : F.obj X),
        PresheafOfModules.Hom.app (g.app 1) X
            (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X m) =
          PresheafOfModules.Hom.app lam X m := by
  refine ⟨exteriorAlgebraDesc F D lam hsq, exteriorAlgebraDesc_gen F D lam hsq, fun h hh ↦ ?_⟩
  refine DCAG.GradedAlgebra.UnitalHom.ext fun n ↦ ?_
  refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine D.incl_injective n X ?_
  rw [incl_unitalHom_exteriorAlgebra_app F D lam hsq h hh n X x]
  exact (incl_exteriorAlgebraDescApp F D lam hsq n X x).symm

end Exterior

end PresheafOfModules

namespace PresheafOfModules

/-! ### The symmetric algebra -/

section Symmetric

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- An element of the symmetric algebra of degree `n`, as a section of the degree-`n` piece. -/
noncomputable def symmetricAlgebraPieceMk (n : ℤ) (X : Cᵒᵖ)
    (v : SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
    (hv : v ∈ SymPow.symmetricPowerInt n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    (symPowInt n F).obj X :=
  (⟨v, hv⟩ : ↥(SymPow.symmetricPowerInt n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)))

/-- The element of `symmetricAlgebraPieceMk n X v` is `v`. -/
@[simp]
theorem symPowIntVal_mk (n : ℤ) (X : Cᵒᵖ)
    (v : SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
    (hv : v ∈ SymPow.symmetricPowerInt n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    symPowIntVal (symmetricAlgebraPieceMk F n X v hv) = v := rfl

variable {Q : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (D : DCAG.GradedAlgebra Q) (lam : F ⟶ Q 1) (hcomm : D.GenCommutes lam)

/-- The ring homomorphism from the symmetric algebra that extends `lam`. -/
noncomputable def symmetricAlgebraTotalLift (X : Cᵒᵖ) :
    SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →+* D.Total X :=
  SymmetricAlgebra.liftComm (fun r x y ↦ D.smul_mul_eq (X := X) r x y)
    (fun r x y ↦ D.mul_smul_eq (X := X) r x y) (D.genLin lam X)
    (D.genLin_mul_comm lam hcomm X)

/-- `symmetricAlgebraTotalLift` sends a generator to its image under `lam`. -/
@[simp]
theorem symmetricAlgebraTotalLift_ι (X : Cᵒᵖ) (m : F.obj X) :
    symmetricAlgebraTotalLift F D lam hcomm X (SymmetricAlgebra.ι _ _ m) =
      D.incl 1 (lam.app X m) :=
  SymmetricAlgebra.liftComm_ι m

/-- `symmetricAlgebraTotalLift` is linear. -/
theorem symmetricAlgebraTotalLift_smul (X : Cᵒᵖ) (r : (O ⋙ forget₂ _ RingCat).obj X)
    (x : SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    symmetricAlgebraTotalLift F D lam hcomm X (r • x) =
      r • symmetricAlgebraTotalLift F D lam hcomm X x :=
  SymmetricAlgebra.liftComm_smul r x

/-- `symmetricAlgebraTotalLift` sends a scalar to its image in `D`. -/
theorem symmetricAlgebraTotalLift_algebraMap (X : Cᵒᵖ)
    (r : (O ⋙ forget₂ _ RingCat).obj X) :
    symmetricAlgebraTotalLift F D lam hcomm X (algebraMap _ _ r) = D.structureMap X r := by
  rw [Algebra.algebraMap_eq_smul_one, symmetricAlgebraTotalLift_smul]
  exact congrArg _ (map_one ..)

/-- `symmetricAlgebraTotalLift` sends a scalar `r` to `r • 1` in degree zero. -/
theorem symmetricAlgebraTotalLift_algebraMap_incl (X : Cᵒᵖ)
    (r : (O ⋙ forget₂ _ RingCat).obj X) :
    symmetricAlgebraTotalLift F D lam hcomm X (algebraMap _ _ r) =
      D.incl 0 (r • D.one.eval X) := by
  rw [symmetricAlgebraTotalLift_algebraMap, D.incl_smul]
  exact congrArg (r • ·) (D.one_eq_incl X)

/-- `symmetricAlgebraTotalLift` sends degree `n` to degree `n`. -/
theorem exists_incl_symmetricAlgebraTotalLift (X : Cᵒᵖ) (n : ℕ)
    {x : SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)}
    (hx : x ∈ LinearMap.range (SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X)
      (F.obj X)) ^ n) :
    ∃ y : (Q (n : ℤ)).obj X,
      symmetricAlgebraTotalLift F D lam hcomm X x = D.incl (n : ℤ) y :=
  exists_incl_of_mem_pow_range F D lam X _ _
    (symmetricAlgebraTotalLift_algebraMap_incl F D lam hcomm X)
    (symmetricAlgebraTotalLift_ι F D lam hcomm X) n hx

/-- `symmetricAlgebraTotalLift` commutes with restriction. -/
theorem symmetricAlgebraTotalLift_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    D.totalRestrict f (symmetricAlgebraTotalLift F D lam hcomm X x) =
      symmetricAlgebraTotalLift F D lam hcomm Y
        (SymmetricAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x) := by
  have key : (D.totalRestrictRingHom f).comp (symmetricAlgebraTotalLift F D lam hcomm X) =
      (symmetricAlgebraTotalLift F D lam hcomm Y).comp
        (SymmetricAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f)) := by
    refine SymmetricAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_)
    · change D.totalRestrict f (symmetricAlgebraTotalLift F D lam hcomm X (algebraMap _ _ r)) =
        symmetricAlgebraTotalLift F D lam hcomm Y (SymmetricAlgebra.mapₛₗ _ (F.restrictₛₗ f)
          (algebraMap _ _ r))
      rw [symmetricAlgebraTotalLift_algebraMap, SymmetricAlgebra.mapₛₗ_algebraMap,
        symmetricAlgebraTotalLift_algebraMap, D.structureMap_naturality]
    · change D.totalRestrict f
          (symmetricAlgebraTotalLift F D lam hcomm X (SymmetricAlgebra.ι _ _ m)) =
        symmetricAlgebraTotalLift F D lam hcomm Y (SymmetricAlgebra.mapₛₗ _ (F.restrictₛₗ f)
          (SymmetricAlgebra.ι _ _ m))
      rw [symmetricAlgebraTotalLift_ι, SymmetricAlgebra.mapₛₗ_ι,
        symmetricAlgebraTotalLift_ι, D.totalRestrict_incl]
      refine congrArg (D.incl 1) ?_
      rw [DCAG.sectionRestrict_apply]
      exact (PresheafOfModules.naturality_apply lam f m).symm
  exact congrFun (congrArg (fun g : SymmetricAlgebra _ _ →+* D.Total Y ↦ g.toFun) key) x

/-- `symmetricAlgebraTotalLift` on the degree-`n` piece. -/
noncomputable def symmetricAlgebraDescLin (n : ℤ) (X : Cᵒᵖ) :
    (symPowInt n F).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] D.Total X where
  toFun x := symmetricAlgebraTotalLift F D lam hcomm X (symPowIntVal x)
  map_add' _ _ := map_add (symmetricAlgebraTotalLift F D lam hcomm X) _ _
  map_smul' r _ := symmetricAlgebraTotalLift_smul F D lam hcomm X r _

/-- The degree-`n` component of `symmetricAlgebraTotalLift`. -/
noncomputable def symmetricAlgebraDescAppLin (n : ℤ) (X : Cᵒᵖ) :
    (symPowInt n F).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] (Q n).obj X :=
  (D.proj X n).comp (symmetricAlgebraDescLin F D lam hcomm n X)

/-- The image of `symmetricAlgebraDescAppLin` in the direct sum is `symmetricAlgebraTotalLift`. -/
theorem incl_symmetricAlgebraDescAppLin (n : ℤ) (X : Cᵒᵖ)
    (x : (symPowInt n F).obj X) :
    D.incl n (symmetricAlgebraDescAppLin F D lam hcomm n X x) =
      symmetricAlgebraTotalLift F D lam hcomm X (symPowIntVal x) :=
  incl_proj_of_exists_incl D X _ (fun _ y ↦ symPowIntVal y) (fun _ ↦ rfl)
    (fun n hn y ↦ symPowInt_eq_zero_of_neg n F hn X y)
    (fun k y ↦ exists_incl_symmetricAlgebraTotalLift F D lam hcomm X k
      (y : ↥(SymPow.symmetricPowerInt (k : ℤ) _ _)).2) n x

/-- `symmetricAlgebraDescAppLin` commutes with restriction. -/
theorem symmetricAlgebraDescAppLin_naturality (n : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (symPowInt n F).obj X) :
    DCAG.sectionRestrict (Q n) f (symmetricAlgebraDescAppLin F D lam hcomm n X x) =
      symmetricAlgebraDescAppLin F D lam hcomm n Y
        (DCAG.sectionRestrict (symPowInt n F) f x) := by
  refine D.incl_injective n Y ?_
  rw [← D.totalRestrict_incl f n (symmetricAlgebraDescAppLin F D lam hcomm n X x),
    incl_symmetricAlgebraDescAppLin, incl_symmetricAlgebraDescAppLin,
    symmetricAlgebraTotalLift_naturality]
  rfl

/-- The morphism from the degree-`n` piece of the symmetric algebra that `lam` determines. -/
noncomputable def symmetricAlgebraDescApp (n : ℤ) : symPowInt n F ⟶ Q n where
  app X := ModuleCat.ofHom (symmetricAlgebraDescAppLin F D lam hcomm n X)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (symmetricAlgebraDescAppLin_naturality F D lam hcomm _ f x).symm)

/-- The image of `symmetricAlgebraDescApp` in the direct sum is `symmetricAlgebraTotalLift`. -/
@[simp]
theorem incl_symmetricAlgebraDescApp (n : ℤ) (X : Cᵒᵖ)
    (x : (symPowInt n F).obj X) :
    D.incl n (PresheafOfModules.Hom.app (symmetricAlgebraDescApp F D lam hcomm n) X x) =
      symmetricAlgebraTotalLift F D lam hcomm X (symPowIntVal x) :=
  incl_symmetricAlgebraDescAppLin F D lam hcomm n X x

/-- The unital homomorphism from the symmetric algebra that extends `lam`. -/
noncomputable def symmetricAlgebraDesc :
    DCAG.GradedAlgebra.UnitalHom (symPowIntGradedAlgebra F) D where
  app := symmetricAlgebraDescApp F D lam hcomm
  map_mul i j X x y := by
    refine D.incl_injective (i + j) X ?_
    rw [incl_symmetricAlgebraDescApp, ← D.incl_mul_incl, incl_symmetricAlgebraDescApp,
      incl_symmetricAlgebraDescApp, ← map_mul]
    rfl
  map_one X := by
    refine D.incl_injective 0 X ?_
    rw [incl_symmetricAlgebraDescApp, ← D.one_eq_incl]
    exact map_one _

/-- `symmetricAlgebraDesc` extends `lam`. -/
theorem symmetricAlgebraDesc_gen (X : Cᵒᵖ) (m : F.obj X) :
    PresheafOfModules.Hom.app ((symmetricAlgebraDesc F D lam hcomm).app 1) X
        (PresheafOfModules.Hom.app (symPowIntGen F) X m) =
      PresheafOfModules.Hom.app lam X m := by
  refine D.incl_injective 1 X ?_
  change D.incl 1
    (PresheafOfModules.Hom.app (symmetricAlgebraDescApp F D lam hcomm 1) X _) = _
  rw [incl_symmetricAlgebraDescApp, symPowIntVal_gen,
    symmetricAlgebraTotalLift_ι]

variable (g : DCAG.GradedAlgebra.UnitalHom (symPowIntGradedAlgebra F) D)

/-- A unital homomorphism from the symmetric algebra is `symmetricAlgebraTotalLift` in degree zero.
-/
theorem incl_unitalHom_symmetricAlgebra_app_zero (X : Cᵒᵖ)
    (y : (symPowInt (0 : ℤ) F).obj X) :
    D.incl 0 (PresheafOfModules.Hom.app (g.app 0) X y) =
      symmetricAlgebraTotalLift F D lam hcomm X (symPowIntVal y) :=
  incl_unitalHom_app_zero_of_pow_range F D X _ _ g symPowIntVal
    (fun _ _ h ↦ symPowIntVal_injective _ F h)
    (fun y ↦ (y : ↥(SymPow.symmetricPowerInt 0 _ _)).2)
    (fun r ↦ by
      change r • symPowIntVal ((symPowIntOne F).eval X) = _
      rw [symPowIntVal_one, Algebra.algebraMap_eq_smul_one])
    (symmetricAlgebraTotalLift_algebraMap_incl F D lam hcomm X) y

/-- If a unital homomorphism from the symmetric algebra is `symmetricAlgebraTotalLift` in degree
`i`, then it is so on products with a generator. -/
theorem incl_unitalHom_symmetricAlgebra_app_mul_gen
    (hg : ∀ (X : Cᵒᵖ) (m : F.obj X),
      PresheafOfModules.Hom.app (g.app 1) X
          (PresheafOfModules.Hom.app (symPowIntGen F) X m) =
        PresheafOfModules.Hom.app lam X m)
    (i : ℤ) (X : Cᵒᵖ) (y : (symPowInt i F).obj X) (m₀ : F.obj X)
    (h : D.incl i (PresheafOfModules.Hom.app (g.app i) X y) =
      symmetricAlgebraTotalLift F D lam hcomm X (symPowIntVal y)) :
    D.incl (i + 1) (PresheafOfModules.Hom.app (g.app (i + 1)) X
        (((symPowIntGradedAlgebra F).mul i 1).app X y
          (PresheafOfModules.Hom.app (symPowIntGen F) X m₀))) =
      symmetricAlgebraTotalLift F D lam hcomm X
        (symPowIntVal y * SymmetricAlgebra.ι _ _ m₀) := by
  rw [g.map_mul i 1 X y (PresheafOfModules.Hom.app (symPowIntGen F) X m₀),
    ← D.incl_mul_incl, h, hg X m₀, ← symmetricAlgebraTotalLift_ι F D lam hcomm X m₀, ← map_mul]

/-- A unital homomorphism from the symmetric algebra that extends `lam` is
`symmetricAlgebraTotalLift`. -/
theorem incl_unitalHom_symmetricAlgebra_app
    (hg : ∀ (X : Cᵒᵖ) (m : F.obj X),
      PresheafOfModules.Hom.app (g.app 1) X
          (PresheafOfModules.Hom.app (symPowIntGen F) X m) =
        PresheafOfModules.Hom.app lam X m)
    (n : ℤ) (X : Cᵒᵖ) (x : (symPowInt n F).obj X) :
    D.incl n (PresheafOfModules.Hom.app (g.app n) X x) =
      symmetricAlgebraTotalLift F D lam hcomm X (symPowIntVal x) :=
  incl_unitalHom_app_of_pow_range F D X _ _ (symPowIntGen F) g (fun _ y ↦ symPowIntVal y)
    (fun n _ _ h ↦ symPowIntVal_injective n F h)
    (fun k v ↦ ⟨fun hv ↦ ⟨symmetricAlgebraPieceMk F k X v hv, rfl⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ (y : ↥(SymPow.symmetricPowerInt (k : ℤ) _ _)).2⟩)
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun n hn y ↦ symPowInt_eq_zero_of_neg n F hn X y)
    (incl_unitalHom_symmetricAlgebra_app_zero F D lam hcomm g X)
    (fun i y m h ↦ incl_unitalHom_symmetricAlgebra_app_mul_gen F D lam hcomm g hg i X y m h) n x

include hcomm in
/-- A morphism `lam` to degree one whose values commute extends uniquely to a unital homomorphism
from the symmetric algebra. -/
theorem existsUnique_unitalHom_symmetricAlgebra :
    ∃! g : DCAG.GradedAlgebra.UnitalHom (symPowIntGradedAlgebra F) D,
      ∀ (X : Cᵒᵖ) (m : F.obj X),
        PresheafOfModules.Hom.app (g.app 1) X
            (PresheafOfModules.Hom.app (symPowIntGen F) X m) =
          PresheafOfModules.Hom.app lam X m := by
  refine ⟨symmetricAlgebraDesc F D lam hcomm, symmetricAlgebraDesc_gen F D lam hcomm,
    fun h hh ↦ ?_⟩
  refine DCAG.GradedAlgebra.UnitalHom.ext fun n ↦ ?_
  refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine D.incl_injective n X ?_
  rw [incl_unitalHom_symmetricAlgebra_app F D lam hcomm h hh n X x]
  exact (incl_symmetricAlgebraDescApp F D lam hcomm n X x).symm

end Symmetric

end PresheafOfModules

namespace PresheafOfModules

/-! ### The three universal properties of the sheafified sectionwise algebras -/

section Sheafify

open DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Sheaf J RingCat.{w}}
  (α : (O ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]
  [HasWeakSheafify J AddCommGrpCat.{max w a}]
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- The morphism `F ⟶ B_1` of presheaves of one from the sheafification of `F`. -/
noncomputable def restrictGen {B : SheafOfModules.GradedAlgebra.{w, max w a} R}
    (κ : (sheafification α).obj F ⟶ B.piece 1) :
    F ⟶ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).obj (B.piece 1) :=
  sheafifyUnit α F ≫ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).map κ

/-- The sheafification of the exterior algebra of `F` is the exterior algebra of the sheafification
of `F`. -/
theorem isExteriorAlgebra_sheafify_exteriorAlgebra :
    SheafOfModules.GradedAlgebra.IsExteriorAlgebra
      ((exteriorAlgebraGradedAlgebra F).sheafify α)
      ((exteriorAlgebraGradedAlgebra F).sheafifyGen α (exteriorAlgebraGen F)) :=
  (exteriorAlgebraGradedAlgebra F).isExteriorAlgebra_sheafify α (exteriorAlgebraGen F)
    (exteriorAlgebraGen_squareZero F)
    fun B κ hκ ↦ existsUnique_unitalHom_exteriorAlgebra F (B.restrictScalars α)
      (restrictGen α F κ) fun X _ ↦ hκ X _

/-- The sheafification of the symmetric algebra of `F` is the symmetric algebra of the
sheafification of `F`. -/
theorem isSymmetricAlgebra_sheafify_symmetricAlgebra :
    SheafOfModules.GradedAlgebra.IsSymmetricAlgebra
      ((symPowIntGradedAlgebra F).sheafify α)
      ((symPowIntGradedAlgebra F).sheafifyGen α (symPowIntGen F)) :=
  by
  refine (symPowIntGradedAlgebra F).isSymmetricAlgebra_sheafify α
    (symPowIntGen F) ?_ ?_
  · exact symPowIntGradedAlgebra_genCommutes F
  · exact fun B κ hκ ↦ existsUnique_unitalHom_symmetricAlgebra F (B.restrictScalars α)
      (restrictGen α F κ) fun X _ _ ↦ hκ X _ _

end Sheafify

end PresheafOfModules
