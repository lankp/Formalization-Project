/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraInhabitant
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf of rings of a sheaf of graded algebras
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace

universe v u t w

namespace DCAG.GradedAlgebra

section Realization

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}} {ι : Type} [DecidableEq ι]
  [AddMonoid ι] {P : ι → PresheafOfModules.{w} R} (A : GradedAlgebra P)
  (J : GrothendieckTopology C) [HasSheafify J RingCat.{w}]

/-- The sheafification of the presheaf of rings `U ↦ ⨁ i, A_i(U)`. -/
noncomputable def totalSheaf : Sheaf J RingCat.{w} :=
  (presheafToSheaf J RingCat.{w}).obj A.totalPresheaf

/-- The morphism from the presheaf of rings to its sheafification. -/
noncomputable def toTotalSheaf : A.totalPresheaf ⟶ (A.totalSheaf J).obj :=
  toSheafify J A.totalPresheaf

/-- The map `⨁ i, A_i(X) → A(X)` over an object. -/
noncomputable def totalUnit (X : Cᵒᵖ) : A.Total X →+* (A.totalSheaf J).obj.obj X :=
  ((A.toTotalSheaf J).app X).hom

/-- The restriction of the sheaf of rings, as a ring homomorphism. -/
noncomputable def totalSheafRestrict {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (A.totalSheaf J).obj.obj X →+* (A.totalSheaf J).obj.obj Y :=
  ((A.totalSheaf J).obj.map f).hom

/-- `totalUnit` commutes with restriction. -/
lemma totalUnit_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : A.Total X) :
    A.totalSheafRestrict J f (A.totalUnit J X a) = A.totalUnit J Y (A.totalRestrict f a) :=
  (NatTrans.naturality_apply (A.toTotalSheaf J) f a).symm

/-- A homogeneous section as a section of the sheaf of rings. -/
noncomputable def inclSheaf {X : Cᵒᵖ} (i : ι) (x : (P i).obj X) :
    (A.totalSheaf J).obj.obj X :=
  A.totalUnit J X (A.incl i x)

/-- The product of homogeneous sections in the sheaf of rings is their graded product. -/
lemma inclSheaf_mul {X : Cᵒᵖ} (i j : ι) (x : (P i).obj X) (y : (P j).obj X) :
    A.inclSheaf J i x * A.inclSheaf J j y =
      A.inclSheaf J (i + j) ((A.mul i j).app X x y) := by
  rw [inclSheaf, inclSheaf, inclSheaf, ← map_mul, A.incl_mul_incl]

/-- The unit of the sheaf of rings is that of the graded algebra. -/
lemma inclSheaf_one (X : Cᵒᵖ) :
    A.inclSheaf J 0 (A.one.eval X) = (1 : (A.totalSheaf J).obj.obj X) := by
  rw [inclSheaf, ← A.one_eq_incl, map_one]

/-- `inclSheaf` takes zero to zero. -/
@[simp]
lemma inclSheaf_zero {X : Cᵒᵖ} (i : ι) :
    A.inclSheaf J i (0 : (P i).obj X) = 0 := by
  rw [inclSheaf, A.incl_zero, map_zero]

/-- `inclSheaf` is additive. -/
lemma inclSheaf_add {X : Cᵒᵖ} (i : ι) (x y : (P i).obj X) :
    A.inclSheaf J i (x + y) = A.inclSheaf J i x + A.inclSheaf J i y := by
  rw [inclSheaf, inclSheaf, inclSheaf, A.incl_add, map_add]

/-- `inclSheaf` commutes with restriction. -/
lemma totalSheafRestrict_inclSheaf {X Y : Cᵒᵖ} (f : X ⟶ Y) (i : ι) (x : (P i).obj X) :
    A.totalSheafRestrict J f (A.inclSheaf J i x) =
      A.inclSheaf J i (sectionRestrict (P i) f x) := by
  rw [inclSheaf, A.totalUnit_naturality, A.totalRestrict_incl, inclSheaf]

/-- The morphism from the sheaf of rings to `S` of one from the presheaf of rings. -/
noncomputable def totalSheafLift (S : Sheaf J RingCat.{w}) (φ : A.totalPresheaf ⟶ S.obj) :
    A.totalSheaf J ⟶ S :=
  ObjectProperty.homMk (sheafifyLift J φ S.property)

/-- `totalSheafLift` extends the given morphism. -/
@[simp]
lemma toTotalSheaf_totalSheafLift (S : Sheaf J RingCat.{w}) (φ : A.totalPresheaf ⟶ S.obj) :
    A.toTotalSheaf J ≫ (A.totalSheafLift J S φ).hom = φ :=
  toSheafify_sheafifyLift J φ S.property

section LocallyBijective

variable [J.WEqualsLocallyBijective RingCat.{w}]

/-- The sheafification unit of the ungraded realization is locally surjective. -/
instance : Presheaf.IsLocallySurjective J (A.toTotalSheaf J) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J A.totalPresheaf))

/-- The sheafification unit of the ungraded realization is locally injective. -/
instance : Presheaf.IsLocallyInjective J (A.toTotalSheaf J) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (toSheafify J A.totalPresheaf))

end LocallyBijective

/-- A section of the sheaf of rings comes locally from the presheaf of rings. -/
private theorem exists_totalUnit_eq_restrict {X : Cᵒᵖ} {t : (A.totalSheaf J).obj.obj X} {Y : C}
    {f : Y ⟶ X.unop} (hf : Presheaf.imageSieve (A.toTotalSheaf J) t f) :
    ∃ t₀ : A.Total (op Y), A.totalUnit J (op Y) t₀ = A.totalSheafRestrict J f.op t := hf

end Realization

section StructureMap

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  [AddMonoid ι] {P : ι → PresheafOfModules.{w} R} (A : GradedAlgebra P)
  (J : GrothendieckTopology C) [HasSheafify J RingCat.{w}]

/-- The morphism `r ↦ r • 1` to the presheaf of rings. -/
noncomputable def structureHom : R ⟶ A.totalPresheaf where
  app X := RingCat.ofHom (A.structureMap X)
  naturality _ _ f :=
    RingCat.hom_ext (RingHom.ext fun r ↦ (A.structureMap_naturality f r).symm)

/-- The morphism `r ↦ r • 1` to the sheaf of rings. -/
noncomputable def structureSheafHom : R ⟶ (A.totalSheaf J).obj :=
  A.structureHom ≫ A.toTotalSheaf J

end StructureMap

section Commutativity

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}} {ι : Type} [DecidableEq ι]
  [AddMonoid ι] {P : ι → PresheafOfModules.{w} R} (A : GradedAlgebra P)
  (J : GrothendieckTopology C) [HasSheafify J RingCat.{w}]
  [J.WEqualsLocallyBijective RingCat.{w}] [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

/-- If the presheaf of rings is commutative, then so is its sheafification. -/
lemma mul_comm_totalSheaf (h : ∀ (X : Cᵒᵖ) (a b : A.Total X), a * b = b * a) (X : Cᵒᵖ)
    (s t : (A.totalSheaf J).obj.obj X) : s * t = t * s := by
  refine (A.totalSheaf J).isSeparated _ _
    (J.intersection_covering (Presheaf.imageSieve_mem J (A.toTotalSheaf J) s)
      (Presheaf.imageSieve_mem J (A.toTotalSheaf J) t)) _ _ fun Y f hf ↦ ?_
  obtain ⟨s₀, hs₀⟩ := A.exists_totalUnit_eq_restrict J hf.1
  obtain ⟨t₀, ht₀⟩ := A.exists_totalUnit_eq_restrict J hf.2
  change A.totalSheafRestrict J f.op (s * t) = A.totalSheafRestrict J f.op (t * s)
  rw [map_mul, map_mul, ← hs₀, ← ht₀, ← map_mul, ← map_mul, h (op Y) s₀ t₀]

end Commutativity

end DCAG.GradedAlgebra

namespace SheafOfModules

section Ungraded

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J RingCat.{w}]

/-- The sheaf of rings of a sheaf of graded algebras. -/
noncomputable def GradedAlgebra.ungradedSheaf (A : GradedAlgebra.{w, w} R) :
    Sheaf J RingCat.{w} :=
  A.toPresheafGradedAlgebra.totalSheaf J

/-- A homogeneous section as a section of the sheaf of rings. -/
noncomputable def GradedAlgebra.ungradedIncl (A : GradedAlgebra.{w, w} R) {X : Cᵒᵖ} (i : ℤ)
    (x : (A.piece i).val.obj X) : A.ungradedSheaf.obj.obj X :=
  A.toPresheafGradedAlgebra.inclSheaf J i x

/-- The product of homogeneous sections in the sheaf of rings is their graded product. -/
lemma GradedAlgebra.ungradedIncl_mul (A : GradedAlgebra.{w, w} R) {X : Cᵒᵖ} (i j : ℤ)
    (x : (A.piece i).val.obj X) (y : (A.piece j).val.obj X) :
    A.ungradedIncl i x * A.ungradedIncl j y =
      A.ungradedIncl (i + j) ((A.mul i j).app X x y) :=
  A.toPresheafGradedAlgebra.inclSheaf_mul J i j x y

/-- The unit of the sheaf of rings is that of the graded algebra. -/
lemma GradedAlgebra.ungradedIncl_one (A : GradedAlgebra.{w, w} R) (X : Cᵒᵖ) :
    A.ungradedIncl 0 (A.one.eval X) = (1 : A.ungradedSheaf.obj.obj X) :=
  A.toPresheafGradedAlgebra.inclSheaf_one J X

/-- The morphism from `R` to the sheaf of rings of a sheaf of graded `R`-algebras. -/
noncomputable def GradedAlgebra.ungradedStructureMap (A : GradedAlgebra.{w, w} R) :
    R ⟶ A.ungradedSheaf :=
  ObjectProperty.homMk (A.toPresheafGradedAlgebra.structureSheafHom J)

end Ungraded

end SheafOfModules
