/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/Sheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraConstruction

/-!
# The symmetric algebra of a sheaf of modules

## Main definitions

* `PresheafOfModules.symmetricAlgebraSheafify`: the sheafification of the symmetric algebra of a
  presheaf of modules.
* `PresheafOfModules.symPowIntZeroIso`: the part of degree zero of the symmetric algebra of a
  presheaf of modules is the presheaf of rings.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w a

namespace PresheafOfModules

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Sheaf J RingCat.{w}}
  (α : (O ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]
  [HasWeakSheafify J AddCommGrpCat.{max w a}]
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ CommRingCat RingCat))

/-- The symmetric algebra of the sheafification of `F`, as a sheaf of graded algebras: the
degreewise sheafification of the sectionwise symmetric algebra of `F`. -/
@[ega "II 1.7.4" "more general"]
noncomputable def symmetricAlgebraSheafify : SheafOfModules.GradedAlgebra.{w, max w a} R :=
  (symPowIntGradedAlgebra F).sheafify α

/-- The degree-one generator of `Sym(F)`: the sheafification of the degree-one generator of the
sectionwise symmetric algebra. -/
noncomputable def symmetricAlgebraSheafifyGen :
    (sheafification α).obj F ⟶ (symmetricAlgebraSheafify α F).piece 1 :=
  (symPowIntGradedAlgebra F).sheafifyGen α (symPowIntGen F)

/-- A section of negative degree of the symmetric algebra is zero. -/
theorem symmetricAlgebraSheafify_piece_eq_zero (n : ℤ) (hn : n < 0) (X : Cᵒᵖ)
    (x : ((symmetricAlgebraSheafify α F).piece n).val.obj X) : x = 0 :=
  (symPowIntGradedAlgebra F).sheafify_piece_eq_zero α n
    (fun Y m => symPowInt_eq_zero_of_neg n F hn Y m) X x

/-- Homogeneous multiplication in `Sym(F)` is commutative in every pair of degrees. -/
theorem symmetricAlgebraSheafify_mul_comm (i j : ℤ) (X : Cᵒᵖ)
    (x : ((symmetricAlgebraSheafify α F).piece i).val.obj X)
    (y : ((symmetricAlgebraSheafify α F).piece j).val.obj X) :
    HEq (((symmetricAlgebraSheafify α F).mul i j).app X x y)
      (((symmetricAlgebraSheafify α F).mul j i).app X y x) := by
  refine DCAG.heq_of_isSeparated
    (congrArg (fun n : ℤ => (sheafification α).obj (symPowInt n F)) (Int.add_comm i j))
    (J.intersection_covering (DCAG.liftSieve_mem α (symPowInt i F) x)
      (DCAG.liftSieve_mem α (symPowInt j F) y)) ?_
  rintro Y f ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
  have e₁ := (symPowIntGradedAlgebra F).sheafifyMul_restrict α i j (X := X) (Y := op Y) f.op
    x y x₀ y₀ hx₀ hy₀
  have e₂ := (symPowIntGradedAlgebra F).sheafifyMul_restrict α j i (X := X) (Y := op Y) f.op
    y x y₀ x₀ hy₀ hx₀
  exact (heq_of_eq e₁).trans (((DCAG.heq_apply _ _
    (fun n s => Hom.app (sheafifyUnit α (symPowInt n F)) (op Y) s) (Int.add_comm i j)
    (symPowIntMul_comm F i j (op Y) x₀ y₀))).trans (heq_of_eq e₂.symm))

/-- In a negative degree `Sym(F)` has a single local section over every object. -/
theorem subsingleton_symmetricAlgebraSheafify_piece (n : ℤ) (hn : n < 0) (X : Cᵒᵖ) :
    Subsingleton (((symmetricAlgebraSheafify α F).piece n).val.obj X) :=
  ⟨fun x y => (symmetricAlgebraSheafify_piece_eq_zero α F n hn X x).trans
    (symmetricAlgebraSheafify_piece_eq_zero α F n hn X y).symm⟩

/-- The parts of negative degree of `Sym(F)` are zero. -/
theorem isZero_symmetricAlgebraSheafify_piece (n : ℤ) (hn : n < 0) :
    IsZero ((symmetricAlgebraSheafify α F).piece n) :=
  (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.forget R).map_injective
    (PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext (LinearMap.ext fun _x =>
      (subsingleton_symmetricAlgebraSheafify_piece α F n hn X).elim _ _)))

end Sheafify

/-! ### The degree-zero identification -/

section DegreeZero

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

/-- The degree-zero identification of the sectionwise symmetric algebra, as a morphism of
presheaves of modules out of the free rank-one presheaf: `r ↦ r · 1`. -/
noncomputable def symPowIntZeroHom :
    PresheafOfModules.unit (O ⋙ forget₂ CommRingCat RingCat) ⟶ symPowInt 0 F where
  app X := ModuleCat.ofHom (symPowIntZeroEquiv F X).toLinearMap
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun r =>
    (symPowIntZeroEquiv_naturality F f r).symm)

/-- The inverse of the degree-zero identification, as a morphism of presheaves of modules. -/
noncomputable def symPowIntZeroInv :
    symPowInt 0 F ⟶ PresheafOfModules.unit (O ⋙ forget₂ CommRingCat RingCat) where
  app U := ModuleCat.ofHom (X := (symPowInt 0 F).obj U)
      (Y := (PresheafOfModules.unit (O ⋙ forget₂ CommRingCat RingCat)).obj U)
    { toFun := fun x => (symPowIntZeroEquiv F U).symm x
      map_add' := fun x y => map_add (symPowIntZeroEquiv F U).symm x y
      map_smul' := fun r x => map_smul (symPowIntZeroEquiv F U).symm r x }
  naturality := by
    intro U V f
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨r, rfl⟩ : ∃ r, symPowIntZeroEquiv F U r = x :=
      ⟨(symPowIntZeroEquiv F U).symm x, (symPowIntZeroEquiv F U).apply_symm_apply x⟩
    change (symPowIntZeroEquiv F V).symm ((symPowInt 0 F).map f (symPowIntZeroEquiv F U r)) =
      (O ⋙ forget₂ CommRingCat RingCat).map f
        ((symPowIntZeroEquiv F U).symm (symPowIntZeroEquiv F U r))
    rw [symPowIntZeroEquiv_naturality, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]

/-- The degree-zero piece of the sectionwise symmetric algebra is the base. -/
noncomputable def symPowIntZeroIso :
    PresheafOfModules.unit (O ⋙ forget₂ CommRingCat RingCat) ≅ symPowInt 0 F where
  hom := symPowIntZeroHom F
  inv := symPowIntZeroInv F
  hom_inv_id := PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun r =>
      (symPowIntZeroEquiv F U).symm_apply_apply r)
  inv_hom_id := PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (symPowIntZeroEquiv F U).apply_symm_apply x)

end DegreeZero

end PresheafOfModules
