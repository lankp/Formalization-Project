/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingSheafProductFactorOrthogonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# Modules over different factors of a product of sheaves of rings have tensor product zero
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TensorProduct

universe v u w t

noncomputable section

namespace DCAG.SheafOfModules.RingSheafProductFactor

/-- If `f(r) = 1`, then `r` acts as the identity on a restriction of scalars along `f`. -/
theorem restrictScalars_smul_eq_self {A B : RingCat.{w}} (f : A ⟶ B)
    {M : ModuleCat.{w} B} (r : ↥A) (hr : f.hom r = 1)
    (m : ↥((ModuleCat.restrictScalars f.hom).obj M)) : r • m = m := by
  rw [ModuleCat.restrictScalars.smul_def, hr, one_smul]

/-- A scalar killed by a ring map acts as zero on a restriction of scalars along it. -/
theorem _root_.ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero {R : Type*}
    {S : Type*} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat S} (r : R) (hr : f r = 0)
    (m : (ModuleCat.restrictScalars f).obj M) : r • m = 0 := by
  rw [ModuleCat.restrictScalars.smul_def, hr]
  exact (zero_smul ..)

/-- If `e` acts as the identity on `M` and as zero on `N`, then `M ⊗ N = 0`. -/
theorem subsingleton_tensorProduct_of_smul {A : Type*} [CommRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {N : Type*} [AddCommGroup N] [Module A N]
    (e : A) (hM : ∀ m : M, e • m = m) (hN : ∀ n : N, e • n = 0) :
    Subsingleton (TensorProduct A M N) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [← hM a, TensorProduct.smul_tmul, hN b, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- A presheaf of modules all of whose modules of sections are trivial is a zero object. This is
the presheaf form of `DCAG.SheafOfModules.isZero_of_forall_subsingleton_sections`. -/
theorem isZero_presheaf_of_forall_subsingleton_sections {C : Type u} [Category.{v} C]
    {Rp : Cᵒᵖ ⥤ RingCat.{w}} (P : PresheafOfModules.{w} Rp)
    (h : ∀ U, Subsingleton ↥(P.obj U)) : IsZero P := by
  rw [IsZero.iff_id_eq_zero]
  ext U x
  exact (h U).elim _ _

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {ι : Type t}
  {factor : ι → Sheaf J CommRingCat.{max u v}} {R : Sheaf J CommRingCat.{max u v}}
  (hp : ProductPresentation R factor)

/-- The projection to the `n`-th factor, as a morphism of sheaves of rings. -/
def projRing (n : ι) : Tensor.ringSheaf R ⟶ Tensor.ringSheaf (factor n) :=
  (sheafCompose J (forget₂ CommRingCat.{max u v} RingCat.{max u v})).map (hp.π n)

namespace ProductPresentation

/-- A section of `R` acts as the identity on the modules over the `n`-th factor and as zero on those
over the others. -/
theorem exists_idempotentSection_restrictScalars (n : ι) (U : Cᵒᵖ)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n))) :
    ∃ e : ↥((Tensor.ringSheaf R).obj.obj U),
      (∀ a : ↥(((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L).val.obj U),
        e • a = a) ∧
      (∀ m : ι, m ≠ n → ∀ L' : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor m)),
        ∀ b : ↥(((_root_.SheafOfModules.restrictScalars (projRing hp m)).obj L').val.obj U),
          e • b = 0) := by
  classical
  refine ⟨hp.inclSection n U 1, fun a ↦ ?_, fun m hmn L' b ↦ ?_⟩
  · exact restrictScalars_smul_eq_self _ _ (hp.app_inclSection_self n U 1) a
  · exact ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero _ _
      (hp.app_inclSection_of_ne hmn U 1) b

end ProductPresentation

/-- The presheaf tensor product of modules over different factors is zero. -/
theorem isZero_presheafTensor_restrictScalars {n m : ι} (hmn : m ≠ n)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n)))
    (L' : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor m))) :
    IsZero ((((PresheafOfModules.tensorBifunctor (R).obj)).obj
        ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L).val).obj
      ((_root_.SheafOfModules.restrictScalars (projRing hp m)).obj L').val) := by
  refine isZero_presheaf_of_forall_subsingleton_sections _ fun U ↦ ?_
  obtain ⟨e, h1, h2⟩ := hp.exists_idempotentSection_restrictScalars n U L
  exact subsingleton_tensorProduct_of_smul e h1 (h2 m hmn L')

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

/-- The tensor product of modules over different factors is zero. -/
theorem isZero_sheafTensor_restrictScalars {n m : ι} (hmn : m ≠ n)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n)))
    (L' : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor m))) :
    IsZero (((Tensor.sheafTensor R).obj
        ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L)).obj
      ((_root_.SheafOfModules.restrictScalars (projRing hp m)).obj L')) :=
  (Tensor.sheafification R).map_isZero (isZero_presheafTensor_restrictScalars hp hmn L L')

/-- The tensor product of modules over different factors is zero, for the monoidal structure. -/
theorem isZero_tensorObj_restrictScalars {n m : ι} (hmn : m ≠ n)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n)))
    (L' : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor m))) :
    letI := SheafOfModules.monoidalCategorySheafTensor R
    IsZero ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L ⊗
      (_root_.SheafOfModules.restrictScalars (projRing hp m)).obj L') :=
  isZero_sheafTensor_restrictScalars hp hmn L L'

end DCAG.SheafOfModules.RingSheafProductFactor
