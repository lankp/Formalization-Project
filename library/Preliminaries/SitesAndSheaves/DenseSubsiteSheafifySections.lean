/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/DenseSubsiteSheafifySections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Sections of the sheafification over a dense subsite

## Main results

* `CategoryTheory.Presheaf.isIso_toSheafify_app_of_isDenseSubsite`: let `I : D ⥤ C` be the
  inclusion of a dense subsite that is cocontinuous. If the restriction of a presheaf `P` to `D`
  is a sheaf, then `P` and its sheafification have the same sections over the objects of `D`.
-/

@[expose] public section

open CategoryTheory Opposite

namespace CategoryTheory.Presheaf

universe w v'' v' v u'' u' u

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {A : Type u''} [Category.{v''} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]

/-- Let `I : D ⥤ C` be the inclusion of a cocontinuous dense subsite and `P` a presheaf on `C` whose
restriction to `D` is a sheaf. Then `P(I(U)) ⟶ P^#(I(U))` is an isomorphism for each object `U` of
`D`. -/
theorem isIso_toSheafify_app_of_isDenseSubsite (J' : GrothendieckTopology D)
    (J : GrothendieckTopology C) (I : D ⥤ C) [I.IsCocontinuous J' J] [I.IsDenseSubsite J' J]
    [HasWeakSheafify J A] [J.WEqualsLocallyBijective A]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [J'.HasSheafCompose (CategoryTheory.forget A)]
    (P : Cᵒᵖ ⥤ A) (hP : Presheaf.IsSheaf J' (I.op ⋙ P)) (U : D) :
    IsIso ((toSheafify J P).app (op (I.obj U))) := by
  set q := toSheafify J P
  have _ : Presheaf.IsLocallyInjective J q := (J.W_toSheafify P).isLocallyInjective
  have _ : Presheaf.IsLocallySurjective J q := (J.W_toSheafify P).isLocallySurjective
  let q' : (⟨I.op ⋙ P, hP⟩ : Sheaf J' A) ⟶
      (I.sheafPushforwardContinuous A J' J).obj ((presheafToSheaf J A).obj P) :=
    ⟨I.op.whiskerLeft q⟩
  have _ : IsIso q' := (Sheaf.isLocallyBijective_iff_isIso q').mp
    ⟨Presheaf.isLocallyInjective_whisker J' J I q, Presheaf.isLocallySurjective_whisker J' J I q⟩
  have _ : IsIso q'.hom := inferInstanceAs (IsIso ((sheafToPresheaf J' A).map q'))
  exact inferInstanceAs (IsIso (q'.hom.app (op U)))

end CategoryTheory.Presheaf
