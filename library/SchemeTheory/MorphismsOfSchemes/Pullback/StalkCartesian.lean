/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BaseChangeStalkCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Mathlib.RingTheory.RingHom.Flat

/-!
# The local rings of a cartesian square

## Main results

* `AlgebraicGeometry.BaseChangeStalk.cartesian_stalk_isLocalization`: for a cartesian square with
  upper left corner `X'`, the ring `𝒪_{X',x'}` is a localization of the tensor product of the local
  rings of `X` and `S'` over that of `S`.
-/

open CategoryTheory Limits
open AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.BaseChangeStalk

/-- If `φ : T ⟶ A` is a localization at `M` and `g : A ⟶ B` is an isomorphism, then `g ∘ φ` is a
localization at `M`. -/
private theorem isLocalization_comp_of_isIso {T : Type*} [CommRing T] {A B : CommRingCat.{u}}
    (φ : T →+* A) (M : Submonoid T) (g : A ⟶ B) [IsIso g]
    (h : @IsLocalization T _ M A _ φ.toAlgebra) :
    @IsLocalization T _ M B _ (g.hom.comp φ).toAlgebra := by
  let _ : Algebra T A := φ.toAlgebra
  let _ : Algebra T B := (g.hom.comp φ).toAlgebra
  exact IsLocalization.isLocalization_of_algEquiv M
    ({ RingEquiv.ofBijective g.hom ((ConcreteCategory.isIso_iff_bijective g).mp inferInstance) with
      commutes' := fun _ ↦ rfl } : A ≃ₐ[T] B)

/-- For a cartesian square of schemes `X' = X ×_S S'` and a point `x'` of `X'` over `x`, `s'` and
`s`, the ring `𝒪_{X',x'}` is a localization of `𝒪_{X,x} ⊗ 𝒪_{S',s'}` over `𝒪_{S,s}`. -/
public theorem cartesian_stalk_isLocalization
    {X' X S' S : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S')
    (f : X ⟶ S) (g : S' ⟶ S) (hpb : IsPullback g' f' f g) (x' : X') :
    let h : f.base (g'.base x') = g.base (f'.base x') :=
      congrArg (fun k : X' ⟶ S ↦ k.base x') hpb.w
    let R := S.presheaf.stalk (f.base (g'.base x'))
    let A := X.presheaf.stalk (g'.base x')
    let B := S'.presheaf.stalk (f'.base x')
    let C := X'.presheaf.stalk x'
    letI : Algebra R A := (f.stalkMap (g'.base x')).hom.toAlgebra
    letI : Algebra R B :=
      (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) h) ≫
        g.stalkMap (f'.base x')).hom.toAlgebra
    ∃ φ : TensorProduct R A B →+* C,
      φ.comp Algebra.TensorProduct.includeLeftRingHom = (g'.stalkMap x').hom ∧
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = (f'.stalkMap x').hom ∧
      letI : Algebra (TensorProduct R A B) C := φ.toAlgebra
      ∃ M : Submonoid (TensorProduct R A B), IsLocalization M C := by
  let e := hpb.isoPullback
  have hg' : g' = e.hom ≫ pullback.fst f g := hpb.isoPullback_hom_fst.symm
  have hf' : f' = e.hom ≫ pullback.snd f g := hpb.isoPullback_hom_snd.symm
  clear_value e
  generalize hw : hpb.w = w
  clear hw hpb
  subst g' f'
  intro h R A B C
  let instA : Algebra R A :=
    (f.stalkMap ((e.hom ≫ pullback.fst f g).base x')).hom.toAlgebra
  let instB : Algebra R B :=
    (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) h) ≫
      g.stalkMap ((e.hom ≫ pullback.snd f g).base x')).hom.toAlgebra
  obtain ⟨φ, hleft, hright, M, hloc⟩ :=
    pullback_stalk_isLocalization f g (e.hom.base x')
  refine ⟨(e.hom.stalkMap x').hom.comp φ, ?_, ?_, ?_⟩
  · refine RingHom.ext fun a ↦ (congrArg (fun z ↦ (e.hom.stalkMap x').hom z)
      (DFunLike.congr_fun hleft a)).trans ?_
    exact (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (Scheme.Hom.stalkMap_comp e.hom (pullback.fst f g) x')) a).symm
  · refine RingHom.ext fun a ↦ (congrArg (fun z ↦ (e.hom.stalkMap x').hom z)
      (DFunLike.congr_fun hright a)).trans ?_
    exact (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (Scheme.Hom.stalkMap_comp e.hom (pullback.snd f g) x')) a).symm
  · refine ⟨M, ?_⟩
    exact isLocalization_comp_of_isIso (T := TensorProduct R A B) φ M (e.hom.stalkMap x') hloc

end AlgebraicGeometry.BaseChangeStalk
