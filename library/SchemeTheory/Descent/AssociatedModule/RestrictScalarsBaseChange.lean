/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/RestrictScalarsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleHomSheafGlue
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite

/-!
# Base change of sections and restriction of scalars along an isomorphism

Let `ψ : R ⟶ R'` be an isomorphism of presheaves of commutative rings and `M` a presheaf of modules
over `R'`. For a morphism `X ⟶ Y`, the base-change morphism `R' Y ⊗[R' X] M X ⟶ M Y` is bijective if
and only if `R Y ⊗[R X] M X ⟶ M Y` is, for the restriction of scalars of `M` along `ψ`. This applies
to the restriction of a sheaf of modules from the small étale site of a scheme to the small Zariski
site.

## Main definitions

* `DCAG.RingSquare.tensorMap`: the map `A' ⊗[A] P ⟶ B' ⊗[B] P` given by isomorphisms `A ≅ B` and
  `A' ≅ B'` of rings.
* `AlgebraicGeometry.SmallEtale.commStructureMap`: the isomorphism `Γ(S, U) ≅ Γ(U, 𝒪_U)` as a
  morphism of presheaves of commutative rings.

## Main results

* `DCAG.PresheafOfModules.bijective_restrictionBaseChange_restrictScalars`: restriction of scalars
  along an isomorphism preserves bijectivity of the base-change morphism.
* `AlgebraicGeometry.SmallEtale.bijective_restrictionBaseChange_restrictModule`: restriction to the
  small Zariski site preserves bijectivity of the base-change morphism.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0H04](https://stacks.math.columbia.edu/tag/0H04)
-/

@[expose] public section

open CategoryTheory

open scoped ChangeOfRings

universe u v r m w

namespace DCAG.RingSquare

section

variable {A A' B B' : Type*} {P : Type w}
  [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [AddCommGroup P]
  [Module A A'] [Module B B'] [Module A P] [Module B P]
  (a : A →+* A') (b : B →+* B') (α : A ≃+* B) (β : A' ≃+* B')

/-- Let `a : A ⟶ A'` and `b : B ⟶ B'` be ring homomorphisms that correspond under isomorphisms
`α : A ≅ B` and `β : A' ≅ B'`, and let `P` be a `B`-module. This is the additive map
`A' ⊗[A] P ⟶ B' ⊗[B] P` that sends `c ⊗ x` to `β c ⊗ x`. -/
def tensorMap (hsq : ∀ t, β (a t) = b (α t))
    (hA : ∀ (t : A) (c : A'), t • c = a t * c)
    (hB : ∀ (s : B) (d : B'), s • d = b s * d)
    (hP : ∀ (t : A) (x : P), t • x = α t • x) :
    TensorProduct A A' P →+ TensorProduct B B' P :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun c ↦ AddMonoidHom.mk' (fun x ↦ (β c) ⊗ₜ[B] x)
        (fun x y ↦ TensorProduct.tmul_add _ _ _))
      (fun c d ↦ AddMonoidHom.ext fun x ↦ by
        change (β (c + d)) ⊗ₜ[B] x = (β c) ⊗ₜ[B] x + (β d) ⊗ₜ[B] x
        rw [map_add, TensorProduct.add_tmul]))
    (fun t c x ↦ by
      change (β (t • c)) ⊗ₜ[B] x = (β c) ⊗ₜ[B] (t • x)
      rw [hA, map_mul, hsq, ← hB, TensorProduct.smul_tmul, hP])

/-- The map `tensorMap` sends `c ⊗ x` to `β c ⊗ x`. -/
@[simp]
theorem tensorMap_tmul (hsq hA hB hP) (c : A') (x : P) :
    tensorMap a b α β hsq hA hB hP (c ⊗ₜ[A] x) = (β c) ⊗ₜ[B] x := rfl

/-- The map `tensorMap` is bijective. -/
theorem bijective_tensorMap (hsq : ∀ t, β (a t) = b (α t))
    (hA : ∀ (t : A) (c : A'), t • c = a t * c)
    (hB : ∀ (s : B) (d : B'), s • d = b s * d)
    (hP : ∀ (t : A) (x : P), t • x = α t • x) :
    Function.Bijective (tensorMap a b α β hsq hA hB hP) := by
  have hsq' : ∀ s, β.symm (b s) = a (α.symm s) := fun s ↦ by
    conv_lhs => rw [← α.apply_symm_apply s, ← hsq]
    rw [β.symm_apply_apply]
  have hP' : ∀ (s : B) (x : P), s • x = α.symm s • x := fun s x ↦ by
    rw [hP, α.apply_symm_apply]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨tensorMap b a α.symm β.symm hsq' hB hA hP', fun z ↦ ?_, fun z ↦ ?_⟩
  · induction z using TensorProduct.inductionOn with
    | tmul c x => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  · induction z using TensorProduct.inductionOn with
    | tmul d x => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw]

end

end DCAG.RingSquare

namespace DCAG.PresheafOfModules

variable {C : Type u} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{r}}

/-- Restriction of scalars along an isomorphism of presheaves of commutative rings preserves
bijectivity of the base-change morphism of a presheaf of modules. -/
theorem bijective_restrictionBaseChange_restrictScalars (ψ : R ⟶ R')
    (hψ : ∀ Z, IsIso (ψ.app Z))
    (M : PresheafOfModules.{max m r} (R' ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (g : X ⟶ Y)
    (h : Function.Bijective (restrictionBaseChange (R := R') M g)) :
    Function.Bijective (restrictionBaseChange (R := R)
      ((_root_.PresheafOfModules.restrictScalars
        (Functor.whiskerRight ψ (forget₂ CommRingCat RingCat))).obj M) g) := by
  have _ : IsIso (ψ.app X) := hψ X
  have _ : IsIso (ψ.app Y) := hψ Y
  set NM := (_root_.PresheafOfModules.restrictScalars
    (Functor.whiskerRight ψ (forget₂ CommRingCat RingCat))).obj M
  let _ : Module (R.obj X) (R.obj Y) := Module.compHom _ (R.map g).hom
  let _ : Module (R'.obj X) (R'.obj Y) := Module.compHom _ (R'.map g).hom
  let _ : Module (R.obj X) (M.obj X) := Module.compHom _ (ψ.app X).hom
  let u := DCAG.RingSquare.tensorMap (P := M.obj X) (R.map g).hom (R'.map g).hom
    (asIso (ψ.app X)).commRingCatIsoToRingEquiv (asIso (ψ.app Y)).commRingCatIsoToRingEquiv
    (fun t ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom (ψ.naturality g)) t)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hu : Function.Bijective u := DCAG.RingSquare.bijective_tensorMap _ _ _ _ _ _ _ _
  have hcomp : ∀ z, (restrictionBaseChange (R := R') M g).hom (u z)
      = (restrictionBaseChange (R := R) NM g).hom z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      exact (restrictionBaseChange_tmul M g ((ψ.app Y).hom c) x).trans
        (restrictionBaseChange_tmul NM g c x).symm
    | add z w hz hw =>
      refine Eq.trans (congrArg _ (map_add u z w)) ?_
      refine Eq.trans (map_add (restrictionBaseChange (R := R') M g).hom _ _) ?_
      exact (congrArg₂ (· + ·) hz hw).trans
        (map_add (restrictionBaseChange (R := R) NM g).hom z w).symm
  have hfun : (⇑(restrictionBaseChange (R := R) NM g).hom)
      = (⇑(restrictionBaseChange (R := R') M g).hom) ∘ (⇑u) := funext fun z ↦ (hcomp z).symm
  rw [show (⇑(ConcreteCategory.hom (restrictionBaseChange (R := R) NM g))) = _ from hfun]
  exact h.comp hu

end DCAG.PresheafOfModules

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The isomorphisms `Γ(S, U) ≅ Γ(U, 𝒪_U)`, as a morphism of presheaves of commutative rings from
the structure sheaf of `S` to the restriction of the structure sheaf of the small étale site. -/
noncomputable def commStructureMap :
    S.presheaf ⟶ (opensToSmallEtale B S hS).op ⋙ commStructurePresheaf B S hS where
  app U := (Scheme.Opens.topIso U.unop).inv
  naturality _ _ h := (Scheme.Opens.topIso_inv_appTop (X := S) (leOfHom h.unop)).symm

/-- Let `V' ≤ V` be opens of `S` and `𝒢` a sheaf of modules on the small étale site. If the
base-change morphism of `𝒢` along `V' ⟶ V` is bijective, then so is that of the restriction of
`𝒢` to the small Zariski site. -/
theorem bijective_restrictionBaseChange_restrictModule
    (G : SheafOfModules.{u} (structureSheaf B S hS))
    {V V' : S.Opens} (hle : V' ≤ V)
    (h : Function.Bijective (DCAG.PresheafOfModules.restrictionBaseChange
      (R := commStructurePresheaf B S hS) G.val
      ((opensToSmallEtale B S hS).map (homOfLE hle)).op)) :
    Function.Bijective (DCAG.PresheafOfModules.restrictionBaseChange
      (R := S.presheaf) ((restrictModule B S hS).obj G).val (homOfLE hle).op) :=
  DCAG.PresheafOfModules.bijective_restrictionBaseChange_restrictScalars
    (commStructureMap B S hS)
    (fun U ↦ inferInstanceAs (IsIso (Scheme.Opens.topIso U.unop).inv))
    ((PresheafOfModules.pushforward₀ (opensToSmallEtale B S hS)
      (commStructurePresheaf B S hS ⋙ forget₂ CommRingCat RingCat)).obj G.val)
    (homOfLE hle).op h

end AlgebraicGeometry.SmallEtale

end
