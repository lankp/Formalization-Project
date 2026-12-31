/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BaseChangeFour/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.Tor.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk

/-!
# Flat base change of Tor-independent schemes

Tor independence of two schemes `X` and `Y` over a base `S` is preserved after changing the base
by a flat morphism `S' ⟶ S`.

At a pair of points of `X ×_S S'` and `Y ×_S S'` lying over the same point of `S'`, the local
ring of the fibre product is a localization of the tensor product of the local ring of `X`,
resp. `Y`, with the local ring of `S'` over the local ring of `S`. All three extensions
`𝒪_{S,s} → 𝒪_{S',s'}`, `𝒪_{X,x} → 𝒪_{X ×_S S', x'}` and `𝒪_{Y,y} → 𝒪_{Y ×_S S', y'}` are
therefore flat, so the base-change comparison map on Tor modules is an isomorphism, and the
source Tor modules vanish in positive degrees by hypothesis.

## Main results

* `AlgebraicGeometry.torIndependent_pullback_of_flat`: flat base change preserves Tor
  independence.

## Implementation notes

The two base-changed schemes are represented by categorical pullbacks, and their structure
morphisms to the new base are the second pullback projections. The identification of the local
ring of a fibre product as a localization of a tensor product of local rings is
`AlgebraicGeometry.BaseChangeStalk.pullback_stalk_isLocalization`.

The local rings of `S` and `S'` are taken at points `t` and `t'` that are only equal to the images
of the points of the fibre products, so that one statement serves `X` and `Y`; the `eqToHom`s
compare the local rings at equal points.

## References

* [Stacks Project, Tag 0FXW](https://stacks.math.columbia.edu/tag/0FXW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `A` and `B` be Tor independent over `R`, and let `R → R'`, `A ⊗ R' → A'` and
`B ⊗ R' → B'` be flat. Then `A'` and `B'` are Tor independent over `R'`. -/
private theorem torIndependent_of_flat_of_comp_eq {R R' A B A' B' : CommRingCat.{u}} (a : R ⟶ A)
    (b : R ⟶ B) (σ : R ⟶ R') (a' : R' ⟶ A') (b' : R' ⟶ B') (α : A ⟶ A') (β : B ⟶ B')
    (hα : a ≫ α = σ ≫ a') (hβ : b ≫ β = σ ≫ b') (hσ : σ.hom.Flat)
    (hA : letI := a.hom.toAlgebra; letI := σ.hom.toAlgebra
      ∀ ψ : TensorProduct R A R' →+* A',
        ψ.comp Algebra.TensorProduct.includeLeftRingHom = α.hom →
        ψ.comp Algebra.TensorProduct.includeRight.toRingHom = a'.hom → ψ.Flat)
    (hB : letI := b.hom.toAlgebra; letI := σ.hom.toAlgebra
      ∀ ψ : TensorProduct R B R' →+* B',
        ψ.comp Algebra.TensorProduct.includeLeftRingHom = β.hom →
        ψ.comp Algebra.TensorProduct.includeRight.toRingHom = b'.hom → ψ.Flat)
    (h : letI := a.hom.toAlgebra; letI := b.hom.toAlgebra; Algebra.TorIndependent R A B) :
    letI := a'.hom.toAlgebra; letI := b'.hom.toAlgebra; Algebra.TorIndependent R' A' B' := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := σ.hom.toAlgebra
  let := a'.hom.toAlgebra
  let := b'.hom.toAlgebra
  let := (σ ≫ a').hom.toAlgebra
  let := (σ ≫ b').hom.toAlgebra
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B' := IsScalarTower.of_algebraMap_eq' rfl
  let fA : A →ₐ[R] A' := { α.hom with commutes' := ConcreteCategory.congr_hom hα }
  let fB : B →ₐ[R] B' := { β.hom with commutes' := ConcreteCategory.congr_hom hβ }
  have hA' := hA (Algebra.TensorProduct.lift fA (IsScalarTower.toAlgHom R R' A')
    (fun _ _ ↦ Commute.all _ _)).toRingHom (by ext x; simp [fA]) (by ext x; simp; rfl)
  have hB' := (RingHom.Flat.of_bijective
    (f := (Algebra.TensorProduct.comm R B R').symm.toRingEquiv.toRingHom)
    (Algebra.TensorProduct.comm R B R').symm.toRingEquiv.bijective).comp
      (hB ((Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R R' B') fB
        (fun _ _ ↦ Commute.all _ _)).comp (Algebra.TensorProduct.comm R B R').toAlgHom).toRingHom
        (by ext x; simp [fB]) (by ext x; simp; rfl))
  intro i hi
  have := TorChangeOfRings.isIso_extensionMap_of_flat R R' A B A' B' fA fB hσ hA'
    (by convert hB' using 1
        exact RingHom.ext fun z ↦ congrArg _
          ((Algebra.TensorProduct.comm R B R').apply_symm_apply z).symm) i
  have hAB : Subsingleton (TorChangeOfRings.torObj R i A B) :=
    ModuleCat.isZero_iff_subsingleton.mp (h.isZero i hi)
  have hAB' := ModuleCat.isZero_iff_subsingleton.mp
    ((asIso (TorChangeOfRings.extensionMap R R' A B A' B' i fA fB)).isZero_iff.mp
      ((ModuleCat.extendScalars _).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr hAB)))
  exact ModuleCat.isZero_iff_subsingleton.mpr hAB'

section Stalk

variable {S X S' : Scheme.{u}} (f : X ⟶ S) (s : S' ⟶ S) (x' : ↥(pullback f s)) {t : S} {t' : S'}
  (ht : t = f.base ((pullback.fst f s).base x')) (ht' : t' = (pullback.snd f s).base x')
  (hst : t = s.base t')

/-- At a point of `X ×_S S'` the square of the local rings commutes. -/
private theorem stalkMap_fst_comp_eq :
    (eqToHom (congrArg S.presheaf.stalk ht) ≫ f.stalkMap ((pullback.fst f s).base x')) ≫
        (pullback.fst f s).stalkMap x' =
      (eqToHom (congrArg S.presheaf.stalk hst) ≫ s.stalkMap t') ≫
        eqToHom (congrArg S'.presheaf.stalk ht') ≫ (pullback.snd f s).stalkMap x' := by
  subst ht' ht
  have e := (Scheme.Hom.stalkMap_congr_hom (pullback.fst f s ≫ f) (pullback.snd f s ≫ s)
    pullback.condition x').symm
  rw [stalkCongr_of_eq S.presheaf
    (congrArg (fun k : pullback f s ⟶ S => k.base x') pullback.condition),
    Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at e
  simpa using e.symm

/-- At a point of `X ×_S S'` the map from the tensor product of the local rings of `X` and `S'` is
flat, being a localization. -/
private theorem flat_of_comp_eq_stalkMap :
    letI := (eqToHom (congrArg S.presheaf.stalk ht) ≫
      f.stalkMap ((pullback.fst f s).base x')).hom.toAlgebra
    letI := (eqToHom (congrArg S.presheaf.stalk hst) ≫ s.stalkMap t').hom.toAlgebra
    ∀ ψ : TensorProduct (S.presheaf.stalk t) (X.presheaf.stalk ((pullback.fst f s).base x'))
        (S'.presheaf.stalk t') →+* (pullback f s).presheaf.stalk x',
      ψ.comp Algebra.TensorProduct.includeLeftRingHom = ((pullback.fst f s).stalkMap x').hom →
      ψ.comp Algebra.TensorProduct.includeRight.toRingHom =
        (eqToHom (congrArg S'.presheaf.stalk ht') ≫ (pullback.snd f s).stalkMap x').hom →
      ψ.Flat := by
  subst ht' ht
  simp only [eqToHom_refl, Category.id_comp]
  let := (f.stalkMap ((pullback.fst f s).base x')).hom.toAlgebra
  let := (eqToHom (congrArg S.presheaf.stalk hst) ≫
    s.stalkMap ((pullback.snd f s).base x')).hom.toAlgebra
  intro ψ h₁ h₂
  obtain ⟨φ, hφ₁, hφ₂, M, hM⟩ := BaseChangeStalk.pullback_stalk_isLocalization f s x'
  let T := TensorProduct (S.presheaf.stalk (f.base ((pullback.fst f s).base x')))
    (X.presheaf.stalk ((pullback.fst f s).base x'))
    (S'.presheaf.stalk ((pullback.snd f s).base x'))
  change T →+* _ at φ
  change Submonoid T at M
  have hφ : φ.Flat := by
    let : Algebra T ((pullback f s).presheaf.stalk x') := φ.toAlgebra
    have : IsLocalization M ((pullback f s).presheaf.stalk x') := hM
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ M)
  have hψ : ψ = φ := Algebra.TensorProduct.ringHom_ext (h₁.trans hφ₁.symm) (h₂.trans hφ₂.symm)
  exact hψ ▸ hφ

end Stalk

/-- Tor independence of two schemes over a common base is preserved by a flat base change. -/
@[stacks 0FXW]
lemma torIndependent_pullback_of_flat
    {S X Y S' : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (s : S' ⟶ S)
    [Flat s] (h : TorIndependent f g) :
    TorIndependent (pullback.snd f s) (pullback.snd g s) := by
  intro x' y' h'
  have hx : f.base ((pullback.fst f s).base x') = s.base ((pullback.snd f s).base x') :=
    congrArg (fun k : pullback f s ⟶ S => k.base x') pullback.condition
  have hy : g.base ((pullback.fst g s).base y') = s.base ((pullback.snd g s).base y') :=
    congrArg (fun k : pullback g s ⟶ S => k.base y') pullback.condition
  have hxy := hx.trans ((congrArg s.base h').trans hy.symm)
  have hα := stalkMap_fst_comp_eq f s x' rfl rfl hx
  have hA := flat_of_comp_eq_stalkMap f s x' rfl rfl hx
  simp only [eqToHom_refl, Category.id_comp] at hα hA
  exact torIndependent_of_flat_of_comp_eq _ _ _ _ _ _ _ hα
    (stalkMap_fst_comp_eq g s y' hxy h' hx)
    (RingHom.Flat.comp (.of_bijective (ConcreteCategory.bijective_of_isIso _))
      (Flat.stalkMap s _)) hA (flat_of_comp_eq_stalkMap g s y' hxy h' hx) (h _ _ hxy)

end AlgebraicGeometry

end
