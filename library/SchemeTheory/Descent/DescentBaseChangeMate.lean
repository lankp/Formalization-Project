/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebra
public import SchemeTheory.Descent.ModuleBaseChange
public import SchemeTheory.Descent.QuasiCoherent.DescentData

/-!
# The base change morphism of a fibre product with itself

Let `f : X ⟶ S` be a morphism of schemes and `p₁, p₂` the projections of `X ×[S] X`. There are two
constructions of a morphism `f^* f_* ⟶ (p₁)_* (p₂)^*` of functors on sheaves of modules: from the
isomorphism of the pullbacks and from that of the pushforwards.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleDescentBaseChange.specChosenPullback`: the fibre product of a
  morphism of affine schemes with itself given by a pushout of rings.

## Main results

* `DCAG.AlgebraicGeometry.ModuleDescentBaseChange.descentBaseChange_eq_baseChangeNatTrans`: the two
  morphisms are equal.
* `DCAG.AlgebraicGeometry.ModuleDescentBaseChange.isIso_descentBaseChange_specMap`: for affine
  schemes it is an isomorphism on quasi-coherent modules.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ModuleDescentBaseChange

variable {X Y Z S : Scheme.{u}}

/-- The isomorphism of the pullback pseudofunctor for a composite is the inverse of
`Scheme.Modules.pullbackComp`. -/
lemma mapComp_hom_toNatTrans (a : Z ⟶ Y) (b : Y ⟶ X) :
    (modulePullbackPseudofunctor.mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans =
      (Scheme.Modules.pullbackComp a b).inv := rfl

/-- The inverse of the isomorphism of the pullback pseudofunctor for a composite is
`Scheme.Modules.pullbackComp`. -/
lemma mapComp_inv_toNatTrans (a : Z ⟶ Y) (b : Y ⟶ X) :
    (modulePullbackPseudofunctor.mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans =
      (Scheme.Modules.pullbackComp a b).hom := rfl

/-- The pullback pseudofunctor on the isomorphism given by an equality of morphisms. -/
lemma map₂_eqToIso_hom_toNatTrans {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} {x y : a ⟶ b}
    (h : x = y) :
    (modulePullbackPseudofunctor.map₂ (eqToIso h).hom).toNatTrans = eqToHom (by rw [h]) := by
  rw [eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans]

variable {f : X ⟶ S}

/-- The isomorphism `(p₁)^* f^* ≅ (p₂)^* f^*` in terms of `Scheme.Modules.pullbackComp`. -/
lemma descentSquare_eq (sq : ChosenPullback f f) :
    Pseudofunctor.descentSquare (F := modulePullbackPseudofunctor) sq =
      (Scheme.Modules.pullbackComp sq.p₁ f).hom ≫
        eqToHom (by rw [sq.hp₁, sq.hp₂]) ≫ (Scheme.Modules.pullbackComp sq.p₂ f).inv := by
  obtain ⟨P, p₁, p₂, cond, isLim, p, hp₁⟩ := sq
  subst hp₁
  simp only [Pseudofunctor.descentSquare, op_comp, Quiver.Hom.comp_toLoc,
    Cat.Hom.comp_toFunctor, Pseudofunctor.descentPullbackIso₁, Pseudofunctor.mapComp',
    Cat.Hom.toNatIso_inv, Iso.trans_inv, Functor.mapIso_inv, Discrete.functor_map_id,
    Pseudofunctor.descentPullbackIso₂, Cat.Hom.toNatIso_hom, Iso.trans_hom,
    Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map, Cat.Hom.toNatTrans_comp,
    mapComp_hom_toNatTrans]
  exact congrArg (fun z ↦ (Scheme.Modules.pullbackComp p₁ f).hom ≫ z ≫
    (Scheme.Modules.pullbackComp p₂ f).inv) (map₂_eqToIso_hom_toNatTrans _)

/-- The isomorphism of pushforwards given by the equality of a morphism with itself is the
identity. -/
lemma pushforwardCongr_rfl_hom (g : X ⟶ Y) :
    (Scheme.Modules.pushforwardCongr (rfl : g = g)).hom = 𝟙 _ := by
  ext M U
  simp

/-- The conjugate of the isomorphism of pullbacks along equal morphisms is that of the
pushforwards. -/
lemma conjugateEquiv_eqToHom {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g₁)
        (Scheme.Modules.pullbackPushforwardAdjunction g₂) (eqToHom (by rw [h])) =
      (Scheme.Modules.pushforwardCongr h).hom := by
  subst h
  rw [eqToHom_refl, CategoryTheory.conjugateEquiv_id, pushforwardCongr_rfl_hom]

/-- The conjugate of the isomorphism `(p₁)^* f^* ≅ (p₂)^* f^*` is the isomorphism
`f_* (p₂)_* ≅ f_* (p₁)_*`. -/
lemma conjugateEquiv_descentSquare (sq : ChosenPullback f f) :
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
          (Scheme.Modules.pullbackPushforwardAdjunction sq.p₂))
        ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
          (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁))
        (Pseudofunctor.descentSquare (F := modulePullbackPseudofunctor) sq) =
      (AffinePushforward.pushforwardSquareIso (g' := sq.p₂) (f := f) (f' := sq.p₁) (g := f)
        (sq.hp₂.trans sq.hp₁.symm)).hom := by
  refine Eq.trans (congrArg (fun z ↦ conjugateEquiv _ _ z) (descentSquare_eq sq)) ?_
  rw [← Category.assoc,
    ← conjugateEquiv_comp _ (Scheme.Modules.pullbackPushforwardAdjunction (sq.p₂ ≫ f)) _,
    ← conjugateEquiv_comp _ (Scheme.Modules.pullbackPushforwardAdjunction (sq.p₁ ≫ f)) _,
    Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    conjugateEquiv_eqToHom (sq.hp₂.trans sq.hp₁.symm),
    DCAG.ModuleSkyscraper.conjugateEquiv_pullbackComp_hom]
  rfl

/-- The two morphisms `f^* f_* ⟶ (p₁)_* (p₂)^*`, given by the isomorphism of the pullbacks and by
that of the pushforwards, are equal. -/
theorem descentBaseChange_eq_baseChangeNatTrans (sq : ChosenPullback f f) :
    Pseudofunctor.descentBaseChange (F := modulePullbackPseudofunctor) sq
        (Scheme.Modules.pullbackPushforwardAdjunction f)
        (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁) =
      AffinePushforward.baseChangeNatTrans (g' := sq.p₂) (f := f) (f' := sq.p₁) (g := f)
        (sq.hp₂.trans sq.hp₁.symm) := by
  rw [AffinePushforward.baseChangeNatTrans_eq, ← conjugateEquiv_descentSquare sq,
    ← iterated_mateEquiv_conjugateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁)
      (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction sq.p₂)
      (Pseudofunctor.descentSquare (F := modulePullbackPseudofunctor) sq)]
  exact (Equiv.symm_apply_apply _ _).symm

section Affine

variable {A B P : CommRingCat.{u}} {φ : A ⟶ B} {ψ₁ ψ₂ : B ⟶ P}

/-- The fibre product of `Spec φ` with itself given by a pushout of commutative rings. -/
noncomputable def specChosenPullback (hpc : IsPushout φ φ ψ₁ ψ₂) :
    ChosenPullback (Spec.map φ) (Spec.map φ) where
  pullback := Spec P
  p₁ := Spec.map ψ₁
  p₂ := Spec.map ψ₂
  condition := by rw [← Spec.map_comp, ← Spec.map_comp, hpc.w]
  isLimit := (isPullback_SpecMap_of_isPushout φ φ ψ₁ ψ₂ hpc).isLimit

/-- Let `P` be the pushout of a ring map `A ⟶ B` with itself. For a quasi-coherent module `M` on
`Spec B`, the morphism `f^* f_* M ⟶ (p₁)_* (p₂)^* M` for `f : Spec B ⟶ Spec A` is an isomorphism. -/
theorem isIso_descentBaseChange_specMap (hpc : IsPushout φ φ ψ₁ ψ₂)
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w]))
    (M : (Spec B).Modules) [M.IsQuasicoherent] :
    IsIso ((Pseudofunctor.descentBaseChange (F := modulePullbackPseudofunctor)
      (specChosenPullback hpc)
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
      (Scheme.Modules.pullbackPushforwardAdjunction (specChosenPullback hpc).p₁)).app M) := by
  rw [descentBaseChange_eq_baseChangeNatTrans]
  exact ModuleBaseChange.isIso_baseChangeNatTrans_specMap hpc.w.symm hp M

end Affine

end DCAG.AlgebraicGeometry.ModuleDescentBaseChange
